#!/usr/bin/env python3
"""Incremental Lean checking through one `lake serve` daemon per tree.

Run ONE daemon for the shared prover tree and let every prover use it (`--workers N` checks run at
once, one per file; the files being checked are never evicted). Do not run a daemon per prover:
each Lean server holds its own reference index of the whole import closure (about 1-1.6 GB of
private memory for a 14,500-module closure), so servers per prover can fill a per-user memory limit
(see references/build-and-landing-pipeline.md). `--max-rss-mb` bounds the server's private memory:
resident minus shared pages, so the `.olean` files every worker maps are not counted. Size it from
a measurement: the index, plus a few hundred MB per open file.

    lean_check.py daemon --root PKG [--mail DIR] [--workers N]   # start the server side
    lean_check.py check FILE [--goals LINE:COL]    # re-elaborate FILE
    lean_check.py restart FILE                     # reopen FILE (rebuilt imports)
    lean_check.py status | stop

Client and daemon talk only through files, so the client may run in a sandbox
without sockets that can reach nothing but the worktree and the mail directory:
requests are `<mail>/req/<id>.json`, replies `<mail>/resp/<id>.json` (both
written under a temporary name, then renamed), and `<mail>/heartbeat.json`
shows that the daemon is alive.  Without a live daemon, `check` runs
`lake lean FILE` instead.

Positions are printed like those of `lean`: 1-based line, 0-based column in
code points; `--goals` uses the same convention.  Exit status: 0 no errors,
1 errors, 2 the check could not be carried out.

Security: elaborating a Lean file runs arbitrary code as the daemon's user.
Whoever can write to the worktree and the mail directory can therefore do
whatever the daemon can; confine the daemon accordingly.

The daemon never builds imports.  If they are out of date it says which
`lake build` command to run.  Linux only (reads /proc, uses flock).

With a shared artifact cache, `lake build` may leave an imported module's
`.olean` and IR only in the cache.  The Lean server also loads the IR of modules
that are reached only through private imports, which Lake leaves out of the
`importArts` it passes on, so `lake serve` runs with LAKE_RESTORE_ARTIFACTS=true:
Lake then hard links (or else copies) the artifacts of the modules a checked file
imports, directly or indirectly, into their packages' build directories.
"""

from __future__ import annotations

import argparse
import fcntl
import json
import os
import queue
import re
import signal
import subprocess
import sys
import tempfile
import threading
import time
import uuid
from collections import OrderedDict
from pathlib import Path
from urllib.parse import unquote, urlparse

POLL = 0.05
BEAT = 1.0
DEAD_AFTER = 10.0       # heartbeat age after which clients give up on a daemon
GRACE = 10.0            # extra time a client waits beyond --timeout
MEMORY_EVERY = 10.0
MAX_REQUEST = 65536
SERVER_ARGS = ["--", "-Dserver.reportDelayMs=0"]
CONFIG_FILES = ("lakefile.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain")
STALE_TEXT = "Imports are out of date"
MISSING_ARTIFACT = re.compile(r"missing (?:IR )?data file for module (\S+)|"
                              r"object file '.*' of module (\S+) does not exist")
CONTENT_MODIFIED, WORKER_EXITED, WORKER_CRASHED = -32801, -32901, -32902
REQUEST_NAME = re.compile(r"^[0-9a-f]{32}\.json$")


BUSY_FILE_WAIT = float(os.environ.get("LEAN_CHECK_BUSY_FILE_WAIT", "10"))  # s a check waits for an earlier one of its file


class CheckError(Exception):
    """The check could not be carried out."""


class ServerLost(CheckError):
    """The server or file worker went away; worth one restart."""


class CheckTimeout(CheckError):
    pass


# ---------------------------------------------------------------- Lean source

IMPORT = re.compile(r"(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?"
                    r"((?:«[^»\n]*»|[\w'!?.])+)")
KEYWORD = re.compile(r"(?:module|prelude)(?![\w.'])")


def skip_blank(text: str, i: int) -> int:
    """Skip whitespace and comments (doc comments end the header, so stay)."""
    while i < len(text):
        if text[i].isspace():
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        elif text.startswith("/-", i) and not text.startswith(("/--", "/-!"), i):
            depth, i = 1, i + 2
            while i < len(text) and depth:
                if text.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
        else:
            break
    return i


def header_of(text: str) -> tuple[str, list[str]]:
    """Return the text of the import block and the imported module names.

    The block runs from the start of the file to the end of the line holding the
    last `module`, `prelude` or `import`; it is empty if there is none.
    """
    modules: list[str] = []
    end = 0
    i = skip_blank(text, 0)
    while True:
        match = IMPORT.match(text, i)
        if match:
            modules.append(match.group(1))
        else:
            match = KEYWORD.match(text, i)
        if not match:
            break
        end = match.end()
        i = skip_blank(text, end)
    if end:
        newline = text.find("\n", end)
        end = len(text) if newline < 0 else newline
    return text[:end], modules


def to_utf16(line: str, column: int) -> int:
    return len(line[:column].encode("utf-16-le")) // 2


def from_utf16(line: str, units: int) -> int:
    return len(line.encode("utf-16-le")[: 2 * units].decode("utf-16-le", "ignore"))


def stat_key(path: Path):
    try:
        info = path.stat()
    except OSError:
        return None
    return info.st_mtime_ns, info.st_size


class Imports:
    """Fingerprint of the package-local import closure of a file."""

    def __init__(self, root: Path, source_dirs: list[Path]):
        self.root = root
        packages = root / ".lake"
        self.dirs = [root] + [d for d in source_dirs
                              if d != root and d.is_relative_to(root)
                              and not d.is_relative_to(packages)]
        self.cache: dict[Path, tuple] = {}

    def source(self, module: str):
        parts = [p.strip("«»") for p in re.findall(r"«[^»]*»|[^.«»]+", module)]
        for directory in self.dirs:
            path = directory.joinpath(*parts).with_suffix(".lean")
            if path.is_file():
                return directory, parts, path
        return None

    def fingerprint(self, modules: list[str]) -> frozenset:
        """Stats of every local source and build trace reachable from `modules`."""
        seen, todo, result = set(), list(modules), []
        while todo:
            module = todo.pop()
            if module in seen:
                continue
            seen.add(module)
            found = self.source(module)
            if not found:
                result.append((module, None, None))
                continue
            directory, parts, path = found
            traces = tuple(
                stat_key(base.joinpath(".lake", "build", "lib", "lean", *parts)
                         .with_suffix(".trace"))
                for base in dict.fromkeys((self.root, directory)))
            key = stat_key(path)
            result.append((module, key, traces))
            if self.cache.get(path, (None,))[0] != key:
                try:
                    imported = header_of(path.read_text("utf-8", "replace"))[1]
                except OSError:
                    imported = []
                self.cache[path] = (key, imported)
            todo.extend(self.cache[path][1])
        return frozenset(result)

    @staticmethod
    def only_new_traces(before: frozenset, after: frozenset) -> bool:
        """Do the fingerprints differ at most by build traces that appeared?"""
        old = {entry[0]: entry[1:] for entry in before}
        if old.keys() != {entry[0] for entry in after}:
            return False
        return all(key == old[module][0] and (traces == old[module][1] or all(
            was in (None, now) for was, now in zip(old[module][1], traces)))
            for module, key, traces in after)


# ---------------------------------------------------------------- processes

def descendants(pid: int) -> list[int]:
    children: dict[int, list[int]] = {}
    for entry in os.listdir("/proc"):
        if entry.isdigit():
            try:
                with open(f"/proc/{entry}/stat", "rb") as stream:
                    parent = int(stream.read().rpartition(b") ")[2].split()[1])
            except (OSError, IndexError, ValueError):
                continue
            children.setdefault(parent, []).append(int(entry))
    found, todo = [], [pid]
    while todo:
        for child in children.get(todo.pop(), []):
            found.append(child)
            todo.append(child)
    return found


def rss_mb(pids: list[int]) -> float:
    pages = 0
    for pid in pids:
        try:
            with open(f"/proc/{pid}/statm") as stream:
                fields = stream.read().split()
                pages += int(fields[1]) - int(fields[2])   # private: shared .olean pages count once, not per worker
        except (OSError, IndexError, ValueError):
            pass
    return pages * os.sysconf("SC_PAGE_SIZE") / 2**20


def kill_tree(process: subprocess.Popen) -> None:
    """Kill a process started in its own session, with all its descendants."""
    if process.poll() is not None:
        return
    victims = descendants(process.pid)
    try:
        os.killpg(process.pid, signal.SIGKILL)
    except OSError:
        pass
    for pid in victims:       # Lean puts file workers in their own groups
        try:
            os.kill(pid, signal.SIGKILL)
        except OSError:
            pass
    process.wait()


def lean_env() -> dict[str, str]:
    env = dict(os.environ)
    env.setdefault("LEAN_NUM_THREADS", "2")
    return env


# ---------------------------------------------------------------- LSP

class LspServer:
    """A `lake serve` child speaking the language server protocol."""

    def __init__(self, lake: str, root: Path, log):
        self.process = subprocess.Popen(
            [lake, "serve", *SERVER_ARGS], cwd=root,
            env={**lean_env(), "LAKE_RESTORE_ARTIFACTS": "true"},
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=log,
            start_new_session=True)
        self.lock = threading.Lock()
        self.id_lock = threading.Lock()
        self.replies: dict[int, queue.Queue] = {}
        self.diagnostics: dict[str, tuple[int, list]] = {}
        self.fatal: set[str] = set()
        self.next_id = 0
        self.lost = False
        threading.Thread(target=self._read, daemon=True).start()

    def alive(self) -> bool:
        return not self.lost and self.process.poll() is None

    def _send(self, message: dict) -> None:
        body = json.dumps({"jsonrpc": "2.0", **message}).encode()
        try:
            with self.lock:
                self.process.stdin.write(b"Content-Length: %d\r\n\r\n" % len(body) + body)
                self.process.stdin.flush()
        except (OSError, ValueError) as error:
            raise ServerLost(f"cannot write to lake serve: {error}") from None

    def _read(self) -> None:
        stream = self.process.stdout
        try:
            while True:
                length = 0
                while (line := stream.readline()) not in (b"\r\n", b""):
                    name, _, value = line.partition(b":")
                    if name.lower() == b"content-length":
                        length = int(value)
                if not line or not length:
                    break
                body = stream.read(length)
                if len(body) < length:
                    break
                self._dispatch(json.loads(body))
        except Exception:        # any failure here means the server is unusable
            pass
        self.lost = True
        for waiter in list(self.replies.values()):
            waiter.put(None)

    def _dispatch(self, message: dict) -> None:
        method = message.get("method")
        if method is None:
            if waiter := self.replies.get(message.get("id")):
                waiter.put(message)
        elif "id" in message:          # server-to-client request: acknowledge
            self._send({"id": message["id"], "result": None})
        elif method == "textDocument/publishDiagnostics":
            params = message["params"]
            self.diagnostics[uri_path(params["uri"])] = (
                params.get("version"), params["diagnostics"])
        elif method == "$/lean/fileProgress":
            params = message["params"]
            if any(item.get("kind") == 2 for item in params["processing"]):
                self.fatal.add(uri_path(params["textDocument"]["uri"]))

    def notify(self, method: str, params: dict | None = None) -> None:
        extra = {} if params is None else {"params": params}
        self._send({"method": method, **extra})

    def request(self, method: str, params: dict | None, deadline: float):
        with self.id_lock:
            self.next_id += 1
            number = self.next_id
            waiter = self.replies[number] = queue.Queue()
        try:
            if self.lost:
                raise ServerLost("lake serve exited")
            extra = {} if params is None else {"params": params}
            self._send({"id": number, "method": method, **extra})
            try:
                reply = waiter.get(timeout=max(0.0, deadline - time.time()))
            except queue.Empty:
                self.notify("$/cancelRequest", {"id": number})
                raise CheckTimeout(f"timed out waiting for {method}") from None
        finally:
            del self.replies[number]
        if reply is None:
            raise ServerLost("lake serve exited")
        if error := reply.get("error"):
            lost = error.get("code") in (CONTENT_MODIFIED, WORKER_EXITED, WORKER_CRASHED)
            kind = ServerLost if lost else CheckError
            raise kind(f"{method}: {error.get('message')}")
        return reply.get("result")

    def close(self) -> None:
        if self.alive():
            try:
                self.request("shutdown", None, time.time() + 3)
                self.notify("exit")
                self.process.wait(timeout=3)
            except (CheckError, subprocess.TimeoutExpired):
                pass
        kill_tree(self.process)
        try:     # if `lake` died alone, end of input still stops the Lean server
            self.process.stdin.close()
        except OSError:
            pass


def uri_path(uri: str) -> str:
    return unquote(urlparse(uri).path)


# ---------------------------------------------------------------- session

class Document:
    def __init__(self, version, text, header, fingerprint):
        self.version, self.text = version, text
        self.header, self.fingerprint = header, fingerprint


class Session:
    """The open documents of one package, on one server."""

    def __init__(self, root: Path, lake: str, max_open: int, max_rss: float, log):
        self.root, self.lake, self.log = root, lake, log
        self.max_open, self.max_rss = max(1, max_open), max_rss
        self.server: LspServer | None = None
        self.imports: Imports | None = None
        self.config = None
        self.docs: OrderedDict[str, Document] = OrderedDict()  # least recent first
        self.version = 0
        self.stopping = False
        # concurrent checks (--workers): one lock for the documents and the server,
        # one lock per file, and the files being checked are never evicted
        self.lock = threading.RLock()
        self.busy: dict[str, int] = {}
        self.file_locks: dict[str, threading.Lock] = {}

    def say(self, message: str) -> None:
        print(f"[lean_check {time.strftime('%H:%M:%S')}] {message}",
              file=self.log, flush=True)

    def source_dirs(self) -> list[Path]:
        try:
            out = subprocess.run(
                [self.lake, "env", "printenv", "LEAN_SRC_PATH"], cwd=self.root,
                capture_output=True, text=True, timeout=120).stdout.strip()
        except (OSError, subprocess.TimeoutExpired):
            return []
        return [Path(os.path.realpath(self.root / d)) for d in out.split(":") if d]

    def ensure_server(self, deadline: float) -> LspServer:
        config = tuple(stat_key(self.root / name) for name in CONFIG_FILES)
        if self.server and (not self.server.alive() or config != self.config):
            self.say("restarting lake serve (exited, or package configuration changed)")
            self.stop_server()
        if not self.server:
            if self.stopping:
                raise CheckError("daemon is stopping")
            self.imports = Imports(self.root, self.source_dirs())
            try:
                server = LspServer(self.lake, self.root, self.log)
            except OSError as error:
                raise CheckError(f"cannot start `{self.lake} serve`: {error}") from None
            self.server, self.config = server, config
            if self.stopping:             # `stop` arrived while we were starting
                self.stop_server()
                raise CheckError("daemon is stopping")
            try:
                server.request("initialize", {
                    "processId": os.getpid(), "rootUri": self.root.as_uri(),
                    "capabilities": {}}, deadline)
                server.notify("initialized", {})
            except CheckError:
                self.stop_server()
                raise
        return self.server

    def stop_server(self) -> None:
        server, self.server = self.server, None
        self.docs.clear()
        if server:
            server.close()

    def abort(self) -> None:
        """Called from another thread: make any running check fail now."""
        self.stopping = True
        if server := self.server:
            kill_tree(server.process)

    def close_document(self, path: str) -> None:
        if self.docs.pop(path, None) and self.server and self.server.alive():
            self.server.notify("textDocument/didClose",
                               {"textDocument": {"uri": Path(path).as_uri()}})
        if self.server:
            self.server.diagnostics.pop(path, None)
            self.server.fatal.discard(path)

    def evictable(self):
        return [p for p in self.docs if not self.busy.get(p)]

    def check(self, path: str, goals, deadline: float, reopen=False) -> dict:
        with self.lock:
            file_lock = self.file_locks.setdefault(path, threading.Lock())
        # Wait briefly for an earlier check of the same file, then give the worker back: with one
        # shared server, a file that hangs must not tie up the workers that other provers need.
        if not file_lock.acquire(timeout=max(0.0, min(BUSY_FILE_WAIT, deadline - time.time()))):
            raise CheckError(f"an earlier check of {path} is still running; retry when it ends, "
                             f"or `lean_check.py restart {path}` after its timeout")
        try:
            with self.lock:
                self.busy[path] = self.busy.get(path, 0) + 1
            try:
                return self.check_locked(path, goals, deadline, reopen)
            finally:
                with self.lock:
                    self.busy[path] -= 1
                    if not self.busy[path]:
                        del self.busy[path]
        finally:
            file_lock.release()

    def check_locked(self, path: str, goals, deadline: float, reopen) -> dict:
        notes: list[str] = []
        for attempt in (1, 2):
            try:
                result = self.check_once(path, goals, deadline, reopen)
                result["notes"] = notes + result["notes"]
                return result
            except ServerLost as error:
                self.say(f"server lost: {error}")
                with self.lock:
                    current = self.server
                    whole = current is None or not current.alive()
                    if current is not None and whole:
                        self.stop_server()          # the whole server is gone
                    elif not whole:
                        self.close_document(path)   # only this file's worker failed
                    # current is None: another check already stopped it; the retry starts one
                if attempt == 2 or self.stopping:
                    raise
                notes.append(f"Lean server failed ({error}); "
                             + ("restarted it and retried" if whole else "reopened the file and retried"))

    def check_once(self, path: str, goals, deadline: float, reopen: bool) -> dict:
        try:
            text = Path(path).read_text("utf-8")
        except (OSError, UnicodeError) as error:
            raise CheckError(f"cannot read {path}: {error}") from None
        with self.lock:
            server, doc, uri, opened, notes, modules = self.prepare(path, text, deadline, reopen)
        return self.finish(server, path, text, doc, uri, opened, notes, modules, goals, deadline)

    def prepare(self, path: str, text: str, deadline: float, reopen: bool):
        server = self.ensure_server(deadline)
        header, modules = header_of(text)
        fingerprint = self.imports.fingerprint(modules)
        uri = Path(path).as_uri()
        notes: list[str] = []
        doc = self.docs.get(path)
        opened = False
        if doc:
            reason = ("requested" if reopen else
                      "import block changed" if doc.header != header else
                      "imported modules changed" if doc.fingerprint != fingerprint else
                      "file worker had failed" if path in server.fatal else None)
            if reason:
                notes.append(f"reopened document: {reason}")
                self.close_document(path)
                doc = None
        if not doc:
            opened = True
            while len(self.docs) >= self.max_open and self.evictable():
                self.close_document(self.evictable()[0])
            self.close_document(path)
            self.version += 1        # unique across reopenings: no stale replies
            doc = self.docs[path] = Document(self.version, text, header, fingerprint)
            server.notify("textDocument/didOpen", {
                "textDocument": {"uri": uri, "languageId": "lean4",
                                 "version": doc.version, "text": text},
                "dependencyBuildMode": "never"})
        elif doc.text != text:
            self.version += 1
            doc.version, doc.text = self.version, text
            server.notify("textDocument/didChange", {
                "textDocument": {"uri": uri, "version": doc.version},
                "contentChanges": [{"text": text}]})
        self.docs.move_to_end(path)
        return server, doc, uri, opened, notes, modules

    def finish(self, server, path, text, doc, uri, opened, notes, modules, goals, deadline):
        server.request("textDocument/waitForDiagnostics",
                       {"uri": uri, "version": doc.version}, deadline)
        version, raw = server.diagnostics.get(path, (None, []))
        if version != doc.version:   # never report success without a diagnostics set
            raise ServerLost("no diagnostics received for the current version")
        lines = text.split("\n")
        diagnostics = [self.convert(item, lines) for item in raw]
        if path in server.fatal and not any(d["severity"] == "error" for d in diagnostics):
            raise ServerLost("elaboration stopped early without reporting an error")
        if opened:    # setting up the file writes the traces of newly fetched imports
            with self.lock:
                current = self.imports.fingerprint(modules)
                if self.imports.only_new_traces(doc.fingerprint, current):
                    doc.fingerprint = current
        diagnostics.sort(key=lambda d: (d["line"], d["column"]))
        result = {"diagnostics": diagnostics, "notes": notes, "goals": None}
        if goals:
            line, column = goals
            source = lines[line - 1] if 0 < line <= len(lines) else ""
            reply = server.request("$/lean/plainGoal", {
                "textDocument": {"uri": uri},
                "position": {"line": line - 1,
                             "character": to_utf16(source, column)}}, deadline)
            result["goals"] = {"line": line, "column": column,
                               "goals": None if reply is None else reply["goals"]}
        if any(STALE_TEXT in d["message"] for d in diagnostics):
            notes.append(self.stale_advice(modules, deadline))
            with self.lock:
                self.close_document(path)    # this worker cannot recover
        elif missing := self.missing_artifacts(diagnostics):
            notes.append(
                "MISSING ARTIFACTS: run `LAKE_RESTORE_ARTIFACTS=true lake build "
                f"{' '.join(missing)}`, then `lean_check.py restart FILE`")
            with self.lock:
                self.close_document(path)
        return result

    @staticmethod
    def convert(item: dict, lines: list[str]) -> dict:
        start = item.get("fullRange", item["range"])["start"]
        number = start["line"]
        source = lines[number] if number < len(lines) else ""
        return {"line": number + 1,
                "column": from_utf16(source, start["character"]),
                "severity": {1: "error", 2: "warning"}.get(item.get("severity"), "info"),
                "silent": bool(item.get("isSilent")),
                "message": item["message"]}

    @staticmethod
    def missing_artifacts(diagnostics: list[dict]) -> list[str]:
        """Modules whose compiled files the server could not load."""
        found = (MISSING_ARTIFACT.match(d["message"]) for d in diagnostics
                 if d["severity"] == "error")
        return sorted({match[1] or match[2] for match in found if match})

    def stale_advice(self, modules: list[str], deadline: float) -> str:
        """Name the direct imports that need building, as far as Lake tells us."""
        direct = [m for m in modules if self.imports.source(m)] or modules
        stale = direct
        try:
            run = subprocess.run(
                [self.lake, "build", "--no-build", *(f"+{m}" for m in direct)],
                cwd=self.root, capture_output=True, text=True, errors="replace",
                timeout=max(1.0, min(60.0, deadline - time.time())))
            failed = set(re.findall(r"^- (\S+)", run.stdout + run.stderr, re.M))
            stale = [m for m in direct if failed &
                     {entry[0] for entry in self.imports.fingerprint([m])}] or direct
        except (OSError, subprocess.TimeoutExpired):
            pass
        return (f"STALE IMPORTS: run `lake build {' '.join(stale)}`, then "
                "`lean_check.py restart FILE` (a plain `check` also notices the rebuild)")

    def memory(self) -> float:
        server = self.server
        return rss_mb(descendants(server.process.pid)) if server else 0.0

    def enforce_memory(self) -> None:
        """Close least recently used documents while over the limit; keep one."""
        while True:
            with self.lock:
                idle = self.evictable()
                if len(self.docs) <= 1 or not idle or (used := self.memory()) <= self.max_rss:
                    return
                path = idle[0]
                self.say(f"{used:.0f} MB > {self.max_rss:.0f} MB: closing {path}")
                pid = self.server.process.pid
                count = len(descendants(pid))
                self.close_document(path)
            limit = time.time() + 5      # let the worker exit before measuring again
            while (count and time.time() < limit
                   and len(descendants(pid)) >= count):
                time.sleep(POLL)


# ---------------------------------------------------------------- mail

def write_json(path: Path, value: dict) -> None:
    handle, temporary = tempfile.mkstemp(dir=path.parent, prefix=".tmp-")
    try:
        with os.fdopen(handle, "w") as stream:
            json.dump(value, stream)
        os.replace(temporary, path)
    finally:
        if os.path.exists(temporary):
            os.unlink(temporary)


def read_json(path: Path):
    try:
        handle = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
        with os.fdopen(handle, "rb") as stream:
            value = json.loads(stream.read(10**8))
    except (OSError, ValueError):
        return None
    return value if isinstance(value, dict) else None


def heartbeat(mail: Path):
    """The heartbeat of a live daemon, or None."""
    beat = read_json(mail / "heartbeat.json")
    if beat and time.time() - beat.get("time", 0) < DEAD_AFTER:
        return beat
    return None


class Daemon:
    def __init__(self, args):
        self.root = Path(os.path.realpath(args.root))
        self.mail = mail_dir(args, self.root)
        self.idle_timeout = args.idle_timeout
        self.req, self.resp = self.mail / "req", self.mail / "resp"
        self.session = Session(self.root, args.lake, args.max_open, args.max_rss_mb,
                               sys.stderr)
        self.jobs: queue.Queue = queue.Queue()
        self.workers = max(1, getattr(args, "workers", 1))
        self.busy_lock = threading.Lock()
        self.busy_ids: set[str] = set()
        self.documents: list[str] = []      # snapshot for `status`
        self.active = time.time()
        self.started = time.time()
        self.done = threading.Event()

    def reply(self, number: str, value: dict) -> None:
        try:
            write_json(self.resp / f"{number}.json", {"id": number, **value})
        except OSError as error:
            self.session.say(f"cannot reply: {error}")

    def beat(self) -> None:
        while not self.done.is_set():
            try:
                write_json(self.mail / "heartbeat.json", {
                    "time": time.time(), "pid": os.getpid(), "root": str(self.root),
                    "busy": self.busy_list()})
            except OSError:
                if not self.mail.is_dir():     # worktree removed
                    self.done.set()
                    self.session.abort()
            self.done.wait(BEAT)

    def work(self) -> None:
        """One of the --workers threads that run checks."""
        measured = time.time()
        while not self.done.is_set():
            try:
                job = self.jobs.get(timeout=0.1)
            except queue.Empty:
                job = None
            try:
                if job:
                    self.handle(job)
                    self.active = time.time()
                    self.jobs.task_done()
                if job or time.time() - measured > MEMORY_EVERY:
                    self.session.enforce_memory()
                    self.snapshot_documents()
                    measured = time.time()
            except Exception as error:         # the daemon must survive anything
                self.session.say(f"internal error: {error!r}")

    @property
    def busy(self):
        with self.busy_lock:
            return next(iter(self.busy_ids), None)

    def busy_list(self):
        with self.busy_lock:
            return sorted(self.busy_ids) or None

    def snapshot_documents(self) -> None:
        with self.session.lock:
            self.documents = list(self.session.docs)

    def handle(self, job: dict) -> None:
        number = job["id"]
        with self.busy_lock:
            self.busy_ids.add(number)
        try:
            if time.time() > job["deadline"]:
                raise CheckTimeout("request expired while queued")
            result = self.session.check(job["file"], job["goals"], job["deadline"],
                                        reopen=job["cmd"] == "restart")
            self.snapshot_documents()
            self.reply(number, {"ok": True, **result})
        except CheckError as error:
            self.reply(number, {"ok": False, "error": str(error)})
        except Exception as error:
            self.session.say(f"internal error: {error!r}")
            self.reply(number, {"ok": False, "error": f"internal error: {error!r}"})
        finally:
            self.snapshot_documents()
            with self.busy_lock:
                self.busy_ids.discard(number)

    def accept(self, path: Path) -> None:
        """Validate one request and either answer it or queue it."""
        request = None
        try:
            if path.lstat().st_size <= MAX_REQUEST:
                request = read_json(path)
            path.unlink()
        except OSError:
            return
        number = path.stem
        if not request:
            return self.reply(number, {"ok": False, "error": "malformed request"})
        deadline = request.get("deadline")
        if not (isinstance(deadline, (int, float))
                and time.time() < deadline < time.time() + 86400):
            return self.reply(number, {"ok": False,
                                       "error": "request expired or bad deadline"})
        command = request.get("cmd")
        if command == "status":
            self.reply(number, {"ok": True, "status": {
                "pid": os.getpid(), "root": str(self.root),
                "uptime": time.time() - self.started, "busy": self.busy is not None,
                "queued": self.jobs.qsize(),
                "documents": self.documents,
                "rss_mb": round(self.session.memory()),
                "max_rss_mb": self.session.max_rss}})
        elif command == "stop":
            self.done.set()
            self.session.abort()
            self.reply(number, {"ok": True})
        elif command in ("check", "restart"):
            try:
                file = os.path.realpath(request["file"])
                if not (Path(file).is_relative_to(self.root) and file.endswith(".lean")):
                    raise ValueError(f"not a .lean file inside {self.root}")
                goals = request.get("goals")
                if goals is not None:
                    goals = (int(goals[0]), int(goals[1]))
                    if goals[0] < 1 or goals[1] < 0:
                        raise ValueError("bad goal position")
            except (KeyError, IndexError, TypeError, ValueError) as error:
                return self.reply(number, {"ok": False, "error": f"bad request: {error}"})
            self.active = time.time()
            self.jobs.put({"id": number, "cmd": command, "file": file,
                           "goals": goals, "deadline": deadline})
        else:
            self.reply(number, {"ok": False, "error": "unknown command"})

    def sweep(self) -> None:
        """Drop replies nobody collected."""
        for path in self.resp.iterdir():
            try:
                if time.time() - path.lstat().st_mtime > 600:
                    path.unlink()
            except OSError:
                pass

    def run(self) -> int:
        if not any((self.root / name).is_file() for name in CONFIG_FILES[:2]):
            print(f"lean_check: no lakefile in {self.root}", file=sys.stderr)
            return 2
        for directory in (self.req, self.resp):
            directory.mkdir(parents=True, exist_ok=True)
        lock = open(self.mail / "daemon.lock", "a")
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError:
            print(f"lean_check: a daemon is already serving {self.mail}", file=sys.stderr)
            return 2
        for stale in self.resp.iterdir():
            stale.unlink(missing_ok=True)
        for number in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
            signal.signal(number, lambda *_: self.done.set())
        threads = [threading.Thread(target=self.work, daemon=True) for _ in range(self.workers)]
        worker = threads[0]
        beater = threading.Thread(target=self.beat, daemon=True)
        for thread in threads:
            thread.start()
        beater.start()
        self.session.say(f"serving {self.root}, mail {self.mail}")
        swept = time.time()
        try:
            while not self.done.is_set() and worker.is_alive():
                for path in sorted(self.req.iterdir()):
                    if REQUEST_NAME.match(path.name) and not self.done.is_set():
                        self.accept(path)
                if time.time() - swept > 60:
                    self.sweep()
                    swept = time.time()
                idle = self.busy is None and not self.jobs.unfinished_tasks
                if idle and time.time() - self.active > self.idle_timeout:
                    self.session.say("idle timeout")
                    break
                self.done.wait(POLL)
        except OSError as error:
            self.session.say(f"mail directory failed: {error}")
        finally:
            self.done.set()
            if self.busy is not None:
                self.session.abort()
            self.session.stopping = True
            for thread in threads:
                thread.join(timeout=15)
            beater.join(timeout=5)
            locked = self.session.lock.acquire(timeout=10)   # a worker may still be inside prepare()
            try:
                self.session.stop_server()
            finally:
                if locked:
                    self.session.lock.release()
            while not self.jobs.empty():
                self.reply(self.jobs.get()["id"],
                           {"ok": False, "error": "daemon stopped"})
            (self.mail / "heartbeat.json").unlink(missing_ok=True)
            self.session.say("stopped")
        return 0


# ---------------------------------------------------------------- client

class NoDaemon(Exception):
    pass


def ask(mail: Path, request: dict, timeout: float) -> dict:
    """Send a request to the daemon and wait for its reply."""
    if not heartbeat(mail):
        raise NoDaemon
    number = uuid.uuid4().hex
    outgoing = mail / "req" / f"{number}.json"
    incoming = mail / "resp" / f"{number}.json"
    try:
        write_json(outgoing, {**request, "id": number,
                              "deadline": time.time() + timeout})
    except OSError as error:
        raise CheckError(f"cannot write to mail directory {mail}: {error}") from None
    limit = time.time() + timeout + GRACE
    try:
        while time.time() < limit:
            alive = heartbeat(mail)
            if (reply := read_json(incoming)) is not None:
                return reply
            if not alive:
                raise NoDaemon
            time.sleep(POLL)
        raise CheckTimeout(f"no reply from the daemon within {timeout:g} s")
    finally:
        for path in (outgoing, incoming):
            try:
                path.unlink(missing_ok=True)
            except OSError:
                pass


def full_check(lake: str, root: Path, file: Path, timeout: float) -> dict:
    """Fallback without a daemon: `lake lean FILE`."""
    try:
        process = subprocess.Popen(
            [lake, "lean", str(file), "--", "--json"], cwd=root, env=lean_env(),
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
            errors="replace", start_new_session=True)
    except OSError as error:
        raise CheckError(f"cannot run {lake}: {error}") from None
    try:
        out, err = process.communicate(timeout=timeout)
    except BaseException as error:
        kill_tree(process)
        if isinstance(error, subprocess.TimeoutExpired):
            raise CheckTimeout(f"`lake lean` exceeded {timeout:g} s") from None
        raise
    diagnostics, other = [], []
    for line in out.splitlines():
        try:
            item = json.loads(line)
            diagnostics.append({
                "line": item["pos"]["line"], "column": item["pos"]["column"],
                "severity": {"error": "error", "warning": "warning"}.get(
                    item["severity"], "info"),
                "silent": bool(item.get("isSilent")), "message": item["data"]})
        except (ValueError, KeyError, TypeError):
            other.append(line)
    diagnostics.sort(key=lambda d: (d["line"], d["column"]))
    if process.returncode and not any(d["severity"] == "error" for d in diagnostics):
        tail = "\n".join((other + err.splitlines())[-40:])
        diagnostics.insert(0, {
            "line": 1, "column": 0, "severity": "error", "silent": False,
            "message": f"`lake lean` failed with exit status {process.returncode}\n{tail}"})
    return {"ok": True, "diagnostics": diagnostics, "goals": None, "notes": []}


def find_root(start: Path) -> Path:
    for directory in (start, *start.parents):
        if any((directory / name).is_file() for name in CONFIG_FILES[:2]):
            return directory
    raise CheckError(f"no lakefile above {start}; pass --root")


def mail_dir(args, root: Path) -> Path:
    return Path(os.path.abspath(args.mail)) if args.mail else root / ".lake" / "lean-check"


def precheck(root: Path, file: Path) -> None:
    """Run the tree's pre-check command, if it has one: the file `.lean-check-precheck` in the worktree root (the parent of the
    Lake package) names an executable called with the checked file. Exit 2 refuses the check with its output as the reason;
    anything else lets the check proceed. A shared prover tree uses it to refuse imports of other provers' unlanded files
    (references/build-and-landing-pipeline.md, "Imports in the shared tree")."""
    marker = root.parent / ".lean-check-precheck"
    try:
        command = marker.read_text(encoding="utf-8").strip() if marker.is_file() else ""
    except OSError:
        command = ""
    if not command:
        return
    try:
        p = subprocess.run([command, str(file)], capture_output=True, text=True, timeout=30)
    except (OSError, subprocess.TimeoutExpired):
        return
    if p.returncode == 2:
        raise CheckError(p.stdout.strip() or "refused by the tree's pre-check")


def run_check(args) -> int:
    started = time.time()
    file = Path(os.path.realpath(args.file))
    result: dict = {"diagnostics": [], "goals": None, "notes": []}
    mode, failure = "daemon", None
    try:
        if not file.is_file():
            raise CheckError(f"no such file: {args.file}")
        root = Path(os.path.realpath(args.root)) if args.root else find_root(file.parent)
        precheck(root, file)
        request = {"cmd": args.command, "file": str(file),
                   "goals": getattr(args, "goals", None)}
        try:
            reply = ask(mail_dir(args, root), request, args.timeout)
        except NoDaemon:
            mode = "full"
            remaining = max(1.0, args.timeout - (time.time() - started))
            reply = full_check(args.lake, root, file, remaining)
            if request["goals"]:
                reply["notes"].append("--goals needs a daemon; not shown")
        if not reply.get("ok"):
            raise CheckError(reply.get("error", "daemon error"))
        result = reply
    except CheckError as error:
        failure = str(error)
    shown = [d for d in result["diagnostics"]
             if d["severity"] != "info" or (args.info and not d["silent"])]
    errors = sum(d["severity"] == "error" for d in shown)
    warnings = sum(d["severity"] == "warning" for d in shown)
    ok = failure is None and errors == 0
    elapsed = time.time() - started
    if args.json:
        print(json.dumps({
            "file": args.file, "ok": ok, "errors": errors, "warnings": warnings,
            "time": round(elapsed, 3), "mode": mode, "failure": failure,
            "diagnostics": shown, "goals": result["goals"], "notes": result["notes"]}))
    else:
        for d in shown:
            print(f"{args.file}:{d['line']}:{d['column']}: {d['severity']}: {d['message']}")
        if goals := result["goals"]:
            print(f"goals at {goals['line']}:{goals['column']}:")
            if not goals["goals"]:
                print("no goals" if goals["goals"] == [] else "no tactic state here")
            else:
                print("\n\n".join(goals["goals"]))
        for note in result["notes"]:
            print(f"lean_check: {note}")
        if failure:
            print(f"lean_check: check not completed: {failure}")
        if mode == "full":
            print("(no daemon: full check)")
        print(f"CHECK {'ok' if ok else 'FAILED'} errors={errors} "
              f"warnings={warnings} time={elapsed:.2f} s")
    return 2 if failure else 0 if ok else 1


def run_control(args) -> int:
    try:
        root = Path(os.path.realpath(args.root)) if args.root else None
        if not args.mail:
            root = root or find_root(Path.cwd())
        mail = mail_dir(args, root)
        reply = ask(mail, {"cmd": args.command}, 30)
        if not reply.get("ok"):
            raise CheckError(reply.get("error", "daemon error"))
        if args.command == "status":
            print(json.dumps(reply["status"], indent=2))
        else:
            limit = time.time() + 30
            while heartbeat(mail) and time.time() < limit:
                time.sleep(POLL)
            if heartbeat(mail):
                raise CheckError("daemon did not stop")
            print("daemon stopped")
    except NoDaemon:
        print("no daemon")
        return 0 if args.command == "stop" else 1
    except CheckError as error:
        print(f"lean_check: {error}", file=sys.stderr)
        return 2
    return 0


def position(text: str) -> list[int]:
    match = re.fullmatch(r"(\d+):(\d+)", text)
    if not match or int(match[1]) < 1:
        raise argparse.ArgumentTypeError("expected LINE:COL (line from 1, column from 0)")
    return [int(match[1]), int(match[2])]


def parser() -> argparse.ArgumentParser:
    common = argparse.ArgumentParser(allow_abbrev=False, add_help=False)
    common.add_argument("--root", help="Lean package directory (default: nearest "
                        "lakefile above the file or the current directory)")
    common.add_argument("--mail", default=os.environ.get("LEAN_CHECK_MAIL"),
                        help="mail directory (default: $LEAN_CHECK_MAIL, else "
                        "ROOT/.lake/lean-check)")
    common.add_argument("--lake", default=os.environ.get("LEAN_CHECK_LAKE", "lake"),
                        help="lake executable (default: $LEAN_CHECK_LAKE, else lake)")
    top = argparse.ArgumentParser(
        allow_abbrev=False, description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = top.add_subparsers(dest="command", required=True)

    daemon = commands.add_parser("daemon", allow_abbrev=False, parents=[common],
                                 help="run the checking daemon in the foreground")
    daemon.add_argument("--max-open", type=int, default=2,
                        help="open documents kept (default: %(default)s)")
    daemon.add_argument("--max-rss-mb", type=float, default=6000,
                        help="close least recently used documents above this total private "
                        "memory (resident minus shared pages) of the server's processes "
                        "(default: %(default)s)")
    daemon.add_argument("--workers", type=int, default=1,
                        help="checks run at the same time, one per file (default: %(default)s)")
    daemon.add_argument("--idle-timeout", type=float, default=3600,
                        help="exit after this many idle seconds (default: %(default)s)")

    for name, text in (("check", "check a file"),
                       ("restart", "reopen a file in the daemon and check it")):
        sub = commands.add_parser(name, allow_abbrev=False, parents=[common], help=text)
        sub.add_argument("file", metavar="FILE")
        sub.add_argument("--timeout", type=float, default=300,
                         help="seconds (default: %(default)s)")
        sub.add_argument("--goals", type=position, metavar="LINE:COL",
                         help="also print the tactic goals at this position")
        sub.add_argument("--info", action="store_true",
                         help="also print information messages (#check, #print, ...)")
        sub.add_argument("--json", action="store_true", help="print one JSON object")
    commands.add_parser("status", allow_abbrev=False, parents=[common], help="describe the daemon")
    commands.add_parser("stop", allow_abbrev=False, parents=[common], help="stop the daemon")
    return top


def main(argv=None) -> int:
    args = parser().parse_args(argv)
    if args.command == "daemon":
        if not args.root:
            parser().error("daemon requires --root")
        return Daemon(args).run()
    if args.command in ("check", "restart"):
        return run_check(args)
    return run_control(args)


if __name__ == "__main__":
    sys.exit(main())
