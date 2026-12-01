#!/usr/bin/env python3
"""The single integrator of a Lean campaign: nothing else writes the campaign branch.

  submit NAME --owned PATH... --summary S [--interface] [--policy] [--engine E]
      Check that everything worktree NAME changed (committed or not) lies in the owned
      repo-relative paths, commit it on work/NAME and queue the tip.
  approve NAME TIP --kind policy|review
      Record an approval of exactly that tip in approvals_dir (run by the orchestrator or the
      review runner, never by a prover).
  run --once | --loop [--interval S]
      Merge all queued packets (FIFO; an --interface packet lands alone, first) into a candidate
      in the integration worktree; run the static checks, `lake build`, the zero-warning rule and
      the axiom check on it; drop the packets responsible for any failure and rebuild; then run
      HQ, record the landing and fast-forward the campaign branch to exactly that commit.
  status [--json]
      Queue, running phase, last 10 landings, rejected packets.

The branch moves only after verification, so a crash or kill at any point leaves it and the
queue unchanged.  All worktrees share the Lake artifact cache, so a module a worker already
compiled is reused.  Lake does not replay the log of a cached module: its warnings are read
from the .trace file of the worktree that compiled it, else the module is elaborated once more.

Commands run in the integration package directory.  static_cmd gets `--base REF` and axiom_cmd
`--changed REF` appended unless the command contains {base} or {modules}; a failure should name
the offending files or modules.  hq_cmd may exit 3 ("nothing to change").  Changes to scripts/,
the lakefile, manifest, toolchain, .gitignore, frozen files or the frozen manifest are refused
at submission unless the packet asks for review with --policy; the integrator lands such a
packet only when approvals_dir holds `<tip>.policy` reading `POLICY_OK NAME TIP`.  With
require_review, every packet also needs `<tip>.review` reading `REVIEW_OK NAME TIP`.  A packet
without its approval waits in the queue.  The flags in a queue entry are never trusted.  A
packet that adds or changes a symbolic link is refused (its target can change after the scan).

Trust.  The approvals, the queue and the integration worktree must not be writable by
provers: run the integrator and the approvals as another user, and let provers submit through
a wrapper that runs `submit` as that user (the queue entry carries the owned paths).  A
landing is a fast filter, not evidence: the shared artifact cache, the .trace files of the
worktrees and the Lean code being built are all prover-writable inputs, and packet code may
run during the build (the static guard is a lint).  Credit rests on the nightly clean rebuild
in a fresh clone with a private empty cache, its kernel replay and the axiom scan (the only
gate against `sorry`), and always assumes that no packet code ran during the rebuild: the
replay and the scan read the `.olean` files the build wrote, so isolating them from the build
(see the pipeline reference, Nightly) protects the checkers, not the build output; only
per-module sandboxed compiles would remove the assumption, and this repository does not
provide them.  git runs with replace refs ignored (GIT_NO_REPLACE_OBJECTS=1).
"""
from __future__ import annotations

import argparse
import fcntl
import fnmatch
import json
import os
import re
import shlex
import subprocess
import sys
import time
import traceback
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path

from worktree import (Config, PipelineError, add_config_argument, clean_owned, diff_files,
                      dirty_files, existing_worktree, git, is_ancestor, link_packages, load_config,
                      run_git, symlinks_in, under)

CANDIDATE = "land/candidate"
MANIFEST = "frozen-anchors.json"
LEDGER = "ledger/landings.jsonl"
PROTECTED_FILES = ("lakefile.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain",
                   MANIFEST, "frozen-statement-closure.json")
MAX_ATTEMPTS = 5
TAIL = 4000


# ---------------------------------------------------------------- Lean sources and Lake output

def module_of(cfg: Config, path: str) -> str | None:
    """Library module name of a repo-relative path, or None."""
    if not (path.startswith(cfg.prefix) and path.endswith(".lean")):
        return None
    name = path[len(cfg.prefix):-len(".lean")].replace("/", ".")
    return name if in_library(cfg, name) else None


def in_library(cfg: Config, module: str) -> bool:
    return module == cfg.library or module.startswith(cfg.library + ".")


def module_file(module: str) -> str:
    return module.replace(".", "/") + ".lean"


def strip_comments(text: str) -> str:
    """Remove `--` and nested `/- -/` comments (enough for a module header)."""
    out, depth, i = [], 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if two == "/-":
            depth, i = depth + 1, i + 2
        elif depth and two == "-/":
            depth, i = depth - 1, i + 2
            out.append(" ")
        elif not depth and two == "--":
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            if not depth or text[i] == "\n":
                out.append(text[i])
            i += 1
    return "".join(out)


def parse_imports(text: str) -> list[str]:
    tokens = strip_comments(text).split()
    imports, i = [], 0
    while i < len(tokens):
        if tokens[i] in ("module", "prelude", "public", "private", "meta"):
            i += 1
        elif tokens[i] == "import" and i + 1 < len(tokens):
            i += 2 if tokens[i + 1] == "all" else 1
            imports.append(tokens[i].replace("«", "").replace("»", ""))
            i += 1
        else:
            break
    return imports


def import_graph(cfg: Config, package: Path) -> dict[str, list[str]]:
    files = list((package / cfg.library).rglob("*.lean")) + [package / f"{cfg.library}.lean"]
    return {".".join(f.relative_to(package).with_suffix("").parts):
            parse_imports(f.read_text(encoding="utf-8", errors="replace"))
            for f in files if f.is_file()}


def import_closure(graph: dict[str, list[str]], module: str) -> set[str]:
    seen, todo = set(), list(graph.get(module, ()))
    while todo:
        m = todo.pop()
        if m not in seen:
            seen.add(m)
            todo.extend(graph.get(m, ()))
    return seen


def affected_modules(graph: dict[str, list[str]], changed: set[str]) -> set[str]:
    """Existing modules that changed or transitively import a changed (or deleted) module."""
    importers: dict[str, list[str]] = {}
    for m, imports in graph.items():
        for dep in imports:
            importers.setdefault(dep, []).append(m)
    seen, todo = set(), list(changed)
    while todo:
        m = todo.pop()
        if m not in seen:
            seen.add(m)
            todo.extend(importers.get(m, ()))
    return seen & graph.keys()


@dataclass
class Block:
    """One job of `lake build -v` output with its messages."""
    action: str
    target: str
    failed: bool
    messages: list[tuple[str, str]]  # (level, text)


HEADER = re.compile(r"^(\S) \[\d+/\d+\] (\w+) (.+?)(?: \(\d+(?:\.\d+)?m?s\))?$")
LEVEL = re.compile(r"^(trace|info|warning|error): (.*)$")
FOOTER = re.compile(r"^(Some required targets logged failures:|Build completed|error: build failed)")


def parse_build(output: str) -> tuple[list[Block], list[str]]:
    """Job blocks, and the targets listed under 'Some required targets logged failures'."""
    blocks: list[Block] = []
    listed: list[str] = []
    current, in_list = None, False
    for line in output.splitlines():
        header = HEADER.match(line)
        if header:
            current = Block(header[2], header[3], header[1] == "✖", [])
            blocks.append(current)
            in_list = False
        elif FOOTER.match(line):
            current, in_list = None, line.startswith("Some required")
        elif in_list and line.startswith("- "):
            listed.append(line[2:].strip())
        elif current is not None:
            level = LEVEL.match(line)
            if level:
                current.messages.append((level[1], level[2]))
            elif current.messages:
                lv, text = current.messages[-1]
                current.messages[-1] = (lv, text + "\n" + line)
    return blocks, listed


def failed_modules(cfg: Config, package: Path, output: str) -> set[str]:
    blocks, listed = parse_build(output)
    failed = {b.target for b in blocks if b.failed} | set(listed)
    for path in re.findall(r"^error: (\S+?\.lean):\d+:\d+", output, re.M):
        p = Path(path)
        if p.is_absolute() and p.is_relative_to(package):
            p = p.relative_to(package)
        if not p.is_absolute():
            failed.add(".".join(p.with_suffix("").parts))
    return {m for m in failed if re.fullmatch(r"[^\s:/]+", m) and in_library(cfg, m)}


# Checker lines that name files without complaining: success markers, warnings, interface reports.
NOISE = re.compile(r"\s*(GUARD_OK\b|STATIC_PASSED|OK\b|INTERFACE\b|warning:|\S+: PASS\b"
                   r"|\S+\.lean: (UNCHANGED|ADDED|CHANGED)\b|\S+: allowed DRAFT_SORRY\b)")


def complaints(output: str) -> str:
    return "\n".join(line for line in output.splitlines() if not NOISE.match(line))


def mentioned_modules(cfg: Config, output: str, known: set) -> set[str]:
    """Known library modules named (as module, constant prefix or file) in a checker's output.
    Noise lines are ignored, and so is the bare library name."""
    text = complaints(output)
    found = set()
    for token in re.findall(rf"(?<![\w.'])({re.escape(cfg.library)}(?:[/.][\w'«»]+)+)", text):
        is_file = token.endswith(".lean")
        parts = re.split(r"[/.]", token.removesuffix(".lean").replace("«", "").replace("»", ""))
        # longest known prefix: `Lib.A.some_constant` names module `Lib.A`
        for n in range(len(parts), 0 if is_file else 1, -1):
            if ".".join(parts[:n]) in known:
                found.add(".".join(parts[:n]))
                break
    return found


def allowed_warning(text: str, file: str, drafts: set[str]) -> bool:
    return file in drafts and bool(re.fullmatch(
        r"(?:\S+\.lean:\d+:\d+: )?declaration uses [`']sorry[`']", text.strip()))


# ---------------------------------------------------------------- packets and the queue

@dataclass
class Packet:
    path: Path
    data: dict
    files: tuple[str, ...] = ()
    modules: frozenset = frozenset()
    policy_ok: bool = False          # protected files approved for exactly this tip

    @property
    def name(self) -> str:
        return self.data["name"]


def culprits(cfg: Config, failing: set, output: str, packets: list[Packet],
             graph: dict[str, list[str]]) -> list[tuple[Packet, list[str]]]:
    """Packets responsible, with reasons: for each failing module those that changed it, else
    those that changed one of its transitive imports; also the owners of any other changed file
    (not a library module) that the checker output names."""
    blame: dict[int, set[str]] = {}
    output = complaints(output)
    for m in failing:
        direct = [i for i, p in enumerate(packets) if m in p.modules]
        if not direct:
            closure = import_closure(graph, m)
            direct = [i for i, p in enumerate(packets) if p.modules & closure]
        for i in direct:
            blame.setdefault(i, set()).add(m)
    for i, p in enumerate(packets):
        for f in p.files:
            short = f.removeprefix(cfg.prefix)
            if not module_of(cfg, f) and re.search(rf"(?<![\w.-]){re.escape(short)}(?![\w-])", output):
                blame.setdefault(i, set()).add(f)
    return [(packets[i], sorted(why)) for i, why in sorted(blame.items())]


def write_json(path: Path, data: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.{os.getpid()}.tmp")
    tmp.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    os.replace(tmp, path)


def queued(cfg: Config) -> list[Path]:
    return sorted(p for p in cfg.queue_dir.glob("*.json") if re.match(r"\d+-", p.name))


def finish_entry(cfg: Config, packet: Packet, folder: str, **extra) -> None:
    write_json(cfg.queue_dir / folder / packet.path.name, {**packet.data, **extra, "finished": utcnow()})
    packet.path.unlink(missing_ok=True)


def utcnow() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def frozen_paths(cfg: Config, tree: Path, ref: str) -> dict[str, str]:
    """{package-relative path: state} from the frozen manifest at `ref` (fails closed)."""
    p = run_git(tree, "show", f"{ref}:{cfg.prefix}{MANIFEST}", check=False)
    if p.returncode:
        return {}
    try:
        return {a["path"]: a.get("state", "") for a in json.loads(p.stdout)["anchors"]}
    except (ValueError, KeyError, TypeError) as e:
        raise PipelineError(f"{MANIFEST} at {ref[:12]} is malformed: {e!r}")


def protected_files(cfg: Config, tree: Path, files: list[str], refs: tuple[str, ...]) -> list[str]:
    frozen = {cfg.prefix + p for ref in refs for p in frozen_paths(cfg, tree, ref)}
    result = []
    for f in files:
        inside = f[len(cfg.prefix):] if f.startswith(cfg.prefix) else None
        if (f in frozen or Path(f).name in (".gitignore", ".gitattributes")
                or any(fnmatch.fnmatchcase(f, g) for g in cfg.protected_globs)
                or inside is not None and (inside in PROTECTED_FILES or inside.startswith("scripts/")
                                           or inside.startswith(cfg.library + "/Frozen/"))):
            result.append(f)
    return result


def clean_text(text: str) -> str:
    """One line without control characters (summaries are printed by `status`)."""
    return " ".join(re.sub(r"[\x00-\x1f\x7f]", " ", str(text)).split())


APPROVAL_KINDS = ("policy", "review")


def approval_path(cfg: Config, kind: str, tip: str) -> Path | None:
    if not cfg.approvals_dir or kind not in APPROVAL_KINDS or not re.fullmatch(r"[0-9a-f]{40,64}", tip):
        return None
    return Path(cfg.approvals_dir) / f"{tip}.{kind}"


def approved(cfg: Config, kind: str, name: str, tip: str) -> bool:
    path = approval_path(cfg, kind, tip)
    try:
        first = path.read_text(encoding="utf-8").splitlines()[0] if path else ""
    except (OSError, IndexError):
        return False
    return first.strip() == f"{kind.upper()}_OK {name} {tip}"


def approve(cfg: Config, kind: str, name: str, tip: str) -> Path:
    path = approval_path(cfg, kind, tip)
    if path is None:
        raise PipelineError("approve needs approvals_dir in the config, a kind policy|review and a full tip")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(f"{kind.upper()}_OK {name} {tip}\n{utcnow()}\n", encoding="utf-8")
    return path


def coauthor(cfg: Config, engine: str | None) -> str:
    c = cfg.coauthor
    return c.get(engine or "", c.get("default", "")) if isinstance(c, dict) else c


def submit(cfg: Config, name: str, owned: list[str], summary: str, interface: bool = False,
           policy: bool = False, engine: str | None = None) -> Path:
    tree, owned = existing_worktree(cfg, name), clean_owned(owned)
    summary = clean_text(summary)
    if not summary:
        raise PipelineError("empty summary")
    if run_git(tree, "rev-parse", "--verify", "-q", "MERGE_HEAD", check=False).returncode == 0:
        raise PipelineError("a merge is in progress in the worktree")
    base = git(tree, "merge-base", "HEAD", cfg.branch)
    dirty = dirty_files(tree)
    changed = sorted(set(diff_files(tree, base, "HEAD")) | set(dirty))
    if not changed:
        raise PipelineError(f"nothing to submit: no changes relative to {cfg.branch}")
    outside = [f for f in changed if not under(f, owned)]
    if outside:
        raise PipelineError("refused: changes outside the owned paths:\n  " + "\n  ".join(outside[:30]))
    guarded = protected_files(cfg, tree, changed, (base,))
    if guarded and not policy:
        raise PipelineError("refused: these files are protected (guards, pipeline scripts, lakefile, "
                            "manifest, toolchain, frozen files); an orchestrator-reviewed change needs "
                            "--policy and an approval of its tip:\n  " + "\n  ".join(guarded[:30]))
    if guarded and not cfg.approvals_dir:
        raise PipelineError("refused: protected files changed and the config has no approvals_dir")
    if dirty:
        paths = "".join(f + "\0" for f in dirty)
        run_git(tree, "update-index", "--add", "--remove", "-z", "--stdin", stdin=paths)
        if run_git(tree, "diff", "--cached", "--quiet", check=False).returncode:
            trailer = coauthor(cfg, engine)
            message = f"{name}: {summary}" + (f"\n\n{trailer}" if trailer else "")
            git(tree, "commit", "-q", "-m", message)
    tip = git(tree, "rev-parse", "HEAD")
    if not diff_files(tree, base, tip):
        raise PipelineError(f"nothing to submit: no net change relative to {cfg.branch}")
    links = symlinks_in(tree, tip, diff_files(tree, base, tip))
    if links:
        raise PipelineError("refused: symbolic links:\n  " + "\n  ".join(links[:30]))
    older = [p for p in queued(cfg) if p.name.split("-", 1)[1] == f"{name}.json"]
    stamp = time.time_ns()
    entry = cfg.queue_dir / f"{stamp}-{name}.json"
    write_json(entry, {"name": name, "tip": tip, "owned": owned, "summary": summary,
                       "interface": interface, "policy": policy, "engine": engine,
                       "submitted_ns": stamp, "submitted": utcnow()})
    for p in older:
        try:
            finish_entry(cfg, Packet(p, json.loads(p.read_text())), "rejected",
                         reason=f"superseded by {entry.name}")
        except FileNotFoundError:
            pass
    return entry


# ---------------------------------------------------------------- the integrator

class Restart(Exception):
    """The remote moved by files that need verification: redo the landing."""


@dataclass
class Failure:
    phase: str
    text: str
    modules: set


class Integrator:
    def __init__(self, cfg: Config, lock_fd: int):
        self.cfg, self.lock_fd = cfg, lock_fd
        self.tree = cfg.integration_worktree
        self.package = self.tree / cfg.package_dir
        self.logs = cfg.queue_dir / "logs"
        self.seconds: dict[str, float] = {}
        self.compiled: set[str] = set()
        self.reused: set[str] = set()
        self.rechecked: set[str] = set()
        self.names: list[str] = []

    # -- helpers

    def say(self, message: str) -> None:
        print(f"[land {utcnow()}] {message}", flush=True)

    def phase(self, name: str) -> float:
        write_json(self.cfg.queue_dir / "state.json",
                   {"pid": os.getpid(), "phase": name, "since": time.time(), "packets": self.names})
        self.say(f"{name}: {' '.join(self.names)}")
        return time.monotonic()

    def timed(self, name: str, started: float) -> None:
        self.seconds[name] = round(self.seconds.get(name, 0) + time.monotonic() - started, 2)

    def command(self, phase: str, argv: list[str]) -> tuple[int, str]:
        """Run in the integration package, log to a file.  Children inherit the lock, so an
        orphaned build keeps a second integrator out of the integration worktree."""
        self.logs.mkdir(parents=True, exist_ok=True)
        log = self.logs / f"{time.time_ns()}-{phase}.log"
        # Restored (hard-linked) artifacts let checkers read .olean files from .lake/build.
        env = {**os.environ, "LEAN_GATE_CLASS": "integrator", "LAKE_RESTORE_ARTIFACTS": "true",
               "GIT_NO_REPLACE_OBJECTS": "1",
               "LEAN_NUM_THREADS": str(self.cfg.build_threads), "PYTHONDONTWRITEBYTECODE": "1"}
        started = self.phase(phase)
        try:
            with log.open("wb") as out:
                rc = subprocess.run(argv, cwd=self.package, env=env, stdin=subprocess.DEVNULL,
                                    stdout=out, stderr=subprocess.STDOUT, pass_fds=(self.lock_fd,)).returncode
        except OSError as e:
            raise PipelineError(f"cannot run {argv[0]}: {e}")
        self.timed(phase, started)
        for old in sorted(self.logs.glob("*.log"))[:-60]:
            old.unlink(missing_ok=True)
        return rc, log.read_text(encoding="utf-8", errors="replace")

    def configured(self, command, option: str, base: str, modules: list[str]) -> list[str]:
        argv = shlex.split(command) if isinstance(command, str) else list(command)
        if not any("{base}" in a or "{modules}" in a for a in argv):
            return argv + ([option, base] if option else [])
        result = []
        for a in argv:
            result.extend(modules if a == "{modules}" else [a.replace("{base}", base)])
        return result

    # -- the integration worktree and the branch

    def prepare_tree(self) -> None:
        cfg = self.cfg
        if self.tree in (cfg.repo, self.checkout_of(cfg.branch)):
            raise PipelineError("integration_worktree must be a worktree used by the integrator only")
        if not (self.tree / ".git").exists():
            git(cfg.repo, "worktree", "prune")
            git(cfg.repo, "worktree", "add", "--quiet", "--detach", str(self.tree), cfg.branch)
        common = lambda d: (d / git(d, "rev-parse", "--git-common-dir")).resolve()
        if common(self.tree) != common(cfg.repo):
            raise PipelineError(f"{self.tree} is not a worktree of {cfg.repo}")
        gitdir = Path(git(self.tree, "rev-parse", "--absolute-git-dir"))
        # Locks left by a killed git: we hold the only integrator lock.
        (gitdir / "index.lock").unlink(missing_ok=True)
        (common(self.tree) / "refs" / "heads" / f"{CANDIDATE}.lock").unlink(missing_ok=True)
        link_packages(cfg, self.tree)

    def reset(self, ref: str) -> None:
        run_git(self.tree, "merge", "--abort", check=False)
        git(self.tree, "checkout", "-q", "-f", "--no-track", "-B", CANDIDATE, ref)
        git(self.tree, "clean", "-q", "-f", "-d")
        link_packages(self.cfg, self.tree)

    def checkout_of(self, branch: str) -> Path | None:
        path = None
        for line in git(self.cfg.repo, "worktree", "list", "--porcelain").splitlines():
            if line.startswith("worktree "):
                path = Path(line[9:])
            elif line == f"branch refs/heads/{branch}":
                return path.resolve()
        return None

    def tip(self) -> str:
        return git(self.cfg.repo, "rev-parse", "--verify", f"refs/heads/{self.cfg.branch}^{{commit}}")

    def remote_tip(self) -> str | None:
        cfg = self.cfg
        if not cfg.remote:
            return None
        p = run_git(cfg.repo, "ls-remote", "--exit-code", cfg.remote, f"refs/heads/{cfg.branch}", check=False)
        if p.returncode == 2:
            return None
        if p.returncode == 0:
            p = run_git(cfg.repo, "fetch", "-q", "--no-tags", cfg.remote,
                        f"+refs/heads/{cfg.branch}:refs/remotes/{cfg.remote}/{cfg.branch}", check=False)
        if p.returncode:
            if cfg.push:
                raise PipelineError(f"cannot fetch from {cfg.remote}: {p.stderr.strip()}")
            self.say(f"warning: cannot fetch from {cfg.remote}; using the local branch")
            return None
        return git(cfg.repo, "rev-parse", f"refs/remotes/{cfg.remote}/{cfg.branch}")

    def starting_point(self, local: str, remote: str | None) -> str:
        if remote is None or is_ancestor(self.cfg.repo, remote, local):
            return local
        if is_ancestor(self.cfg.repo, local, remote):
            return remote
        self.reset(local)
        if run_git(self.tree, "merge", "--no-ff", "-q", "-m", "land: merge remote", remote, check=False).returncode:
            run_git(self.tree, "merge", "--abort", check=False)
            raise PipelineError("the local and remote campaign branches diverged and conflict")
        return git(self.tree, "rev-parse", "HEAD")

    def check_can_advance(self, old: str, new: str) -> None:
        checkout = self.checkout_of(self.cfg.branch)
        if checkout is None:
            return
        run_git(checkout, "update-index", "-q", "--refresh", check=False)
        p = run_git(checkout, "read-tree", "-n", "-m", "-u", old, new, check=False)
        if p.returncode:
            raise PipelineError(f"local changes in {checkout} block the fast-forward of "
                                f"{self.cfg.branch}:\n{p.stderr.strip()}")

    def advance(self, old: str, new: str) -> None:
        checkout = self.checkout_of(self.cfg.branch)
        if checkout is None:
            git(self.cfg.repo, "update-ref", "-m", "land", f"refs/heads/{self.cfg.branch}", new, old)
        elif self.tip() != old:
            raise PipelineError(f"{self.cfg.branch} moved during the landing; something else writes it")
        else:
            git(checkout, "merge", "-q", "--ff-only", new)

    def publish(self, local: str, remote: str | None, final: str) -> str:
        """Push (if configured), then fast-forward the local branch.  Returns the commit."""
        cfg = self.cfg
        self.check_can_advance(local, final)
        if cfg.push:
            for _ in range(MAX_ATTEMPTS):
                p = run_git(self.tree, "push", "-q", cfg.remote, f"{final}:refs/heads/{cfg.branch}", check=False)
                if p.returncode == 0:
                    break
                moved = self.remote_tip()
                if moved == remote or moved is None:
                    raise PipelineError(f"push failed: {p.stderr.strip()}")
                if remote and not is_ancestor(cfg.repo, remote, moved):
                    raise PipelineError("the remote campaign branch was rewritten; resolve by hand")
                files = diff_files(self.tree, remote or local, moved)
                harmless = all(not f.endswith(".lean")
                               and any(fnmatch.fnmatchcase(f, g) for g in cfg.non_lean_globs) for f in files)
                if not harmless or protected_files(cfg, self.tree, files, (local, moved)):
                    raise Restart("the remote moved by files that need verification")
                self.reset(final)
                if run_git(self.tree, "merge", "--no-ff", "-q", "-m", "land: merge remote", moved,
                           check=False).returncode:
                    run_git(self.tree, "merge", "--abort", check=False)
                    raise Restart("the remote moved and conflicts with the landing")
                final, remote = git(self.tree, "rev-parse", "HEAD"), moved
                self.check_can_advance(local, final)
            else:
                raise PipelineError("push failed repeatedly")
        self.advance(local, final)
        return final

    # -- packets

    def load(self, base: str) -> tuple[list[Packet], list[Packet], list[tuple[Packet, str]]]:
        """(ready packets, already landed, invalid with reason); packets waiting for an
        approval are in none of them."""
        ready, landed, invalid = [], [], []
        for path in queued(self.cfg):
            try:
                packet = Packet(path, json.loads(path.read_text(encoding="utf-8")))
                d = packet.data
                name, tip, owned = d["name"], d["tip"], clean_owned(d["owned"])
                if not re.fullmatch(r"[0-9a-f]{40,64}", tip) or not isinstance(name, str):
                    raise ValueError("bad name or tip")
                d["summary"], d["submitted_ns"] = clean_text(d["summary"]), int(d["submitted_ns"])
                d["name"] = clean_text(name)
                if d["name"] != name or not name:
                    raise ValueError("bad name")
            except FileNotFoundError:
                continue
            except (ValueError, KeyError, TypeError, PipelineError) as e:
                invalid.append((Packet(path, {"name": path.stem}), f"invalid queue entry: {e!r}"))
                continue
            if run_git(self.cfg.repo, "cat-file", "-e", f"{tip}^{{commit}}", check=False).returncode:
                invalid.append((packet, f"commit {tip} does not exist"))
            elif is_ancestor(self.cfg.repo, tip, base):
                landed.append(packet)
            else:
                fork = run_git(self.cfg.repo, "merge-base", base, tip, check=False).stdout.strip()
                if not fork:
                    invalid.append((packet, "no common history with the campaign branch"))
                    continue
                packet.files = tuple(diff_files(self.cfg.repo, fork, tip))
                packet.modules = frozenset(filter(None, (module_of(self.cfg, f) for f in packet.files)))
                outside = [f for f in packet.files if not under(f, owned)]
                guarded = protected_files(self.cfg, self.cfg.repo, list(packet.files), (base,))
                links = symlinks_in(self.cfg.repo, tip, list(packet.files))
                if outside:
                    invalid.append((packet, f"changes outside the owned paths: {outside[:10]}"))
                elif links:
                    invalid.append((packet, f"symbolic links: {links[:10]}"))
                elif guarded and not self.cfg.approvals_dir:
                    invalid.append((packet, "protected files changed and the config has no "
                                            f"approvals_dir: {guarded[:10]}"))
                elif guarded and not approved(self.cfg, "policy", name, tip):
                    continue                     # waits for the orchestrator's approval
                elif self.cfg.require_review and not approved(self.cfg, "review", name, tip):
                    continue                     # waits for the review
                else:
                    packet.policy_ok = bool(guarded)
                    ready.append(packet)
        return ready, landed, invalid

    def merge(self, base: str, packets: list[Packet]) -> tuple[list[Packet], list[tuple[Packet, str]]]:
        started = self.phase("merge")
        self.reset(base)
        merged, conflicts = [], []
        for p in packets:
            r = run_git(self.tree, "merge", "--no-ff", "-q", "-m",
                        f"land {p.name}: {p.data['summary']}", p.data["tip"], check=False)
            if r.returncode == 0:
                merged.append(p)
                continue
            unmerged = git(self.tree, "diff", "--name-only", "--diff-filter=U").split()
            if not unmerged and "CONFLICT" not in r.stdout:
                raise PipelineError(f"git merge of {p.name} failed: {(r.stderr or r.stdout).strip()}")
            run_git(self.tree, "merge", "--abort", check=False)
            self.reset("HEAD")
            conflicts.append((p, f"textual merge conflict in: {', '.join(unmerged) or r.stdout.strip()}"))
        self.timed("merge", started)
        return merged, conflicts

    # -- verification

    def trusted_base(self, checked: str, packets: list[Packet]) -> str:
        """The ref the checkers trust: `checked`, plus (as a dangling commit) the protected
        non-Lean files of the orchestrator-reviewed --policy packets in the candidate."""
        files = sorted({f for p in packets if p.policy_ok
                        for f in protected_files(self.cfg, self.tree, list(p.files), (checked, "HEAD"))
                        if not f.endswith(".lean")})
        if not files:
            return checked
        index = self.cfg.queue_dir.resolve() / "policy.index"
        env = {"GIT_INDEX_FILE": str(index)}
        run_git(self.tree, "read-tree", checked, env=env)
        for f in files:
            entry = git(self.tree, "ls-tree", "HEAD", "--", f).split()
            args = (["--add", "--cacheinfo", f"{entry[0]},{entry[2]},{f}"] if entry
                    else ["--force-remove", "--", f])
            run_git(self.tree, "update-index", *args, env=env)
        tree = run_git(self.tree, "write-tree", env=env).stdout.strip()
        index.unlink(missing_ok=True)
        return git(self.tree, "commit-tree", tree, "-p", checked, "-m", "land: reviewed policy files")

    def modified(self, head: str, known: set) -> Failure | None:
        """Build-time code must not rewrite the sources or the checkers."""
        touched = dirty_files(self.tree)
        if not touched and git(self.tree, "rev-parse", "HEAD") == head:
            return None
        text = f"verification modified the source tree: {touched[:20]}"
        return Failure("integrity", text, mentioned_modules(self.cfg, text, known))

    def verify(self, checked: str, packets: list[Packet] = ()) -> Failure | None:
        """Verify the candidate at HEAD against the verified commit `checked`."""
        cfg = self.cfg
        head = git(self.tree, "rev-parse", "HEAD")
        files = diff_files(self.tree, checked, head)
        changed = {m for m in (module_of(cfg, f) for f in files) if m}
        graph = import_graph(cfg, self.package)
        known = graph.keys() | changed
        present = sorted(changed & graph.keys())
        trusted = self.trusted_base(checked, list(packets))
        if cfg.static_cmd:
            rc, out = self.command("static", self.configured(cfg.static_cmd, "--base", trusted, present))
            if rc:
                return Failure("static", out, mentioned_modules(cfg, out, known))
        lake = shlex.split(cfg.lake_cmd)
        rc, out = self.command("build", lake + ["build", "-v", "--no-ansi", cfg.library]
                               + [f"+{m}" for m in present])
        blocks = {b.target: b for b in parse_build(out)[0] if in_library(cfg, b.target)}
        self.compiled |= {m for m, b in blocks.items() if b.action in ("Built", "Building")}
        self.reused = {m for m, b in blocks.items() if b.action in ("Reused", "Replayed", "Fetched", "Unpacked")}
        if rc:
            if rc < 0 or "No space left on device" in out or re.search(r"exited with code (13[4-9]|143)\b", out):
                raise PipelineError(f"the build was interrupted or ran out of resources (status {rc}):\n{out[-TAIL:]}")
            failed = failed_modules(cfg, self.package, out)
            errors = [f"{b.target}: {text}" for b in parse_build(out)[0] if b.failed
                      for level, text in b.messages if level == "error"]
            return Failure("build", "\n".join(errors) or out, failed)
        failure = self.modified(head, known)
        if failure:
            return failure
        # A new lakefile, manifest or toolchain changes the inputs of every module.
        rebuilt = {cfg.prefix + f for f in PROTECTED_FILES[:4]} & set(files)
        affected = set(graph) if rebuilt else affected_modules(graph, changed)
        warnings = self.warnings(affected, blocks)
        if warnings:
            return Failure("warnings", "\n".join(f"{m}: {w}" for m, ws in warnings.items() for w in ws),
                           set(warnings))
        if cfg.axiom_cmd and present:
            rc, out = self.command("axioms", self.configured(cfg.axiom_cmd, "--changed", trusted, present))
            if rc:
                return Failure("axioms", out, mentioned_modules(cfg, out, known))
        return self.modified(head, known)

    def warnings(self, modules: set, blocks: dict) -> dict[str, list[str]]:
        """Disallowed warnings of every module whose inputs differ from the verified commit."""
        drafts = {p for p, s in frozen_paths(self.cfg, self.tree, "HEAD").items() if s == "DRAFT_SORRY"}
        result = {}
        for m in sorted(modules):
            block = blocks.get(m)
            if block and block.action in ("Built", "Replayed"):
                found = [t for level, t in block.messages if level == "warning"]
            else:
                found = self.trace_warnings(m)
                if found is None:
                    found = self.elaborate_warnings(m)
            bad = [w for w in found if not allowed_warning(w, module_file(m), drafts)]
            if bad:
                result[m] = bad
        return result

    def trace_warnings(self, module: str) -> list[str] | None:
        """Warnings recorded by whichever worktree compiled the same inputs, or None."""
        relative = Path(".lake/build/lib/lean") / Path(module_file(module)).with_suffix(".trace")
        try:
            wanted = json.loads((self.package / relative).read_text())["depHash"]
        except (OSError, ValueError, KeyError):
            return None
        trees = [self.tree, *sorted(self.cfg.worktree_root.glob("*")), self.cfg.repo]
        for tree in trees:
            try:
                trace = json.loads((tree / self.cfg.package_dir / relative).read_text())
                if trace["depHash"] == wanted and trace.get("synthetic") is False:
                    return [e["message"] for e in trace["log"] if e["level"] in ("warning", "error")]
            except (OSError, ValueError, KeyError, TypeError):
                continue
        return None

    def elaborate_warnings(self, module: str) -> list[str]:
        self.rechecked.add(module)
        rc, out = self.command("warnings", shlex.split(self.cfg.lake_cmd)
                               + ["lean", module_file(module), "--", "--json"])
        found = []
        for line in out.splitlines():
            try:
                d = json.loads(line)
                if d["severity"] in ("warning", "error"):
                    pos = d["pos"]
                    found.append(f"{module_file(module)}:{pos['line']}:{pos['column']}: {d['data']}")
            except (ValueError, KeyError, TypeError):
                continue
        if rc and not found:
            found.append(f"elaboration failed with status {rc}: {out[-500:]}")
        return found

    def base_is_clean(self, base: str, checked: str) -> None:
        names, self.names = self.names, []
        self.reset(base)
        failure = self.verify(checked)
        self.names = names
        if failure:
            raise PipelineError(f"the campaign branch itself fails ({failure.phase}); nothing was "
                                f"rejected:\n{failure.text[-TAIL:]}")

    # -- one landing

    def land_once(self) -> bool:
        """Process one batch.  Returns True if it removed an entry from the queue."""
        cfg = self.cfg
        entries = set(queued(cfg))
        if not entries:
            return False
        self.seconds, self.compiled, self.reused, self.rechecked, self.names = {}, set(), set(), set(), []
        started = self.phase("fetch")
        self.prepare_tree()
        local, remote = self.tip(), self.remote_tip()
        base = self.starting_point(local, remote)
        self.timed("fetch", started)
        ready, already, invalid = self.load(base)
        if already:
            if base == remote and base != local:
                self.check_can_advance(local, base)
                self.advance(local, base)
                local = base
            for p in already:
                if is_ancestor(cfg.repo, p.data["tip"], self.tip()):
                    finish_entry(cfg, p, "landed", note="already on the campaign branch")
                    self.say(f"{p.name} is already on the campaign branch")
        interface = [p for p in ready if p.data.get("interface") is True]
        batch = interface[:1] if interface else ready
        rejected = [(p, reason, "") for p, reason in invalid]
        self.names = [p.name for p in batch]
        waits = {p.name: round((time.time_ns() - p.data["submitted_ns"]) / 1e9, 1) for p in batch}
        merged, conflicts = [], []
        while batch:
            self.names = [p.name for p in batch]
            merged, conflicts = self.merge(base, batch)
            if not merged:
                break
            failure = self.verify(local, merged)
            if failure is None:
                break
            graph = import_graph(cfg, self.package)
            output = "" if failure.phase in ("build", "warnings") else failure.text
            blamed = culprits(cfg, failure.modules, output, merged, graph)
            if not blamed:
                self.base_is_clean(base, local)
                if len(merged) > 1:
                    # Cannot attribute: try the first packet alone; the others stay queued.
                    self.say(f"{failure.phase} failure not attributable; trying {merged[0].name} alone")
                    batch = merged[:1]
                    continue
                blamed = [(merged[0], ["not attributable to a module; the campaign branch alone passes"])]
            for p, why in blamed:
                reason = f"{failure.phase} failed: {', '.join(why[:10])}"
                self.say(f"drop {p.name}: {reason}")
                rejected.append((p, reason, failure.text[-TAIL:]))
            dropped = {p.path for p, _ in blamed}
            batch = [p for p in batch if p.path not in dropped]
            merged = []
        rejected += [(p, reason, "") for p, reason in conflicts]
        if merged:
            self.finish_landing(local, remote, base, merged, rejected, waits)
        for p, reason, tail in rejected:
            finish_entry(cfg, p, "rejected", reason=reason, log_tail=tail)
            self.say(f"rejected {p.name}: {reason}")
        self.names = []
        return bool(entries - set(queued(cfg)))

    def finish_landing(self, local, remote, base, merged, rejected, waits) -> None:
        cfg = self.cfg
        self.names = [p.name for p in merged]
        verified = git(self.tree, "rev-parse", "HEAD")
        record = {
            "time": utcnow(), "base": base, "commit": verified,
            "packets": [{"name": p.name, "tip": p.data["tip"], "summary": p.data["summary"],
                         "engine": p.data.get("engine"), "submitted": p.data.get("submitted"),
                         "queue_wait_seconds": waits[p.name]} for p in merged],
            "modules_changed": sorted({m for p in merged for m in p.modules}),
            "modules_compiled": sorted(self.compiled), "modules_reused": sorted(self.reused),
            "modules_rechecked": sorted(self.rechecked),
            "seconds": self.seconds,
            "dropped": [{"name": p.name, "reason": reason} for p, reason, _ in rejected],
        }
        ledger = self.package / LEDGER
        ledger.parent.mkdir(parents=True, exist_ok=True)
        before = ledger.read_text(encoding="utf-8") if ledger.exists() else ""
        if before and not before.endswith("\n"):
            before += "\n"
        ledger.write_text(before + json.dumps(record) + "\n", encoding="utf-8")
        if cfg.hq_cmd:
            rc, out = self.command("hq", self.configured(cfg.hq_cmd, "", verified, []))
            extra = [f for f in dirty_files(self.tree) if f != cfg.prefix + LEDGER]
            unsafe = [f for f in extra if f.endswith(".lean")] + protected_files(cfg, self.tree, extra, (verified,))
            if rc not in (0, 3) or unsafe:
                # HQ is a report: its failure must not block verified work.
                record["hq_error"] = f"modified verified files: {unsafe}" if unsafe else out[-500:]
                self.say(f"warning: HQ output discarded: {record['hq_error']}")
                git(self.tree, "reset", "-q", "--hard", verified)
                git(self.tree, "clean", "-q", "-f", "-d")
                link_packages(cfg, self.tree)
        ledger.parent.mkdir(parents=True, exist_ok=True)
        ledger.write_text(before + json.dumps(record) + "\n", encoding="utf-8")
        if git(self.tree, "rev-parse", "HEAD") != verified:
            raise PipelineError("hq_cmd must not commit")
        git(self.tree, "add", "-f", "--", cfg.prefix + LEDGER)
        paths = "".join(f + "\0" for f in dirty_files(self.tree))
        run_git(self.tree, "update-index", "--add", "--remove", "-z", "--stdin", stdin=paths)
        trailer = coauthor(cfg, None)
        git(self.tree, "commit", "-q", "-m",
            f"land: {' '.join(self.names)}" + (f"\n\n{trailer}" if trailer else ""))
        self.phase("publish")
        final = self.publish(local, remote, git(self.tree, "rev-parse", "HEAD"))
        for p in merged:
            finish_entry(cfg, p, "landed", commit=final, verified=verified)
        self.say(f"landed {' '.join(self.names)} at {final[:12]}")

    def land(self) -> bool:
        for attempt in range(1, MAX_ATTEMPTS + 1):
            try:
                return self.land_once()
            except Restart as e:
                self.say(f"{e}; starting again (attempt {attempt})")
        raise PipelineError("the remote keeps moving; giving up for now")


def acquire_lock(cfg: Config) -> int | None:
    cfg.queue_dir.mkdir(parents=True, exist_ok=True)
    fd = os.open(cfg.queue_dir / "integrator.lock", os.O_RDWR | os.O_CREAT, 0o644)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        os.close(fd)
        return None
    return fd


def run(cfg: Config, loop: bool, interval: float) -> int:
    while True:
        fd = acquire_lock(cfg)
        if fd is None:
            print("land: another integrator (or a build it left behind) holds the lock", file=sys.stderr)
            if not loop:
                return 2
        else:
            state = {"pid": os.getpid(), "phase": "idle", "since": time.time(), "packets": []}
            try:
                integrator = Integrator(cfg, fd)
                # An interface packet or an isolated packet leaves others queued: continue.
                while integrator.land():
                    pass
            except Exception as e:
                state.update(phase="error", error=str(e)[-TAIL:])
                print(f"land: {e}", file=sys.stderr, flush=True)
                if not isinstance(e, PipelineError):
                    traceback.print_exc()
                if not loop:
                    return 1
            finally:
                write_json(cfg.queue_dir / "state.json", state)
                os.close(fd)
            if not loop:
                return 0
        time.sleep(interval)


# ---------------------------------------------------------------- status

def read_json(path: Path) -> dict | None:
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None


def alive(pid: int) -> bool:
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        pass
    return True


def status(cfg: Config) -> dict:
    now = time.time()
    state = read_json(cfg.queue_dir / "state.json") or {"phase": "idle", "since": None, "packets": []}
    if state["phase"] not in ("idle", "error") and not alive(state.get("pid", -1)):
        state["phase"] = f"interrupted during {state['phase']}"
    state["age_seconds"] = round(now - state["since"]) if state.get("since") else None
    queue = []
    for path in queued(cfg):
        d = read_json(path)
        if d:
            name, tip = clean_text(d.get("name", "")), str(d.get("tip", ""))
            waiting = [k for k in APPROVAL_KINDS if (k == "review" and cfg.require_review
                       or k == "policy" and d.get("policy")) and not approved(cfg, k, name, tip)]
            queue.append({"name": name, "tip": tip, "summary": clean_text(d.get("summary", "")),
                          "interface": d.get("interface") is True, "policy": d.get("policy") is True,
                          "awaiting": waiting,
                          "wait_seconds": round(now - d.get("submitted_ns", 0) / 1e9)})
    ledger = run_git(cfg.repo, "show", f"{cfg.branch}:{cfg.prefix}{LEDGER}", check=False)
    landings = []
    for line in ledger.stdout.splitlines()[-10:] if ledger.returncode == 0 else []:
        try:
            landings.append(json.loads(line))
        except ValueError:
            continue
    rejected = [d for p in sorted((cfg.queue_dir / "rejected").glob("*.json")) if (d := read_json(p))]
    return {"integrator": state, "queue": queue, "landings": landings,
            "rejected": [{k: clean_text(d.get(k, "")) if k == "name" else d.get(k)
                          for k in ("name", "finished", "reason", "log_tail")}
                         for d in rejected[-10:]], "rejected_total": len(rejected)}


def print_status(s: dict) -> None:
    i = s["integrator"]
    age = f" for {i['age_seconds']}s" if i["age_seconds"] is not None else ""
    print(f"integrator: {i['phase']}{age} {' '.join(i['packets'])}".rstrip())
    if i.get("error"):
        print("  " + i["error"].replace("\n", "\n  "))
    print(f"queue ({len(s['queue'])}):")
    for q in s["queue"]:
        flags = "".join(f" [{f}]" for f in ("interface", "policy") if q[f])
        flags += "".join(f" [awaiting {k} approval]" for k in q["awaiting"])
        print(f"  {q['name']}{flags} waiting {q['wait_seconds']}s: {q['summary']}")
    print("last landings:")
    for r in s["landings"]:
        print(f"  {r['time']} {r['commit'][:12]} {' '.join(p['name'] for p in r['packets'])}")
    print(f"rejected ({s['rejected_total']}):")
    for r in s["rejected"]:
        print(f"  {r['finished']} {r['name']}: {r['reason']}")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(allow_abbrev=False, description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    add_config_argument(ap)
    sub = ap.add_subparsers(dest="command", required=True)
    p = sub.add_parser("submit", allow_abbrev=False, help="commit a worktree's changes and queue them")
    p.add_argument("name")
    p.add_argument("--owned", action="append", required=True, help="repo-relative path (repeatable)")
    p.add_argument("--summary", required=True)
    p.add_argument("--interface", action="store_true", help="changes interfaces: land alone, first")
    p.add_argument("--policy", action="store_true", help="orchestrator-reviewed change of protected files")
    p.add_argument("--engine", help="who produced the work (selects the co-author line)")
    p = sub.add_parser("approve", allow_abbrev=False, help="approve one tip (orchestrator or review runner only)")
    p.add_argument("name")
    p.add_argument("tip")
    p.add_argument("--kind", choices=APPROVAL_KINDS, required=True)
    p = sub.add_parser("run", allow_abbrev=False, help="land queued packets")
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--once", action="store_true", help="drain the queue, then exit")
    mode.add_argument("--loop", action="store_true", help="keep polling the queue")
    p.add_argument("--interval", type=float, default=20, help="seconds between polls (default 20)")
    p = sub.add_parser("status", allow_abbrev=False, help="show queue, running phase, landings and rejections")
    p.add_argument("--json", action="store_true")
    args = ap.parse_args(argv)
    try:
        cfg = load_config(args)
        if args.command == "submit":
            entry = submit(cfg, args.name, args.owned, args.summary, args.interface, args.policy, args.engine)
            print(f"queued {entry.name}")
        elif args.command == "approve":
            print(f"approved {approve(cfg, args.kind, args.name, args.tip)}")
        elif args.command == "run":
            return run(cfg, args.loop, args.interval)
        elif args.json:
            print(json.dumps(status(cfg), indent=2))
        else:
            print_status(status(cfg))
    except PipelineError as e:
        print(f"land: {e}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
