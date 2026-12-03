"""Tests for lean_check.

Most tests drive a real daemon against a fake `lake` (a small language server
whose behaviour is controlled by words in the checked file).  One test uses the
real `lake` on a toy package without dependencies, if `lake` is available.

    python3 -m unittest discover -s <this directory> -p test_lean_check.py
"""

import contextlib
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
PIPE = HERE.parents[1] / "scripts" / "pipeline"
SCRIPT = PIPE / "lean_check.py"
sys.dont_write_bytecode = True
sys.path.insert(0, str(PIPE))
import lean_check as lc  # noqa: E402

FAKE_LAKE = r'''
import json, os, sys
from pathlib import Path
from urllib.parse import unquote, urlparse

def stale():
    return Path("stale").read_text().split() if Path("stale").exists() else []

def diagnostics(text):
    found = []
    if stale():
        found.append((0, 0, 1, "Imports are out of date and must be rebuilt; restart."))
    if Path("missing").exists():
        found.append((0, 0, 1, "missing data file for module "
                      + Path("missing").read_text()))
    for number, line in enumerate(text.split("\n")):
        for word, severity in (("ERROR", 1), ("WARN", 2), ("INFO", 3)):
            if word in line:
                units = len(line[:line.index(word)].encode("utf-16-le")) // 2
                found.append((number, units, severity, word.lower() + " here"))
    return found[::-1]

command = sys.argv[1]
if command == "env":
    print(os.getcwd())
elif command == "build":
    for module in stale():
        print("- " + module)
    sys.exit(3 if stale() else 0)
elif command == "lean":
    text = Path(sys.argv[2]).read_text()
    if "BROKEN" in text:
        sys.exit("lake: import failed to build")
    found = diagnostics(text)
    for line, column, severity, message in found:
        print(json.dumps({"pos": {"line": line + 1, "column": column}, "data": message,
                          "severity": ["error", "warning", "information"][severity - 1]}))
    sys.exit(any(item[2] == 1 for item in found))
else:
    def log(*words):
        with open("events.log", "a") as stream:
            print(*words, file=stream)

    def send(message):
        body = json.dumps(message).encode()
        sys.stdout.buffer.write(b"Content-Length: %d\r\n\r\n" % len(body) + body)
        sys.stdout.buffer.flush()

    def once(word, text):
        if word in text and not Path(word).exists():
            Path(word).touch()
            return True
        return False

    docs = {}
    log("serve")
    Path("restore").write_text(os.environ.get("LAKE_RESTORE_ARTIFACTS", "unset"))
    while True:
        header = sys.stdin.buffer.readline()
        if not header:
            break
        sys.stdin.buffer.readline()
        message = json.loads(sys.stdin.buffer.read(int(header.split()[1])))
        method, params = message.get("method"), message.get("params")
        reply = lambda result: send({"id": message["id"], "result": result})
        if method == "initialize":
            reply({})
            send({"id": "register", "method": "client/registerCapability", "params": {}})
        elif method in ("textDocument/didOpen", "textDocument/didChange"):
            doc = params["textDocument"]
            text = (doc["text"] if "text" in doc
                    else params["contentChanges"][0]["text"])
            docs[doc["uri"]] = text
            name = Path(unquote(urlparse(doc["uri"]).path)).name
            log(method.split("/")[1], name, params.get("dependencyBuildMode", ""))
            send({"method": "textDocument/publishDiagnostics", "params": {
                "uri": doc["uri"], "version": doc["version"], "diagnostics": [
                    {"range": {"start": {"line": l, "character": c}},
                     "severity": s, "message": m}
                    for l, c, s, m in diagnostics(text)]}})
        elif method == "textDocument/didClose":
            log("didClose", Path(params["textDocument"]["uri"]).name)
        elif method == "textDocument/waitForDiagnostics":
            text = docs[params["uri"]]
            if "CRASH_ALWAYS" in text or once("CRASH_ONCE", text):
                os._exit(1)
            if once("WORKER_ONCE", text):
                send({"id": message["id"],
                      "error": {"code": -32902, "message": "worker crashed"}})
            elif "HANG" not in text:
                reply({})
                if once("DIE_IDLE", text):
                    send({"method": "$/lean/fileProgress", "params": {
                        "textDocument": {"uri": params["uri"]},
                        "processing": [{"kind": 2}]}})
        elif method == "$/lean/plainGoal":
            at = params["position"]
            reply({"goals": [f"goal at {at['line']} {at['character']}"]})
        elif method == "shutdown":
            reply(None)
        elif method == "exit":
            break
'''


def wait_for(condition, seconds=10.0):
    limit = time.time() + seconds
    while not condition():
        if time.time() > limit:
            raise AssertionError("timed out")
        time.sleep(0.02)


class Package(unittest.TestCase):
    """A temporary package, a fake lake, and helpers to run daemon and client."""

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        base = Path(temporary.name).resolve()
        self.root = base / "pkg"
        self.root.mkdir()
        (self.root / "lakefile.lean").write_text("-- fake\n")
        fake = base / "lake"
        fake.write_text(f"#!{sys.executable}\n{FAKE_LAKE}")
        fake.chmod(0o755)
        self.lake = str(fake)
        self.mail = self.root / ".lake" / "lean-check"

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, "utf-8")
        return path

    def start(self, *extra):
        process = subprocess.Popen(
            [sys.executable, "-B", str(SCRIPT), "daemon", "--root", str(self.root),
             "--lake", self.lake, *extra],
            stderr=subprocess.DEVNULL)
        self.addCleanup(self.finish, process)
        wait_for(lambda: (lc.heartbeat(self.mail) or {}).get("pid") == process.pid)
        return process

    def finish(self, process):
        if process.poll() is None:
            process.terminate()
            process.wait(10)

    def cli(self, *args):
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            code = lc.main([*args, "--root", str(self.root), "--lake", self.lake])
        return code, out.getvalue()

    def background_check(self, path, timeout):
        """A check in another process (cli() redirects this process's stdout, so not in a thread)."""
        process = subprocess.Popen(
            [sys.executable, "-B", str(SCRIPT), "check", str(path), "--root", str(self.root),
             "--lake", self.lake, "--timeout", str(timeout)],
            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        self.addCleanup(lambda: process.poll() is None and process.kill())
        return process

    def check(self, path, *extra, command="check"):
        code, out = self.cli(command, str(path), "--json", *extra)
        return code, json.loads(out)

    def events(self):
        path = self.root / "events.log"
        return path.read_text().splitlines() if path.exists() else []


class PureTests(unittest.TestCase):
    def test_header(self):
        text = ("/- c /- nested -/ -/\nmodule -- x\n\npublic import A.B--y\n"
                "public meta import all «C d».E\n/-! doc -/\nimport Not.This\n")
        block, modules = lc.header_of(text)
        self.assertEqual(modules, ["A.B", "«C d».E"])
        self.assertTrue(block.endswith("«C d».E"), block)
        self.assertEqual(lc.header_of("import A -- c\n\ndef x := 1\n"),
                         ("import A -- c", ["A"]))
        self.assertEqual(lc.header_of("-- c\ndef import_x := 1\n"), ("", []))

    def test_utf16_columns(self):
        line = "a 𝔸𝔸 b"
        self.assertEqual(lc.to_utf16(line, 5), 7)
        self.assertEqual(lc.from_utf16(line, 7), 5)

    def test_import_fingerprint(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "P").mkdir()
            (root / "P/A.lean").write_text("import P.B\n")
            (root / "P/B.lean").write_text("def b := 1\n")
            imports = lc.Imports(root, [root / ".lake/packages/x", Path("/elsewhere")])
            self.assertEqual(imports.dirs, [root])
            first = imports.fingerprint(["P.A", "Mathlib.X"])
            self.assertEqual({m for m, *_ in first}, {"P.A", "P.B", "Mathlib.X"})
            self.assertEqual(first, imports.fingerprint(["P.A", "Mathlib.X"]))
            (root / "P/B.lean").write_text("def b := 22\n")
            second = imports.fingerprint(["P.A", "Mathlib.X"])
            self.assertNotEqual(first, second)
            trace = root / ".lake/build/lib/lean/P/B.trace"
            trace.parent.mkdir(parents=True)
            trace.write_text("{}")
            third = imports.fingerprint(["P.A", "Mathlib.X"])
            self.assertNotEqual(second, third)
            self.assertTrue(imports.only_new_traces(second, third))
            self.assertFalse(imports.only_new_traces(third, second))
            self.assertFalse(imports.only_new_traces(first, third))  # source changed
            trace.write_text('{"rebuilt": true}')
            fourth = imports.fingerprint(["P.A", "Mathlib.X"])
            self.assertFalse(imports.only_new_traces(third, fourth))


class DaemonTests(Package):
    def test_diagnostics_output(self):
        file = self.write("A.lean", "x\n𝔸 ERROR\nINFO\nWARN\n")
        self.start()
        code, out = self.cli("check", str(file))
        lines = out.splitlines()
        self.assertEqual(code, 1, out)
        self.assertEqual(lines[:2], [f"{file}:2:2: error: error here",
                                     f"{file}:4:0: warning: warn here"])
        self.assertRegex(lines[-1],
                         r"^CHECK FAILED errors=1 warnings=1 time=\d+\.\d\d s$")
        self.assertNotIn("no daemon", out)
        self.assertIn("info: info here", self.cli("check", str(file), "--info")[1])
        file.write_text("WARN\n")
        code, out = self.cli("check", str(file))
        self.assertEqual(code, 0, out)
        self.assertIn("CHECK ok errors=0 warnings=1", out)

    def test_incremental_reopen_restart_and_lru(self):
        self.write("Dep.lean", "def d := 1\n")
        a = self.write("A.lean", "import Dep\nx\n")
        b, c = self.write("B.lean", "b\n"), self.write("C.lean", "c\n")
        self.start()
        self.check(a)
        self.check(a)                       # unchanged: nothing is sent
        a.write_text("import Dep\ny\n")
        self.check(a)
        self.assertEqual(self.events(), ["serve", "didOpen A.lean never",
                                         "didChange A.lean "])
        a.write_text("import Dep\nimport Other\ny\n")
        self.assertIn("import block", self.check(a)[1]["notes"][0])
        self.write("Dep.lean", "def d := 2222\n")
        self.assertIn("imported modules", self.check(a)[1]["notes"][0])
        self.assertIn("requested", self.check(a, command="restart")[1]["notes"][0])
        self.assertEqual(self.events()[-2:], ["didClose A.lean", "didOpen A.lean never"])
        self.check(b)
        self.check(a)
        self.check(c)                       # B is now the least recently used
        self.assertEqual(self.events()[-2:], ["didClose B.lean", "didOpen C.lean never"])
        code, out = self.cli("status")
        status = json.loads(out)
        self.assertEqual([Path(p).name for p in status["documents"]],
                         ["A.lean", "C.lean"])

    def test_goals(self):
        file = self.write("A.lean", "x\n𝔸ab\n")
        self.start()
        code, result = self.check(file, "--goals", "2:2")
        self.assertEqual(result["goals"]["goals"], ["goal at 1 3"])
        self.assertIn("goals at 2:2:\ngoal at 1 3\nCHECK ok",
                      self.cli("check", str(file), "--goals", "2:2")[1])

    def test_stale_imports(self):
        for name in ("Dep", "Fine"):
            self.write(f"{name}.lean", "")
        file = self.write("A.lean", "import Dep\nimport Fine\n")
        stale = self.write("stale", "Dep")
        self.start()
        code, result = self.check(file)
        self.assertEqual(code, 1)
        self.assertIn("run `lake build Dep`, then `lean_check.py restart FILE`",
                      " ".join(result["notes"]))
        stale.unlink()
        self.assertEqual(self.check(file, command="restart")[0], 0)
        self.assertEqual(self.events().count("didOpen A.lean never"), 2)

    def test_server_restores_artifacts(self):
        file = self.write("A.lean", "x\n")
        self.start()
        self.check(file)
        self.assertEqual((self.root / "restore").read_text(), "true")

    def test_missing_artifacts(self):
        file = self.write("A.lean", "import Dep\n")
        missing = self.write("missing", "P.Dep")
        self.start()
        code, result = self.check(file)
        self.assertEqual(code, 1)
        self.assertIn("run `LAKE_RESTORE_ARTIFACTS=true lake build P.Dep`, then "
                      "`lean_check.py restart FILE`", " ".join(result["notes"]))
        missing.unlink()
        self.assertEqual(self.check(file)[0], 0)     # a plain check reopens
        self.assertEqual(self.events().count("didOpen A.lean never"), 2)

    def test_server_and_worker_crashes(self):
        file = self.write("A.lean", "CRASH_ONCE\n")
        self.start()
        # A dead server is restarted; a crashed file worker only reopens its file, so that one
        # prover's crash does not restart the server that every prover of the shared tree uses.
        for word, note in (("CRASH_ONCE", "restarted it and retried"),
                           ("WORKER_ONCE", "reopened the file and retried")):
            file.write_text(word + "\n")
            code, result = self.check(file)
            self.assertEqual(code, 0, result)
            self.assertIn(note, result["notes"][0])
        file.write_text("CRASH_ALWAYS\n")
        before = self.events().count("serve")
        code, result = self.check(file)
        self.assertEqual(code, 2)
        self.assertIn("exited", result["failure"])
        self.assertEqual(self.events().count("serve"), before + 1)  # one retry only
        file.write_text("DIE_IDLE\n")
        # The fake reports the dead worker just after its reply; under load the daemon sees it
        # either during this check (restart and retry) or at the next one (reopen).
        first = self.check(file)[1]["notes"]
        time.sleep(0.1)
        second = self.check(file)[1]["notes"]
        self.assertTrue(any("worker had failed" in n or "restarted it and retried" in n
                            for n in first + second), (first, second))

    def test_workers_check_files_at_once(self):
        # the shared prover tree: one file hangs, another prover's file is still checked
        hang, fine = self.write("A.lean", "HANG\n"), self.write("B.lean", "fine\n")
        self.start("--workers", "2", "--max-open", "4")
        slow = self.background_check(hang, 4)
        time.sleep(0.5)
        started = time.time()
        self.assertEqual(self.check(fine)[0], 0)
        self.assertLess(time.time() - started, 3.0)     # not queued behind the hanging file
        self.assertEqual(slow.wait(30), 2)

    def test_second_check_of_a_busy_file_gives_the_worker_back(self):
        hang, fine = self.write("A.lean", "HANG\n"), self.write("B.lean", "fine\n")
        os.environ["LEAN_CHECK_BUSY_FILE_WAIT"] = "0.5"
        self.addCleanup(os.environ.pop, "LEAN_CHECK_BUSY_FILE_WAIT", None)
        self.start("--workers", "2", "--max-open", "4")
        first = self.background_check(hang, 6)
        time.sleep(0.5)
        started = time.time()
        code, out = self.cli("check", str(hang), "--timeout", "6")
        self.assertEqual(code, 2)
        self.assertIn("still running", out)
        self.assertLess(time.time() - started, 3.0)       # not held until the first check's deadline
        self.assertEqual(self.check(fine)[0], 0)            # and the other worker is free
        first.wait(30)

    def test_worker_crash_at_the_first_check_reopens(self):
        file = self.write("A.lean", "WORKER_ONCE\n")
        self.start()
        code, result = self.check(file)                     # the server starts inside this check
        self.assertEqual(code, 0, result)
        self.assertIn("reopened the file and retried", result["notes"][0])

    def test_one_worker_queues(self):
        hang, fine = self.write("A.lean", "HANG\n"), self.write("B.lean", "fine\n")
        self.start()                                      # default --workers 1: the old behaviour
        slow = self.background_check(hang, 3)
        time.sleep(0.5)
        started = time.time()
        self.check(fine)
        self.assertGreater(time.time() - started, 1.5)
        slow.wait(30)

    def test_timeout_then_recover(self):
        file = self.write("A.lean", "HANG\n")
        self.start()
        code, out = self.cli("check", str(file), "--timeout", "1")
        self.assertEqual(code, 2)
        self.assertIn("timed out", out)
        self.assertIn("CHECK FAILED", out.splitlines()[-1])
        file.write_text("fine\n")
        self.assertEqual(self.check(file)[0], 0)

    def test_memory_limit_keeps_one_document(self):
        a, b = self.write("A.lean", "a\n"), self.write("B.lean", "b\n")
        self.start("--max-rss-mb", "-1")
        self.check(a)
        self.check(b)
        wait_for(lambda: "didClose A.lean" in self.events())
        self.assertNotIn("didClose B.lean", self.events())

    def test_one_daemon_stop_and_rejections(self):
        daemon = self.start()
        second = subprocess.run(
            [sys.executable, "-B", str(SCRIPT), "daemon", "--root", str(self.root)],
            capture_output=True, text=True, timeout=10)
        self.assertEqual(second.returncode, 2)
        self.assertIn("already serving", second.stderr)
        outside = self.root.parent / "Out.lean"
        outside.write_text("x\n")
        code, result = self.check(outside)
        self.assertEqual(code, 2)
        self.assertIn("inside", result["failure"])
        expired = self.mail / "req" / ("0" * 32 + ".json")
        lc.write_json(expired, {"cmd": "stop", "deadline": time.time() - 1})
        wait_for(lambda: not expired.exists())
        self.assertIsNone(daemon.poll())
        self.assertEqual(self.cli("stop"), (0, "daemon stopped\n"))
        daemon.wait(10)
        self.assertEqual(self.cli("stop"), (0, "no daemon\n"))
        self.assertEqual(self.cli("status"), (1, "no daemon\n"))

    def test_stop_interrupts_a_check(self):
        file = self.write("A.lean", "HANG\n")
        daemon = self.start()
        client = subprocess.Popen(
            [sys.executable, "-B", str(SCRIPT), "check", str(file), "--lake", self.lake],
            stdout=subprocess.PIPE, text=True)
        wait_for(lambda: "didOpen A.lean never" in self.events())
        self.assertEqual(self.cli("stop")[0], 0)
        out = client.communicate(timeout=10)[0]
        self.assertEqual(client.returncode, 2, out)
        self.assertEqual(daemon.wait(10), 0)

    def test_idle_timeout(self):
        daemon = self.start("--idle-timeout", "0.3")
        self.assertEqual(daemon.wait(10), 0)
        self.assertFalse((self.mail / "heartbeat.json").exists())


class FallbackTests(Package):
    def test_no_daemon(self):
        file = self.write("A.lean", "ERROR\n")
        code, out = self.cli("check", str(file))
        self.assertEqual(code, 1, out)
        self.assertEqual(out.splitlines()[-2], "(no daemon: full check)")
        self.assertIn(f"{file}:1:0: error: error here", out)
        file.write_text("BROKEN\n")
        code, out = self.cli("check", str(file))
        self.assertEqual(code, 1)
        self.assertIn("import failed to build", out)

    def test_stale_heartbeat(self):
        file = self.write("A.lean", "ok\n")
        self.mail.mkdir(parents=True)
        lc.write_json(self.mail / "heartbeat.json", {"time": time.time() - 60})
        code, result = self.check(file)
        self.assertEqual((code, result["mode"]), (0, "full"))

    def test_daemon_dies_during_check(self):
        file = self.write("A.lean", "HANG\n")
        daemon = self.start()
        previous, lc.DEAD_AFTER = lc.DEAD_AFTER, 2.0
        self.addCleanup(setattr, lc, "DEAD_AFTER", previous)
        killer = subprocess.Popen(
            [sys.executable, "-c", "import os,signal,sys,time\n"
             "while not os.path.exists(sys.argv[2]): time.sleep(.02)\n"
             "os.kill(int(sys.argv[1]), signal.SIGKILL)",
             str(daemon.pid), str(self.root / "events.log")])
        code, result = self.check(file)
        killer.wait(10)
        self.assertEqual((code, result["mode"]), (0, "full"), result)


def real_lake():
    if not shutil.which("lake"):
        return False
    try:
        return subprocess.run(["lake", "--version"], capture_output=True,
                              timeout=20).returncode == 0
    except (OSError, subprocess.TimeoutExpired):
        return False


@unittest.skipUnless(real_lake(), "no working `lake` on PATH")
class RealLeanTest(Package):
    def setUp(self):
        super().setUp()
        self.lake = "lake"
        environment = mock.patch.dict(
            os.environ, {"LAKE_CACHE_DIR": str(self.root.parent / "cache")})
        environment.start()
        self.addCleanup(environment.stop)
        os.environ.pop("LAKE_RESTORE_ARTIFACTS", None)
        self.write("lakefile.lean",
                   "import Lake\nopen Lake DSL\npackage toy where\n"
                   "  enableArtifactCache := true\nlean_lib Toy\n")

    def build(self, target):
        subprocess.run(["lake", "build", target], cwd=self.root, check=True,
                       capture_output=True, timeout=120)

    def artifact(self, module, extension):
        return self.root / ".lake/build/lib/lean/Toy" / f"{module}.{extension}"

    def test_artifacts_only_in_cache(self):
        self.write("Toy/A.lean", "module\n\npublic def a : Nat := 1\n")
        self.write("Toy/B.lean",           # `Toy.A` is a private import
                   "module\n\nimport Toy.A\n\npublic def b : Nat := a\n")
        self.write("Toy/Other.lean", "module\n\npublic def other : Nat := 0\n")
        file = self.write("Toy/C.lean", "module\n\nimport Toy.B\n\nexample : Nat := b\n")
        for target in ("Toy.B", "Toy.Other"):
            self.build(target)
        shutil.rmtree(self.root / ".lake/build")      # as in a fresh worktree
        for target in ("Toy.B", "Toy.Other"):
            self.build(target)                         # reused from the cache
        for module in ("A", "B", "Other"):
            self.assertFalse(self.artifact(module, "olean").exists(), module)
        self.start()
        code, result = self.check(file)
        self.assertEqual((code, result["mode"]), (0, "daemon"), result)
        for module in ("A", "B"):
            self.assertTrue(self.artifact(module, "ir.sig").exists(), module)
        self.assertFalse(self.artifact("Other", "olean").exists())    # not imported
        file.write_text(file.read_text() + "example : Nat := b + 1\n")
        code, result = self.check(file)
        self.assertEqual((code, result["notes"]), (0, []), result)

    def test_imports_never_built_here(self):
        self.write("Toy/A.lean", "module\n\npublic def a : Nat := 1\n")
        self.write("Toy/B.lean", "module\n\nimport Toy.A\n\npublic def b : Nat := a\n")
        file = self.write("Toy/C.lean", "module\n\nimport Toy.B\n\nexample : Nat := b\n")
        self.build("Toy.B")
        shutil.rmtree(self.root / ".lake/build")
        self.start()
        code, result = self.check(file)
        self.assertEqual(code, 0, result)
        code, result = self.check(file)                # the new traces do not reopen
        self.assertEqual((code, result["notes"]), (0, []), result)

    def test_toy_package(self):
        dep = self.write("Toy/A.lean", "def a : Nat := 1\n")
        middle = self.write("Toy/B.lean", "import Toy.A\ndef b := a\n")
        file = self.write("Toy/C.lean",
                          "import Toy.B\ntheorem c : b = 1 := by\n  rfl\n")

        self.build("Toy.B")
        self.start()
        self.assertEqual(self.check(file)[0], 0)
        code, result = self.check(file, "--goals", "3:2")
        self.assertEqual(result["goals"]["goals"], ["⊢ b = 1"], result)
        file.write_text(file.read_text() + 'example : "𝔸" = 1 := rfl\n', "utf-8")
        code, result = self.check(file)
        self.assertEqual((code, result["diagnostics"][0]["line"]), (1, 4), result)
        daemon_column = result["diagnostics"][0]["column"]
        full = lc.full_check("lake", self.root, file, 60)
        self.assertEqual(daemon_column, full["diagnostics"][0]["column"], full)
        file.write_text("import Toy.B\ntheorem c : b = 1 := by\n  rfl\n")
        dep.write_text("def a : Nat := 2\n")          # changed, not yet rebuilt
        code, result = self.check(file)
        self.assertEqual(code, 1, result)
        self.assertIn("lake build Toy.B", " ".join(result["notes"]), result)
        self.build("Toy.B")
        code, result = self.check(file)                # rebuilt: real proof error
        self.assertEqual((code, result["diagnostics"][0]["line"]), (1, 3), result)
        self.assertTrue(middle.exists())


class PrecheckTest(unittest.TestCase):
    """The tree's pre-check hook (a shared prover tree refuses imports of other provers' unlanded files)."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tree = Path(tmp.name)
        (self.tree / "lean").mkdir()
        self.file = self.tree / "lean" / "A.lean"
        self.file.write_text("module\n")

    def hook(self, code: int, text: str) -> None:
        script = self.tree / "guard.sh"
        script.write_text(f"#!/bin/sh\necho '{text}'\nexit {code}\n")
        script.chmod(0o755)
        (self.tree / ".lean-check-precheck").write_text(str(script) + "\n")

    def test_no_marker_lets_the_check_proceed(self):
        lc.precheck(self.tree / "lean", self.file)

    def test_exit_two_refuses_with_the_reason(self):
        self.hook(2, "imports an unlanded module")
        with self.assertRaises(lc.CheckError) as e:
            lc.precheck(self.tree / "lean", self.file)
        self.assertIn("unlanded", str(e.exception))

    def test_other_exits_and_missing_commands_proceed(self):
        self.hook(1, "a bug in the guard")
        lc.precheck(self.tree / "lean", self.file)
        (self.tree / ".lean-check-precheck").write_text(str(self.tree / "missing.sh"))
        lc.precheck(self.tree / "lean", self.file)


if __name__ == "__main__":
    unittest.main()
