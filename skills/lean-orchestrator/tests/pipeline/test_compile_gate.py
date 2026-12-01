"""Tests for compile_gate.py using a fake `lean.real` (no Lean or Mathlib needed).

Run: python3 -m unittest tests.test_compile_gate   (from the pipeline directory)
"""
import json
import os
import signal
import subprocess
import sys
import tempfile
import time
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
PIPE = os.path.join(os.path.dirname(os.path.dirname(HERE)), "scripts", "pipeline")
GATE = os.path.join(PIPE, "compile_gate.py")
sys.path.insert(0, PIPE)
import compile_gate  # noqa: E402

FAKE = """#!/bin/bash
# fake lean.real: records start/end times, sleeps, prints to both streams
n=$(basename "${@: -1}" .lean)
for a in "$@"; do case $a in *.lean) n=$(basename "$a" .lean);; esac; done
echo "start $n $(date +%%s%%N)" >> "$FAKE_LOG"
echo "out $n"; echo "err $n" >&2
sleep "${FAKE_SLEEP:-0.3}"
echo "end $n $(date +%%s%%N)" >> "$FAKE_LOG"
exit "${FAKE_EXIT:-0}"
"""


class GateCase(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        t = self.tmp.name
        self.tc = os.path.join(t, "toolchain")
        os.makedirs(os.path.join(self.tc, "bin"))
        self.real = os.path.join(self.tc, "bin", "lean.real")
        with open(self.real, "w") as f:
            f.write(FAKE.replace("%%", "%"))
        os.chmod(self.real, 0o755)
        self.gdir = os.path.join(t, "gate")
        self.log = os.path.join(t, "fake.log")
        self.procs = []
        self.addCleanup(self.reap)

    def reap(self):
        for p in self.procs:
            if p.poll() is None:
                p.kill()
            p.wait()

    def worktree(self, name):
        d = os.path.join(self.tmp.name, name)
        os.makedirs(os.path.join(d, ".git"), exist_ok=True)
        return d

    def env(self, **kw):
        e = dict(os.environ, LEAN_GATE_DIR=self.gdir, FAKE_LOG=self.log,
                 LEAN_GATE_SLOTS="1", LEAN_GATE_PER_WORKTREE="9", LEAN_GATE_INTEGRATOR_RESERVED="0")
        e.update(kw)
        return e

    def launch(self, wt, name, sleep=0.3, cls="worker", **kw):
        env = self.env(FAKE_SLEEP=str(sleep), LEAN_GATE_CLASS=cls, **kw)
        p = subprocess.Popen([sys.executable, GATE, "run", "--real", self.real, "--", name + ".lean"],
                             cwd=self.worktree(wt), env=env, stdout=subprocess.PIPE,
                             stderr=subprocess.PIPE, text=True)
        self.procs.append(p)
        return p

    def events(self):
        out = []
        if os.path.exists(self.log):
            with open(self.log) as f:
                for line in f:
                    kind, name, ns = line.split()
                    out.append((kind, name, int(ns)))
        return out

    def order(self, kind="start"):
        return [n for k, n, _ in sorted(self.events(), key=lambda e: e[2]) if k == kind]

    def when(self, kind, name):
        return next(ns for k, n, ns in self.events() if k == kind and n == name) / 1e9

    def wait_for(self, kind, name, timeout=5):
        end = time.time() + timeout
        while time.time() < end:
            if any(k == kind and n == name for k, n, _ in self.events()):
                return
            time.sleep(0.02)
        self.fail("timeout waiting for %s %s" % (kind, name))

    def finish(self):
        for p in self.procs:
            if p.poll() is None and p.pid:
                p.wait(timeout=20)

    def max_overlap(self):
        pts = sorted([(ns, 1) for k, _, ns in self.events() if k == "start"] +
                     [(ns, -1) for k, _, ns in self.events() if k == "end"])
        cur = best = 0
        for _, d in pts:
            cur += d
            best = max(best, cur)
        return best


class TestScheduling(GateCase):
    def test_slot_limit(self):
        for i in range(5):
            self.launch("wt", "m%d" % i, sleep=0.3, LEAN_GATE_SLOTS="2")
        self.finish()
        self.assertEqual(len(self.order()), 5)
        self.assertEqual(self.max_overlap(), 2)

    def test_fifo(self):
        self.launch("wt", "a", sleep=0.6)
        self.wait_for("start", "a")
        for n in "bcd":
            self.launch("wt", n, sleep=0.1)
            time.sleep(0.1)
        self.finish()
        self.assertEqual(self.order(), list("abcd"))

    def test_class_priority(self):
        self.launch("wt", "a", sleep=0.6)
        self.wait_for("start", "a")
        for n, cls in (("low", "low"), ("work", "worker"), ("integ", "integrator")):
            self.launch("wt", n, sleep=0.1, cls=cls)
            time.sleep(0.1)
        self.finish()
        self.assertEqual(self.order(), ["a", "integ", "work", "low"])

    def test_worktree_cap_skips_without_losing_place(self):
        env = dict(LEAN_GATE_SLOTS="2", LEAN_GATE_PER_WORKTREE="1")
        self.launch("w1", "a", sleep=0.8, **env)
        self.wait_for("start", "a")
        self.launch("w1", "b", sleep=0.2, **env)       # at cap: must wait for a
        time.sleep(0.1)
        self.launch("w2", "c", sleep=0.2, **env)       # later ticket, other worktree: goes first
        time.sleep(0.1)
        self.launch("w2", "d", sleep=0.2, **env)       # w2 at cap while c runs
        time.sleep(0.1)
        self.launch("w1", "e", sleep=0.2, **env)       # queued behind b in the same worktree
        self.finish()
        self.assertLess(self.when("start", "c"), self.when("start", "b"))
        self.assertGreaterEqual(self.when("start", "b"), self.when("end", "a"))
        # b keeps its place: it starts before the later w1 ticket e
        self.assertLess(self.when("start", "b"), self.when("start", "e"))
        self.assertGreaterEqual(self.when("start", "d"), self.when("end", "c"))

    def test_integrator_reserved_slot(self):
        env = dict(LEAN_GATE_INTEGRATOR_RESERVED="1")
        self.launch("wt", "a", sleep=0.6, **env)
        self.wait_for("start", "a")
        self.launch("wt", "w", sleep=0.1, **env)
        self.launch("wt", "i", sleep=0.1, cls="integrator", **env)
        self.finish()
        self.assertLess(self.when("start", "i"), self.when("end", "a"))   # ran alongside a
        self.assertGreaterEqual(self.when("start", "w"), self.when("end", "a"))

    def test_kill9_running_releases_slot_and_child(self):
        a = self.launch("wt", "a", sleep=30)
        self.wait_for("start", "a")
        b = self.launch("wt", "b", sleep=0.1)
        time.sleep(0.4)
        self.assertEqual(self.order(), ["a"])
        t = time.time()
        a.send_signal(signal.SIGKILL)
        b.wait(timeout=10)
        self.assertLess(time.time() - t, 3)
        self.assertEqual(self.order(), ["a", "b"])
        self.assertEqual(self.order("end"), ["b"])  # a's compile died with the gate

    def test_kill9_waiting_ticket_is_ignored(self):
        a = self.launch("wt", "a", sleep=0.8)
        self.wait_for("start", "a")
        b = self.launch("wt", "b", sleep=0.1)
        time.sleep(0.2)
        self.launch("wt", "c", sleep=0.1)
        time.sleep(0.2)
        b.send_signal(signal.SIGKILL)
        self.finish()
        self.assertEqual(self.order(), ["a", "c"])
        self.assertEqual(os.listdir(os.path.join(self.gdir, "tickets")), [])

    def test_live_config_file(self):
        os.makedirs(self.gdir)
        with open(os.path.join(self.gdir, "config.json"), "w") as f:
            json.dump({"slots": 3, "per_worktree": 5}, f)
        env = self.env()
        for k in ("LEAN_GATE_SLOTS", "LEAN_GATE_PER_WORKTREE"):
            del env[k]
        procs = [subprocess.Popen([sys.executable, GATE, "run", "--real", self.real, "--", "m%d.lean" % i],
                                  cwd=self.worktree("wt"), env=dict(env, FAKE_SLEEP="0.4"),
                                  stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL) for i in range(5)]
        self.procs += procs
        self.finish()
        self.assertEqual(self.max_overlap(), 3)


class TestRunBehaviour(GateCase):
    def test_output_exit_code_and_log(self):
        p = self.launch("wt", "mod", sleep=0.05, FAKE_EXIT="3")
        out, err = p.communicate(timeout=10)
        self.assertEqual((out, err, p.returncode), ("out mod\n", "err mod\n", 3))  # no gate noise
        files = os.listdir(os.path.join(self.gdir, "log"))
        self.assertEqual(len(files), 1)
        rec = json.loads(open(os.path.join(self.gdir, "log", files[0])).read())
        for k in ("time", "worktree", "class", "module", "file", "source_sha256", "wait_s",
                  "run_s", "cpu_s", "max_rss_mb", "exit", "key"):
            self.assertIn(k, rec)
        self.assertEqual((rec["exit"], rec["module"], rec["class"]), (3, "mod", "worker"))
        self.assertEqual(rec["worktree"], os.path.realpath(os.path.join(self.tmp.name, "wt")))

    def test_gate_failure_fails_open(self):
        p = self.launch("wt", "x", sleep=0.05, LEAN_GATE_DIR="/proc/nonexistent/gate")
        out, _ = p.communicate(timeout=10)
        self.assertEqual((out, p.returncode), ("out x\n", 0))

    def test_passthrough_needs_no_gate_state(self):
        subprocess.run([sys.executable, GATE, "install", "--toolchain", self.tc], check=True,
                       stdout=subprocess.DEVNULL)
        lean = os.path.join(self.tc, "bin", "lean")
        for args in (["--version"], ["--print-prefix"], ["--deps", "a.lean"], ["--server"]):
            r = subprocess.run([lean] + args, env=self.env(FAKE_SLEEP="0"), capture_output=True,
                               text=True, cwd=self.tmp.name)
            self.assertEqual(r.returncode, 0)
            self.assertTrue(r.stdout.startswith("out "), r.stdout)
        self.assertFalse(os.path.exists(self.gdir))
        # a compile goes through the gate
        subprocess.run([lean, "z.lean"], env=self.env(FAKE_SLEEP="0"), cwd=self.worktree("wt"),
                       capture_output=True, check=True)
        self.assertTrue(os.path.isdir(os.path.join(self.gdir, "log")))
        # overhead of the pass-through path
        t = time.time()
        for _ in range(20):
            subprocess.run([lean, "--version"], env=self.env(FAKE_SLEEP="0"), capture_output=True)
        t_wrap = (time.time() - t) / 20
        t = time.time()
        for _ in range(20):
            subprocess.run([self.real, "--version"], env=self.env(FAKE_SLEEP="0"), capture_output=True)
        self.assertLess(t_wrap - (time.time() - t) / 20, 0.04)

    def test_uninstall_restores(self):
        orig = os.path.join(self.tc, "bin", "lean")
        with open(orig, "w") as f:
            f.write("#!/bin/bash\n# original\n")
        os.chmod(orig, 0o755)
        subprocess.run([sys.executable, GATE, "install", "--toolchain", self.tc], check=True,
                       stdout=subprocess.DEVNULL)
        self.assertIn("lean-gate wrapper", open(orig).read())
        subprocess.run([sys.executable, GATE, "install", "--toolchain", self.tc], check=True,
                       stdout=subprocess.DEVNULL)  # idempotent: keeps the original backup
        subprocess.run([sys.executable, GATE, "uninstall", "--toolchain", self.tc], check=True,
                       stdout=subprocess.DEVNULL)
        self.assertIn("# original", open(orig).read())

    def test_status_lists_running_and_waiting(self):
        self.launch("wt", "a", sleep=1.0)
        self.wait_for("start", "a")
        self.launch("wt", "b", sleep=0.1)
        time.sleep(0.4)
        r = subprocess.run([sys.executable, GATE, "status", "--json"], env=self.env(),
                           capture_output=True, text=True, check=True)
        rows = {(e["state"], e["module"]) for e in json.loads(r.stdout)["entries"]}
        self.assertEqual(rows, {("running", "a"), ("waiting", "b")})
        self.finish()


class TestUnits(unittest.TestCase):
    def test_key_ignores_directory_prefix_for_hashed_artifacts(self):
        def key(prefix, name):
            with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
                json.dump({"name": "A", "importArts": {"B": [[prefix + "/artifacts/" + name]]}}, f)
            self.addCleanup(os.unlink, f.name)
            return compile_gate.compile_key("s" * 64, f.name)[0]
        self.assertEqual(key("/x/cache", "0123456789abcdef.olean"), key("/y/other", "0123456789abcdef.olean"))
        self.assertNotEqual(key("/x", "0123456789abcdef.olean"), key("/x", "fedcba9876543210.olean"))
        # not content-addressed: only the source counts
        self.assertEqual(key("/x", "B.olean"), key("/y", "C.olean"))

    def test_config_precedence(self):
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, "config.json"), "w") as f:
                json.dump({"slots": 4, "class": "low"}, f)
            old = dict(os.environ)
            try:
                for k in compile_gate.ENV_KEYS.values():
                    os.environ.pop(k, None)
                cfg = compile_gate.load_config(d)
                self.assertEqual((cfg["slots"], cfg["class"], cfg["per_worktree"]), (4, "low", 2))
                os.environ["LEAN_GATE_SLOTS"] = "9"
                self.assertEqual(compile_gate.load_config(d)["slots"], 9)
            finally:
                os.environ.clear()
                os.environ.update(old)

    def test_worktree_and_module(self):
        with tempfile.TemporaryDirectory() as d:
            d = os.path.realpath(d)
            os.makedirs(os.path.join(d, ".git"))
            os.makedirs(os.path.join(d, "pkg", "A", "B"))
            open(os.path.join(d, "pkg", "lakefile.toml"), "w").close()
            self.assertEqual(compile_gate.worktree_of(os.path.join(d, "pkg", "A")), d)
            self.assertEqual(compile_gate.module_of(os.path.join(d, "pkg", "A", "B", "C.lean"), d), "A.B.C")


if __name__ == "__main__":
    unittest.main()
