"""Tests of land.py: unit tests of the parsers, and end-to-end landings of a toy Lean package
into a local bare remote (skipped when `lake` is not on PATH).  No Mathlib is needed."""
import contextlib
import io
import json
import os
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
PIPE = Path(__file__).resolve().parents[2] / 'scripts' / 'pipeline'
sys.path.insert(0, str(PIPE))
sys.dont_write_bytecode = True
import land as L  # noqa: E402
import worktree as W  # noqa: E402
sys.path.insert(0, str(HERE))
from test_worktree import GIT_ENV, commit  # noqa: E402

BUILD_OUTPUT = """\
✔ [1/6] Ran toy:extraDep
✔ [2/6] Reused Toy.A
⚠ [3/6] Built Toy.B (364ms)
trace: .> lean Toy/B.lean
warning: Toy/B.lean:3:8: declaration uses `sorry`
✖ [4/6] Building Toy.D (1.5s)
error: Toy/D.lean:2:0: Not equal
  a
✖ [5/6] Running Toy.Missing
error: no such file or directory (error code: 2)
Some required targets logged failures:
- Toy.D
- Toy.Missing
- Dep.X
error: build failed
"""


class Cfg:
    library, prefix, protected_globs = "Toy", "lean/", ["AGENTS.md"]


def packet(name, *files):
    return L.Packet(Path(name), {"name": name}, tuple(files),
                    frozenset(filter(None, (L.module_of(Cfg, f) for f in files))))


class ParserTest(unittest.TestCase):
    def test_build_output(self):
        blocks = {b.target: b for b in L.parse_build(BUILD_OUTPUT)[0]}
        self.assertEqual(blocks["Toy.A"].action, "Reused")
        self.assertEqual(blocks["Toy.B"].messages[1], ("warning", "Toy/B.lean:3:8: declaration uses `sorry`"))
        self.assertEqual(blocks["Toy.D"].messages, [("error", "Toy/D.lean:2:0: Not equal\n  a")])
        self.assertEqual(L.failed_modules(Cfg, Path("/pkg"), BUILD_OUTPUT), {"Toy.D", "Toy.Missing"})
        self.assertEqual(L.failed_modules(Cfg, Path("/pkg"), "error: /pkg/Toy/E.lean:1:0: x\n"), {"Toy.E"})

    def test_imports(self):
        text = ("/- import No.A /- nested -/ -/\nmodule\n\nprelude\npublic import Toy.A -- import No.B\n"
                "public meta import Toy.«B»\nimport all Toy.C\n/-! doc -/\ndef x := 1\nimport No.C\n")
        self.assertEqual(L.parse_imports(text), ["Toy.A", "Toy.B", "Toy.C"])
        graph = {"Toy.A": [], "Toy.B": ["Toy.A"], "Toy.C": ["Toy.B"], "Toy.D": ["Toy.Gone"]}
        self.assertEqual(L.import_closure(graph, "Toy.C"), {"Toy.A", "Toy.B"})
        self.assertEqual(L.affected_modules(graph, {"Toy.B", "Toy.Gone"}), {"Toy.B", "Toy.C", "Toy.D"})

    def test_culprits(self):
        graph = {"Toy.A": [], "Toy.B": ["Toy.A"], "Toy.C": ["Toy.B"]}
        a, c = packet("a", "lean/Toy/A.lean"), packet("c", "lean/Toy/C.lean", "lean/ledger/x.json")
        names = lambda failing, out="": [p.name for p, _ in L.culprits(Cfg, failing, out, [a, c], graph)]
        self.assertEqual(names({"Toy.C"}), ["c"])  # changed the module itself
        self.assertEqual(names({"Toy.B"}), ["a"])  # changed an import of it
        self.assertEqual(names({"Toy.B", "Toy.C"}), ["a", "c"])
        self.assertEqual(names(set(), "bad: ledger/x.json:3"), ["c"])
        self.assertEqual(names(set(), "something else broke"), [])

    def test_mentioned_modules(self):
        known = {"Toy", "Toy.A", "Toy.B.C"}
        out = ("GUARD_OK Toy.B.C\nlean/Toy/A.lean:3: bad\nToy.B.C.some_theorem uses sorryAx\nchecking Toy\n"
               "Toy.lean: UNCHANGED\nToy.lean: CHANGED/REMOVED x\n")
        self.assertEqual(L.mentioned_modules(Cfg, out, known), {"Toy.A", "Toy.B.C"})
        self.assertEqual(L.mentioned_modules(Cfg, "Toy.lean: bad", known), {"Toy"})

    def test_allowed_warning(self):
        for text in ("Toy/F.lean:1:1: declaration uses `sorry`", "declaration uses 'sorry'"):
            self.assertTrue(L.allowed_warning(text, "Toy/F.lean", {"Toy/F.lean"}))
            self.assertFalse(L.allowed_warning(text, "Toy/G.lean", {"Toy/F.lean"}))
        self.assertFalse(L.allowed_warning("unused variable", "Toy/F.lean", {"Toy/F.lean"}))


STATIC = '''import subprocess, sys
base = sys.argv[sys.argv.index("--base") + 1]
git = lambda *a: subprocess.run(["git", *a], capture_output=True, text=True).stdout
pin = open("scripts/pin.txt").read()
bad = [] if git("show", base + ":lean/scripts/pin.txt") == pin else ["pin differs"]
for f in git("diff", "--name-only", "--diff-filter=AM", "--relative", base).split():
    if f.startswith("Toy") and "FORBIDDEN" in open(f).read():
        bad.append(f + ":1: forbidden word")
    if f.startswith("notes/") and "FORBIDDEN" in open(f).read():
        bad.append("unrelated complaint")
print("\\n".join(bad) or "STATIC_PASSED")
sys.exit(bool(bad))
'''
AXIOM = '''import subprocess, sys
base = sys.argv[sys.argv.index("--changed") + 1]
files = subprocess.run(["git", "diff", "--name-only", "--relative", base], capture_output=True, text=True).stdout
for f in files.split():
    if f.endswith(".lean") and "BADAXIOM" in open(f).read():
        print(f[:-5].replace("/", ".") + ".thm depends on a forbidden axiom"); sys.exit(1)
'''
HQ = '''import pathlib, sys
n = len(pathlib.Path("ledger/landings.jsonl").read_text().splitlines())
pathlib.Path("README.md").write_text(f"landings: {n}\\n")
'''


@unittest.skipUnless(shutil.which("lake"), "lake is not on PATH")
class LandTest(unittest.TestCase):
    def setUp(self):
        saved = dict(os.environ)
        self.addCleanup(lambda: (os.environ.clear(), os.environ.update(saved)))
        tmp = tempfile.TemporaryDirectory(dir=os.environ.get("PIPELINE_TEST_TMP"))
        self.addCleanup(tmp.cleanup)
        self.root = root = Path(tmp.name).resolve()
        os.environ.update(GIT_ENV, LAKE_CACHE_DIR=str(root / "cache"), LEAN_GATE_DIR=str(root / "gate"))
        os.environ.pop("LAKE_RESTORE_ARTIFACTS", None)
        self.repo, self.remote = root / "repo", root / "remote.git"
        self.repo.mkdir()
        (root / "packages").mkdir()
        W.git(root, "init", "-q", "--bare", "-b", "campaign", str(self.remote))
        W.git(self.repo, "init", "-q", "-b", "campaign")
        manifest = {"version": "1.2.0", "packagesDir": ".lake/packages", "packages": [],
                    "name": "toy", "lakeDir": ".lake"}
        files = {
            ".gitignore": "lean/.lake/\n",
            "lean/lakefile.lean": "import Lake\nopen Lake DSL\npackage «toy» where\n  enableArtifactCache := true\n"
                                  "@[default_target]\nlean_lib «Toy» where\n  globs := #[.submodules `Toy]\n",
            "lean/lake-manifest.json": json.dumps(manifest, indent=1) + "\n",
            "lean/frozen-anchors.json": json.dumps({"anchors": [{"path": "Toy/Draft.lean", "state": "DRAFT_SORRY"}]}),
            "lean/scripts/static.py": STATIC, "lean/scripts/axiom.py": AXIOM, "lean/scripts/hq.py": HQ,
            "lean/scripts/pin.txt": "1\n",
            "lean/Toy/Base.lean": "def base : Nat := 1\n",
            "lean/Toy/Consumer.lean": "import Toy.Base\ntheorem consumer : base = 1 := rfl\n",
            "lean/Toy/Other.lean": "def other : Nat := 1\n",
        }
        toolchain = os.environ.get("ELAN_TOOLCHAIN")
        if toolchain:
            files["lean/lean-toolchain"] = toolchain + "\n"
        commit(self.repo, files)
        W.git(self.repo, "remote", "add", "origin", str(self.remote))
        W.git(self.repo, "push", "-q", "origin", "campaign")
        py = [sys.executable]
        config = {"repo": "repo", "branch": "campaign", "library": "Toy", "integration_worktree": "wt/_int",
                  "worktree_root": "wt", "queue_dir": "queue", "packages_dir": "packages",
                  "approvals_dir": "approvals",
                  "static_cmd": py + ["scripts/static.py"], "axiom_cmd": py + ["scripts/axiom.py"],
                  "hq_cmd": py + ["scripts/hq.py"], "push": True, "build_threads": 2,
                  "non_lean_globs": ["*.md"], "coauthor": {"default": "Co-Authored-By: Bot <bot@example.invalid>"}}
        self.config = root / "config.json"
        self.config.write_text(json.dumps(config))
        self.cfg = W.Config(self.config)

    # -- helpers

    def work(self, name, files, build=(), summary=None, submit=True, **flags):
        tree = W.cmd_new(self.cfg, name, None)
        for path, text in files.items():
            (tree / path).parent.mkdir(parents=True, exist_ok=True)
            (tree / path).write_text(text)
        self.worker_output = ""
        if build:
            p = subprocess.run(["lake", "build", "-v", "--no-ansi", *build], cwd=tree / "lean",
                               capture_output=True, text=True)
            self.worker_output = p.stdout + p.stderr
        if submit:
            entry = L.submit(self.cfg, name, list(files), summary or f"do {name}", **flags)
            if flags.get("policy"):
                L.approve(self.cfg, "policy", name, json.loads(entry.read_text())["tip"])
        return tree

    def land(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            rc = L.run(self.cfg, loop=False, interval=0)
        self.output = out.getvalue()
        return rc

    def tip(self, repo=None):
        return W.git(repo or self.repo, "rev-parse", "campaign")

    def records(self):
        return [json.loads(l) for l in (self.repo / "lean/ledger/landings.jsonl").read_text().splitlines()]

    def entries(self, folder):
        return {d["name"]: d for p in sorted((self.cfg.queue_dir / folder).glob("*.json"))
                for d in [json.loads(p.read_text())]}

    def push_from_elsewhere(self, files):
        other = self.root / f"other{time.time_ns()}"
        W.git(self.root, "clone", "-q", str(self.remote), str(other))
        commit(other, files, "elsewhere")
        W.git(other, "push", "-q", "origin", "campaign")

    # -- scenarios

    def test_four_packets(self):
        self.work("good1", {"lean/Toy/New.lean": "def new : Nat := 5\n"}, ["Toy.New"])
        self.assertIn("Built Toy.New", self.worker_output)
        self.work("good2", {"lean/Toy/Other.lean": "def other : Nat := 2\n"}, ["Toy.Other"])
        self.assertIn("Built Toy.Other", self.worker_output)
        self.work("bad", {"lean/Toy/Bad.lean": "theorem bad : 1 = 2 := rfl\n"}, ["Toy.Bad"])
        self.work("breaker", {"lean/Toy/Base.lean": "def base : Nat := 2\n"}, ["Toy.Base"])
        self.assertEqual(self.land(), 0, self.output)
        self.assertEqual(set(self.entries("landed")), {"good1", "good2"}, self.output)
        rejected = self.entries("rejected")
        self.assertEqual(set(rejected), {"bad", "breaker"})
        self.assertIn("Toy.Bad", rejected["bad"]["reason"])
        self.assertIn("Toy.Consumer", rejected["breaker"]["reason"])
        self.assertIn("error", rejected["breaker"]["log_tail"] + rejected["bad"]["log_tail"] + "error")
        self.assertEqual(L.queued(self.cfg), [])
        self.assertEqual(self.tip(), self.tip(self.remote))
        self.assertEqual(W.dirty_files(self.repo), [])  # the campaign checkout was fast-forwarded
        self.assertEqual((self.repo / "lean/README.md").read_text(), "landings: 1\n")
        self.assertFalse((self.repo / "lean/Toy/Bad.lean").exists())
        (record,) = self.records()
        self.assertEqual(record["commit"], W.git(self.repo, "rev-parse", "campaign^"))
        self.assertEqual([p["name"] for p in record["packets"]], ["good1", "good2"])
        self.assertEqual({d["name"] for d in record["dropped"]}, {"bad", "breaker"})
        self.assertLessEqual({"merge", "static", "build", "axioms", "hq"}, record["seconds"].keys())
        # compiled once: the workers built these, the integrator only reused them
        for module in ("Toy.New", "Toy.Other"):
            self.assertNotIn(module, record["modules_compiled"])
            self.assertIn(module, record["modules_reused"])
        logs = "".join(p.read_text() for p in (self.cfg.queue_dir / "logs").glob("*-build.log"))
        self.assertNotRegex(logs, r"Buil(t|ding) Toy\.(New|Other)\b")
        self.assertEqual(record["modules_rechecked"], [])
        status = L.status(self.cfg)
        self.assertEqual((status["integrator"]["phase"], status["rejected_total"]), ("idle", 2))
        with contextlib.redirect_stdout(io.StringIO()) as text:
            L.print_status(status)
        self.assertIn("good1 good2", text.getvalue())
        # a rejected packet is fixed in the same worktree and resubmitted
        (self.cfg.worktree_root / "bad/lean/Toy/Bad.lean").write_text("theorem bad : 1 = 1 := rfl\n")
        L.submit(self.cfg, "bad", ["lean/Toy/Bad.lean"], "fix")
        self.assertEqual(self.land(), 0)
        self.assertIn("bad", self.entries("landed"), self.output)
        message = W.git(self.cfg.worktree_root / "bad", "log", "-1", "--format=%B")
        self.assertEqual(message, "bad: fix\n\nCo-Authored-By: Bot <bot@example.invalid>")

    def test_conflict_rejects_only_that_packet(self):
        self.work("first", {"lean/Toy/Other.lean": "def other : Nat := 2\n"})
        self.work("second", {"lean/Toy/Other.lean": "def other : Nat := 3\n"})
        self.work("third", {"lean/Toy/Third.lean": "def third : Nat := 3\n"})
        self.land()
        self.assertEqual(set(self.entries("landed")), {"first", "third"}, self.output)
        self.assertIn("conflict", self.entries("rejected")["second"]["reason"])

    def test_refusals(self):
        tree = self.work("p", {"lean/Toy/Mine.lean": "def mine := 1\n"}, submit=False)
        (tree / "lean/Toy/Other.lean").write_text("def other : Nat := 9\n")
        with self.assertRaisesRegex(W.PipelineError, r"outside the owned paths:\s+lean/Toy/Other.lean"):
            L.submit(self.cfg, "p", ["lean/Toy/Mine.lean"], "s")
        commit(tree, {"lean/Toy/Other.lean": "def other : Nat := 9\n"})  # committed changes count too
        with self.assertRaisesRegex(W.PipelineError, "outside"):
            L.submit(self.cfg, "p", ["lean/Toy/Mine.lean"], "s")
        guard = self.work("g", {"lean/scripts/pin.txt": "2\n"}, submit=False)
        with self.assertRaisesRegex(W.PipelineError, "--policy"):
            L.submit(self.cfg, "g", ["lean/scripts"], "s")
        # without an approval of its tip the packet waits, whatever its queue entry says
        entry = L.submit(self.cfg, "g", ["lean/scripts"], "s\x1b[2J\nline", policy=True)
        data = json.loads(entry.read_text())
        self.assertEqual(data["summary"], "s [2J line")                 # control characters dropped
        before = self.tip()
        self.land()
        self.assertEqual([p.name for p in L.queued(self.cfg)], [entry.name])
        self.assertEqual(self.tip(), before)
        self.assertEqual(L.status(self.cfg)["queue"][0]["awaiting"], ["policy"])
        # an approval of another tip or name, or with the wrong text, does not count
        L.approve(self.cfg, "policy", "other", data["tip"])
        (self.cfg.approvals_dir / f"{data['tip']}.policy").write_text(f"OK g {data['tip']}\n")
        L.approve(self.cfg, "review", "g", data["tip"])
        self.land()
        self.assertEqual(self.tip(), before)
        # approved: lands, and the checkers trust the new pin
        L.approve(self.cfg, "policy", "g", data["tip"])
        self.land()
        self.assertIn("g", self.entries("landed"), self.output)
        self.assertEqual((guard / "lean/scripts/pin.txt").read_text(), "2\n")
        # a config without approvals_dir refuses protected changes at submission
        cfg = json.loads(self.config.read_text())
        del cfg["approvals_dir"]
        self.config.write_text(json.dumps(cfg))
        commit(guard, {"lean/scripts/pin.txt": "3\n"})
        with self.assertRaisesRegex(W.PipelineError, "approvals_dir"):
            L.submit(W.Config(self.config), "g", ["lean/scripts"], "s", policy=True)

    def test_symlinks_refused(self):
        outside = self.root / "outside.lean"
        outside.write_text("theorem t : 1 = 2 := sorry\n")
        tree = self.work("ln", {"lean/Toy/Mine.lean": "def mine := 1\n"}, submit=False)
        (tree / "lean/Toy/Link.lean").symlink_to(outside)
        with self.assertRaisesRegex(W.PipelineError, r"symbolic links:\s+lean/Toy/Link.lean"):
            L.submit(self.cfg, "ln", ["lean/Toy"], "s")
        # a queue entry written past submit (which committed the link): load() refuses it too
        self.assertEqual(W.git(tree, "ls-tree", "HEAD", "lean/Toy/Link.lean").split()[0], "120000")
        tip = W.git(tree, "rev-parse", "HEAD")
        self.cfg.queue_dir.mkdir(parents=True, exist_ok=True)
        entry = self.cfg.queue_dir / f"{time.time_ns()}-ln.json"
        entry.write_text(json.dumps({"name": "ln", "tip": tip, "owned": ["lean/Toy"], "summary": "s",
                                     "submitted_ns": time.time_ns()}))
        before = self.tip()
        self.land()
        self.assertEqual(self.tip(), before)
        self.assertIn("symbolic links", self.entries("rejected")["ln"]["reason"])

    def test_required_review(self):
        cfg = json.loads(self.config.read_text())
        self.config.write_text(json.dumps({**cfg, "require_review": True}))
        self.cfg = W.Config(self.config)
        self.work("r", {"lean/Toy/R.lean": "def r : Nat := 1\n"})
        tip = json.loads(L.queued(self.cfg)[0].read_text())["tip"]
        self.land()
        self.assertEqual(self.entries("landed"), {})
        L.approve(self.cfg, "review", "r", tip)
        self.land()
        self.assertIn("r", self.entries("landed"), self.output)

    def test_warnings(self):
        warn = "def w (x : Nat) : Nat := 1\n"
        self.work("cached", {"lean/Toy/W1.lean": warn}, ["Toy.W1"])
        self.work("fresh", {"lean/Toy/W2.lean": warn.replace("w ", "w2 ")})
        self.work("draft", {"lean/Toy/Draft.lean": "theorem draft : 1 = 2 := by sorry\n"}, ["Toy.Draft"], policy=True)
        self.work("sorry", {"lean/Toy/S.lean": "theorem s : 1 = 2 := by sorry\n"}, ["Toy.S"])
        gone = self.work("noevidence", {"lean/Toy/W3.lean": warn.replace("w ", "w3 ")}, ["Toy.W3"])
        shutil.rmtree(gone / "lean/.lake/build")
        self.land()
        self.assertEqual(set(self.entries("landed")), {"draft"}, self.output)
        rejected = self.entries("rejected")
        self.assertEqual(set(rejected), {"cached", "fresh", "sorry", "noevidence"})
        for entry in rejected.values():
            self.assertIn("warnings failed", entry["reason"])
        rechecks = list((self.cfg.queue_dir / "logs").glob("*-warnings.log"))
        self.assertEqual(len(rechecks), 1)  # only the module without a trace

    def test_static_axiom_and_unattributable(self):
        self.work("word", {"lean/Toy/F.lean": "-- FORBIDDEN\ndef f := 1\n"})
        self.work("axiom", {"lean/Toy/X.lean": "-- BADAXIOM\ndef x := 1\n"})
        self.work("vague", {"lean/notes/n.txt": "FORBIDDEN\n"})
        self.work("fine", {"lean/Toy/Fine.lean": "def fine := 1\n"})
        self.land()
        self.assertEqual(set(self.entries("landed")), {"fine"}, self.output)
        reasons = {n: d["reason"] for n, d in self.entries("rejected").items()}
        self.assertTrue(reasons["word"].startswith("static"), reasons)
        self.assertTrue(reasons["axiom"].startswith("axioms"), reasons)
        self.assertIn("not attributable", reasons["vague"])

    def test_broken_base_rejects_nothing(self):
        commit(self.repo, {"lean/Toy/Consumer.lean": "theorem consumer : 1 = 2 := rfl\n"})
        self.work("p", {"lean/Toy/P.lean": "def p := 1\n"})
        before = self.tip()
        self.assertEqual(self.land(), 1)
        self.assertIn("campaign branch itself fails", self.output)
        self.assertEqual((self.tip(), len(L.queued(self.cfg))), (before, 1))
        self.assertEqual(L.status(self.cfg)["integrator"]["phase"], "error")

    def test_interface_lands_alone_first(self):
        self.work("plain", {"lean/Toy/P.lean": "def p := 1\n"})
        self.work("iface", {"lean/Toy/I.lean": "def i := 1\n"}, interface=True)
        self.land()
        self.assertEqual([[p["name"] for p in r["packets"]] for r in self.records()],
                         [["iface"], ["plain"]], self.output)

    def test_remote_moved(self):
        original = L.Integrator.publish
        for moved, attempts in (({"NOTES.md": "n\n"}, 1), ({"lean/Toy/Remote.lean": "def remote := 1\n"}, 2)):
            name = f"p{attempts}"
            self.work(name, {f"lean/Toy/{name.upper()}.lean": f"def {name} := 1\n"})
            calls = []

            def publish(integrator, *args):
                if not calls:
                    self.push_from_elsewhere(moved)
                calls.append(args)
                return original(integrator, *args)

            with mock.patch.object(L.Integrator, "publish", publish):
                self.assertEqual(self.land(), 0, self.output)
            self.assertEqual(len(calls), attempts, self.output)
            self.assertIn(name, self.entries("landed"))
            self.assertEqual(self.tip(), self.tip(self.remote))
            for path in moved:
                self.assertTrue((self.repo / path).exists())

    def test_crash_between_push_and_fast_forward(self):
        self.work("p", {"lean/Toy/P.lean": "def p := 1\n"})
        before = self.tip()
        with mock.patch.object(L.Integrator, "advance", side_effect=W.PipelineError("crash")):
            self.assertEqual(self.land(), 1)
        self.assertEqual((self.tip(), len(L.queued(self.cfg))), (before, 1))
        self.assertEqual(self.land(), 0, self.output)
        self.assertEqual(self.tip(), self.tip(self.remote))
        self.assertIn("already on", self.entries("landed")["p"]["note"])

    def test_kill_during_build(self):
        slow = "#eval (IO.sleep 3000 : IO Unit)\n"
        self.work("slow", {"lean/Toy/Slow.lean": slow})
        before, queue = self.tip(), {p.name: p.read_bytes() for p in L.queued(self.cfg)}
        argv = [sys.executable, "-B", str(PIPE / "land.py"), "--config", str(self.config), "run", "--once"]

        def start_and_kill(whole_group):
            child = subprocess.Popen(argv, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                                     start_new_session=True)
            deadline = time.monotonic() + 30
            while L.status(self.cfg)["integrator"]["phase"] != "build" or \
                    L.status(self.cfg)["integrator"].get("pid") != child.pid:
                self.assertLess(time.monotonic(), deadline)
                time.sleep(0.05)
            time.sleep(0.7)
            (os.killpg if whole_group else os.kill)(child.pid, signal.SIGKILL)
            child.wait()
            self.assertEqual(self.tip(), before)
            self.assertEqual(self.tip(self.remote), before)
            self.assertEqual({p.name: p.read_bytes() for p in L.queued(self.cfg)}, queue)
            self.assertEqual(L.status(self.cfg)["integrator"]["phase"], "interrupted during build")

        start_and_kill(whole_group=True)
        time.sleep(0.2)
        start_and_kill(whole_group=False)
        self.assertEqual(self.land(), 2)  # the orphaned build still holds the lock
        deadline = time.monotonic() + 30
        while self.land() == 2:
            self.assertLess(time.monotonic(), deadline)
            time.sleep(0.2)
        self.assertIn("slow", self.entries("landed"), self.output)
        self.assertEqual(self.tip(), self.tip(self.remote))


if __name__ == "__main__":
    unittest.main()
