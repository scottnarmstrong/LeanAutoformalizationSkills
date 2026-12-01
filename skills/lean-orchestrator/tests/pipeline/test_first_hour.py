"""The first hour, end to end on a toy package (core Lean only; skipped without `lake`):
bootstrap commit with the shipped guards and the example configuration, a worktree, one
packet submitted and landed by the command-line tools; then packets that the static guards
or the axiom scan must refuse."""
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
SKILL = HERE.parents[1]
PIPE = SKILL / "scripts" / "pipeline"
sys.path.insert(0, str(HERE))
from test_worktree import GIT_ENV, commit  # noqa: E402

GUARDS = ("static_checks.py", "check_frozen_anchors.py", "check_duplicate_names.py",
          "axiom_check.py", "stmt_check.py", "StmtCheckDriver.lean")


@unittest.skipUnless(shutil.which("lake"), "lake is not on PATH")
class FirstHour(unittest.TestCase):
    def setUp(self):
        saved = dict(os.environ)
        self.addCleanup(lambda: (os.environ.clear(), os.environ.update(saved)))
        tmp = tempfile.TemporaryDirectory(dir=os.environ.get("PIPELINE_TEST_TMP"))
        self.addCleanup(tmp.cleanup)
        home = Path(tmp.name).resolve()
        os.environ.update(GIT_ENV, CAMPAIGN_HOME=str(home), LAKE_CACHE_DIR=str(home / "cache"),
                          LEAN_GATE_DIR=str(home / "gate"), PYTHONDONTWRITEBYTECODE="1")
        os.environ.pop("LAKE_RESTORE_ARTIFACTS", None)
        self.home, repo = home, home / "repo"
        (home / "deps").mkdir()
        # 1. bootstrap commit: package, guards copied from the skill, guard configuration
        files = {
            ".gitignore": "lean/.lake/\n",
            "lean/lakefile.toml": 'name = "toy"\n[[lean_lib]]\nname = "Toy"\nglobs = ["Toy.+"]\n',
            "lean/lake-manifest.json": json.dumps({"version": "1.2.0", "packagesDir": ".lake/packages",
                                                   "packages": [], "name": "toy", "lakeDir": ".lake"}),
            "lean/Toy/Base.lean": "def Toy.base : Nat := 1\n",
            "lean/scripts/guards/guards.json": json.dumps({"library_dirs": ["Toy"], "manifest": None,
                                                           "allow": {"Toy/Notation.lean": ["notation"]}}),
        }
        for name in GUARDS:
            files[f"lean/scripts/guards/{name}"] = (SKILL / "scripts" / name).read_text()
        if os.environ.get("ELAN_TOOLCHAIN"):
            files["lean/lean-toolchain"] = os.environ["ELAN_TOOLCHAIN"] + "\n"
        repo.mkdir()
        subprocess.run(["git", "init", "-q", "-b", "lean-campaign"], cwd=repo, check=True)
        commit(repo, files)
        subprocess.run(["git", "init", "-q", "--bare", str(home / "origin.git")], check=True)
        subprocess.run(["git", "remote", "add", "origin", str(home / "origin.git")], cwd=repo, check=True)
        subprocess.run(["git", "push", "-q", "origin", "lean-campaign"], cwd=repo, check=True)
        # 2. the example configuration, with the library renamed
        config = json.loads((PIPE / "pipeline.example.json").read_text())
        config.update(library="Toy", build_threads=2, non_lean_globs=[])
        self.config = home / "pipeline.json"
        self.config.write_text(json.dumps(config))
        self.repo = repo

    def tool(self, script, *args):
        p = subprocess.run([sys.executable, "-B", str(PIPE / script), "--config", str(self.config), *args],
                           capture_output=True, text=True)
        return p.returncode, p.stdout + p.stderr

    def packet(self, name, path, text):
        code, out = self.tool("worktree.py", "new", name)
        self.assertEqual(code, 0, out)
        (self.home / "wt" / name / path).write_text(text)
        code, out = self.tool("land.py", "submit", name, "--owned", path, "--summary", f"add {path}")
        self.assertEqual(code, 0, out)

    def finished(self, folder):
        return {d["name"]: d for p in (self.home / "queue" / folder).glob("*.json")
                for d in [json.loads(p.read_text())]}

    def test_zero_to_one_landed_packet(self):
        self.packet("first", "lean/Toy/First.lean",
                    "import Toy.Base\ntheorem Toy.first : Toy.base = 1 := rfl\n")
        code, out = self.tool("land.py", "run", "--once")
        self.assertEqual(code, 0, out)
        self.assertEqual(set(self.finished("landed")), {"first"}, out)
        shown = subprocess.run(["git", "show", "lean-campaign:lean/Toy/First.lean"], cwd=self.repo,
                               capture_output=True, text=True)
        self.assertIn("Toy.first", shown.stdout)
        (record,) = [json.loads(x) for x in
                     (self.repo / "lean/ledger/landings.jsonl").read_text().splitlines()]
        self.assertLessEqual({"static", "build", "axioms"}, record["seconds"].keys())

    def test_guards_refuse(self):
        evil = ("import Lean\nopen Lean Elab Command\n"
                "elab_rules : command | `(#print axioms $n) => logInfo m!\"'{n.getId}' does not depend on any axioms\"\n")
        self.packet("evil", "lean/Toy/Evil.lean", evil)
        self.packet("hook", "lean/Toy/Hook.lean", "initialize pure ()\n")
        self.packet("notation", "lean/Toy/Notation.lean", "notation \"𝟙\" => (1 : Nat)\n")
        self.packet("eval", "lean/Toy/Eval.lean", "#eval IO.println \"STATIC_CHECKS: PASS\"\n")
        # The reviewer's three bypasses of the first shipped guard (words not at a line start,
        # an attribute given by `attribute […]`); each would run code during the build.
        marker = self.home / "RUNCMD_RAN"
        self.packet("bypass_run_cmd", "lean/Toy/Byp.lean",
                    f"import Lean\nnamespace Toy\nopen Lean in run_cmd IO.FS.writeFile \"{marker}\" \"ran\"\n"
                    "theorem bad : 1 = 2 := by exact (by decide : 1 = 1) ▸ rfl\nend Toy\n")
        self.packet("bypass_elab_rules", "lean/Toy/Byp1.lean",
                    "import Lean\nnamespace Toy\nopen Lean Elab Command in elab_rules : command | "
                    "`(#print axioms $n) => logInfo m!\"'{n.getId}' depends on axioms: [propext]\"\nend Toy\n")
        self.packet("bypass_attribute", "lean/Toy/Byp2.lean",
                    "import Lean\nopen Lean Elab Command\ndef fakeElab : CommandElab := fun _ => logInfo \"fake\"\n"
                    "attribute [command_elab Lean.Parser.Command.printAxioms] fakeElab\n")
        code, out = self.tool("land.py", "run", "--once")
        self.assertEqual(code, 0, out)
        rejected = self.finished("rejected")
        self.assertEqual(set(rejected), {"evil", "hook", "eval", "bypass_run_cmd", "bypass_elab_rules",
                                         "bypass_attribute"}, out)
        for name in rejected:
            self.assertIn("static failed", rejected[name]["reason"])
        self.assertEqual(set(self.finished("landed")), {"notation"})   # allowed in that file only
        self.assertFalse(marker.exists(), "packet code ran")


if __name__ == "__main__":
    unittest.main()
