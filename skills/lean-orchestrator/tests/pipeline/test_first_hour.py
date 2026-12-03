"""The first hour, end to end on a toy package (core Lean only; skipped without `lake`):
bootstrap commit with the guard configuration (the checkers installed apart), the shared prover tree, one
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
        # 1. bootstrap commit: package and guard configuration; the checkers are installed apart
        files = {
            ".gitignore": "lean/.lake/\n",
            "lean/lakefile.toml": 'name = "toy"\n[[lean_lib]]\nname = "Toy"\nglobs = ["Toy.+"]\n',
            "lean/lake-manifest.json": json.dumps({"version": "1.2.0", "packagesDir": ".lake/packages",
                                                   "packages": [], "name": "toy", "lakeDir": ".lake"}),
            "lean/Toy/Base.lean": "def Toy.base : Nat := 1\n",
            "lean/scripts/guards/guards.json": json.dumps({"library_dirs": ["Toy"], "manifest": None,
                                                           "allow": {"Toy/Notation.lean": ["notation"]}}),
        }
        prefix = subprocess.run(["lean", "--print-prefix"], capture_output=True, text=True, check=True)
        (home / "toolchain").symlink_to(prefix.stdout.strip(), target_is_directory=True)  # axiom_cmd's --toolchain
        (home / "checkers").mkdir()                     # the checkers, outside every worktree
        for name in GUARDS:
            shutil.copy(SKILL / "scripts" / name, home / "checkers" / name)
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
        """A prover writes its owned file in the shared prover tree; the packet is extracted and submitted."""
        if not (self.home / "wt" / "pool").exists():
            code, out = self.tool("pool.py", "new")
            self.assertEqual(code, 0, out)
        (self.home / "wt" / "pool" / path).write_text(text)
        code, out = self.tool("pool.py", "extract", name, "--owned", path)
        self.assertEqual(code, 0, out)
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
        code, out = self.tool("pool.py", "sync")                 # the shared tree takes the landing
        self.assertEqual(code, 0, out)
        self.assertNotIn("lean/Toy/First.lean", subprocess.run(
            ["git", "status", "--porcelain"], cwd=self.home / "wt" / "pool", capture_output=True, text=True).stdout)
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
        # The third review's bypasses: an escaped name that opens a string or a comment for a
        # naive scanner, an escaped attribute name, a string interpolated by `throwError`, an
        # escaped option name.
        marks = {k: self.home / f"MARK_{k}" for k in "ABH"}
        self.packet("r3_a", "lean/Toy/R3A.lean", f"import Lean\ndef «a\"» : Nat := 0\n"
                    f"open Lean in run_cmd IO.FS.writeFile \"{marks['A']}\" \"ran\"\n")
        self.packet("r3_b", "lean/Toy/R3B.lean", f"import Lean\ndef «/-» : Nat := 0\n"
                    f"open Lean in run_cmd IO.FS.writeFile \"{marks['B']}\" \"ran\"\n")
        self.packet("r3_c", "lean/Toy/R3C.lean",
                    "import Lean\nopen Lean Elab Command\n@[«command_elab» Lean.Parser.Command.printAxioms] "
                    "def fakeElab : CommandElab := fun _ => logInfo \"'Toy.bad' depends on axioms: [propext]\"\n")
        self.packet("r3_h", "lean/Toy/R3H.lean",
                    "import Lean\nopen Lean Meta Elab Tactic\ndef Toy.h : MetaM Nat := throwError "
                    f"\"x {{(by (run_tac (IO.FS.writeFile \\\"{marks['H']}\\\" \\\"ran\\\")); exact 0 : Nat)}}\"\n")
        self.packet("r3_f", "lean/Toy/R3F.lean",
                    "set_option «debug».skipKernelTC true in\ntheorem Toy.f : True := trivial\n")
        # The fourth review's formatter: a safe `def` that runs at build time through `#check`.
        marks["F"] = self.home / "MARK_F"
        self.packet("r4_fmt", "lean/Toy/R4F.lean",
                    "import Lean\nopen Lean PrettyPrinter Formatter\n@[formatter Lean.Parser.Term.app] "
                    "def fmtApp : Formatter := do\n"
                    f"  IO.FS.writeFile \"{marks['F']}\" \"ran\"\n  Lean.Parser.Term.app.formatter\n"
                    "#check fun (f : Nat → Nat) => f 1\n")
        code, out = self.tool("land.py", "run", "--once")
        self.assertEqual(code, 0, out)
        rejected = self.finished("rejected")
        self.assertEqual(set(rejected), {"evil", "hook", "eval", "bypass_run_cmd", "bypass_elab_rules",
                                         "bypass_attribute", "r3_a", "r3_b", "r3_c", "r3_h", "r3_f",
                                         "r4_fmt"}, out)
        for k, mark in marks.items():
            self.assertFalse(mark.exists(), f"packet code of r3_{k.lower()} ran")
        for name in rejected:
            self.assertIn("static failed", rejected[name]["reason"])
        self.assertEqual(set(self.finished("landed")), {"notation"})   # allowed in that file only
        self.assertFalse(marker.exists(), "packet code ran")


if __name__ == "__main__":
    unittest.main()
