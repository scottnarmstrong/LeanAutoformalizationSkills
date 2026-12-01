"""Tests of stmt_check.py: unit tests of the parsers, and negative tests on a toy Lake package
(core Lean only, no Mathlib; skipped when `lake` is not on PATH). Each pair that differs must be
reported as DIFFERENT or as an error, never as MATCH.

Set STMT_CHECK_TEST_TOOLCHAIN (e.g. leanprover/lean4:v4.35.0) to pin the toy's toolchain;
otherwise the elan default is used."""
import importlib.util
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "scripts" / "stmt_check.py"
spec = importlib.util.spec_from_file_location("stmt_check", SCRIPT)
sc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sc)


class Parsing(unittest.TestCase):
    def test_names_namespaces_sections_comments_root(self):
        text = ("namespace A\n/-- theorem fake -/\ntheorem x : True := by sorry\nsection S\n"
                "-- theorem commented\n@[simp] protected theorem y : True := by sorry\nend S\n"
                "namespace B.C\nlemma z : True := by sorry\nend B.C\n"
                "theorem _root_.w : True := by sorry\nend A\ntheorem top : True := by sorry\n"
                "/- theorem hidden\n /- nested -/ theorem hidden2 -/\n")
        self.assertEqual(sc.theorem_names(text), ["A.x", "A.y", "A.B.C.z", "w", "top"])

    def test_select(self):
        names = ["A.x", "A.y", "B.x"]
        self.assertEqual(sc.select(names, {"x"}, set()), ["A.x", "B.x"])
        self.assertEqual(sc.select(names, set(), {"A.x", "y"}), ["B.x"])

    def test_lean_import_inserted_before_first_import(self):
        self.assertEqual(sc.add_lean_import("/-! doc -/\nimport A\nimport B\n"),
                         "/-! doc -/\nimport Lean\nimport A\nimport B\n")
        self.assertEqual(sc.add_lean_import("theorem t : True := trivial\n"),
                         "import Lean\ntheorem t : True := trivial\n")

    def fake(self, draft_out, prod_out, names=("A.t",), allowed=sc.DEFAULT_AXIOMS):
        outputs = iter([draft_out, prod_out])
        return sc.check("theorem t : True := by sorry\n", ["M"], list(names), lambda src: next(outputs), allowed)

    def test_module_draft_refused(self):
        lines, bad = sc.check("/- c -/\nmodule\nimport M\n", ["M"], ["t"], None, sc.DEFAULT_AXIOMS)
        self.assertEqual(bad, 1)
        self.assertTrue(lines[0].startswith("DRAFT_ERRORS"))

    def test_match_flags_axioms(self):
        ok = "@@STMT A.t\ntheorem [] X\n@@END\n"
        ax = "'A.t' depends on axioms: [propext]\n"
        self.assertEqual(self.fake(ok, ok + ax), (["MATCH A.t"], 0))
        lines, bad = self.fake("@@STMT A.t\ntheorem [] X LOCALCONST A.d\n@@END\n", ok + ax)
        self.assertEqual(bad, 1)
        self.assertIn("LOCALCONST", lines[0])
        self.assertEqual(self.fake(ok, ok)[0], ["MATCH A.t", "AXIOMS_UNPARSED A.t"])
        lines, bad = self.fake(ok, ok + "'A.t' depends on axioms: [propext, sorryAx]\n")
        self.assertEqual(lines[-1], "AXIOMS A.t ['sorryAx']")
        self.assertEqual(self.fake(ok, "@@STMT A.t\nMISSING\n@@END\n")[0], ["NOT_PROVED A.t"])
        lines, _ = self.fake("x.lean:1:0: error: unknown identifier\n" + ok, ok + ax)
        self.assertTrue(lines[0].startswith("DRAFT_ERRORS"))


PROD = """module
public import Lean
public section
namespace Toy
universe u
theorem same (a b : Nat) (h : a ≤ b) : a ≤ b + 1 := Nat.le_succ_of_le h
theorem rel (a b : Nat) (h : a ≤ b) : a ≤ b + 1 := Nat.le_succ_of_le h
theorem num (a : Nat) : a < a + 1 := Nat.lt_succ_self a
theorem implicit {a : Nat} : a ≤ a := Nat.le_refl a
theorem order (a : Nat) (b : Int) : (a : Int) + b = b + a := Int.add_comm _ _
theorem univ (α : Type u) (x : α) : x = x := rfl
theorem inst (α : Type) [Inhabited α] : (default : α) = default := rfl
theorem matcher (n : Nat) : (match n with | 0 => 0 | _ + 1 => n) = n := by cases n <;> rfl
theorem autoproof : (⟨0, by decide⟩ : Fin 2).val = 0 := rfl
theorem withSorry (a : Nat) : a = a := sorry
end Toy
"""

DRAFT = """namespace Toy
universe u
theorem same (a b : Nat) (h : a ≤ b) : a ≤ b + 1 := by sorry
theorem rel (a b : Nat) (h : a ≤ b) : a < b + 1 := by sorry
theorem num (a : Nat) : a < a + 2 := by sorry
theorem implicit (a : Nat) : a ≤ a := by sorry
theorem order (b : Int) (a : Nat) : (a : Int) + b = b + a := by sorry
theorem univ (α : Type) (x : α) : x = x := by sorry
theorem inst (α : Type) (_ : Inhabited α) : (@default α ‹_›) = default := by sorry
theorem matcher (n : Nat) : (match n with | 0 => 0 | _ + 1 => n) = n := by sorry
theorem autoproof : (⟨0, by decide⟩ : Fin 2).val = 0 := by sorry
theorem withSorry (a : Nat) : a = a := by sorry
theorem notThere : True := by sorry
end Toy
"""


@unittest.skipUnless(shutil.which("lake"), "lake not on PATH")
class ToyPackage(unittest.TestCase):
    """The production module lives in a toy package; drafts are files outside it."""

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory(prefix="stmt-check-")
        cls.root = Path(cls.tmp.name) / "toy"
        (cls.root / "Toy").mkdir(parents=True)
        (cls.root / "lakefile.toml").write_text('name = "toy"\n[[lean_lib]]\nname = "Toy"\n')
        if os.environ.get("STMT_CHECK_TEST_TOOLCHAIN"):
            (cls.root / "lean-toolchain").write_text(os.environ["STMT_CHECK_TEST_TOOLCHAIN"] + "\n")
        (cls.root / "Toy" / "Prod.lean").write_text(PROD)
        p = subprocess.run(["lake", "build", "Toy.Prod"], cwd=cls.root, capture_output=True, text=True)
        if p.returncode:
            raise RuntimeError("toy build failed:\n" + p.stdout + p.stderr)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def run_check(self, draft, *extra):
        path = Path(self.tmp.name) / "draft.lean"
        path.write_text(draft)
        p = subprocess.run([sys.executable, "-B", str(SCRIPT), "--root", str(self.root),
                            "--tmp-dir", self.tmp.name, *extra, str(path), "Toy.Prod"],
                           capture_output=True, text=True)
        return p.returncode, p.stdout + p.stderr

    def verdicts(self, out):
        return {line.split()[1]: line.split()[0] for line in out.splitlines()
                if line and not line.startswith("STMT_CHECK") and len(line.split()) > 1}

    def test_pairs(self):
        code, out = self.run_check(DRAFT)
        self.assertEqual(code, 1, out)
        v = self.verdicts(out)
        self.assertEqual(v.pop("Toy.same"), "MATCH", out)
        # A proof inside the statement may be abstracted in the module and not in the draft:
        # fail closed (DIFFERENT) or MATCH, never an error or a crash.
        self.assertIn(v.pop("Toy.autoproof"), {"MATCH", "DIFFERENT"}, out)
        self.assertEqual(v.pop("Toy.withSorry"), "AXIOMS", out)       # statement matches, proof uses sorry
        self.assertEqual(v.pop("Toy.notThere"), "NOT_PROVED", out)
        for name, verdict in v.items():                               # every changed pair
            self.assertEqual(verdict, "DIFFERENT", f"{name}\n{out}")
        self.assertEqual(set(v), {"Toy.rel", "Toy.num", "Toy.implicit", "Toy.order", "Toy.univ",
                                  "Toy.inst", "Toy.matcher"})

    def test_only_and_pass(self):
        code, out = self.run_check(DRAFT, "--only", "same,Toy.num", "--skip", "num")
        self.assertEqual(code, 0, out)
        self.assertTrue(out.strip().endswith("STMT_CHECK: PASS (1)"), out)

    def test_draft_with_own_definition(self):
        draft = DRAFT.replace("namespace Toy\n", "namespace Toy\ndef localTrue : Prop := True\n", 1)
        draft = draft.replace("theorem same (a b : Nat)", "theorem same (_ : localTrue) (a b : Nat)")
        code, out = self.run_check(draft, "--only", "same")
        self.assertEqual(code, 1, out)
        self.assertIn("LOCALCONST Toy.localTrue", out)

    def test_draft_redeclaring_a_name_fails(self):
        # The draft imports the production module, so its own `same` cannot be declared.
        code, out = self.run_check("import Toy.Prod\n" + DRAFT, "--only", "same")
        self.assertIn("DRAFT_ERRORS", out)
        self.assertEqual(code, 1)

    def test_draft_that_does_not_elaborate(self):
        draft = "namespace Toy\ntheorem same (a b : Nat) (h : a ≤ b) : a ≤ b + \"x\" := by sorry\nend Toy\n"
        code, out = self.run_check(draft)
        self.assertEqual(code, 1, out)
        self.assertIn("DRAFT_ERRORS", out)

    def test_clean_draft_matches(self):
        draft = "namespace Toy\ntheorem same (a b : Nat) (h : a ≤ b) : a ≤ b + 1 := by sorry\nend Toy\n"
        code, out = self.run_check(draft)
        self.assertEqual(code, 0, out)
        self.assertIn("MATCH Toy.same", out)


if __name__ == "__main__":
    unittest.main()
