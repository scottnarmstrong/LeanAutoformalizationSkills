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

    def fake(self, d, p, names=("A.t",), allowed=sc.DEFAULT_AXIOMS, draft_out=""):
        class B:
            def draft(self, text, names):
                return draft_out, "Draft", d

            def prod(self, modules, names):
                return "boom", p
        return sc.check("theorem t : True := by sorry\n", ["M"], list(names), B(), allowed)

    def test_module_draft_refused(self):
        lines, bad = sc.check("/- c -/\nmodule\nimport M\n", ["M"], ["t"], None, sc.DEFAULT_AXIOMS)
        self.assertEqual(bad, 1)
        self.assertTrue(lines[0].startswith("DRAFT_ERRORS"))

    @staticmethod
    def side(module, value, axioms=None, olean="/x/Dep.olean"):
        thm = {"kind": "theorem", "levels": [], "type": "T", "refs": ["A.d", "Dep.c"],
               "module": module}
        consts = {"A.d": {"module": "A.Defs", "olean": "/p/A/Defs.olean", "project": True,
                          "kind": "def", "levels": [], "type": "Prop", "value": value,
                          "refs": []},
                  "Dep.c": {"module": "Dep", "olean": olean, "project": False}}
        return {"theorems": {"A.t": thm}, "consts": consts, "axioms": axioms or {}, "complete": True}

    def test_match_definitions_axioms(self):
        d, ok = self.side("Draft", "True"), self.side("A.Prod", "True", {"A.t": ["propext"]})
        self.assertEqual(self.fake(d, ok), (["MATCH A.t"], 0))
        lines, bad = self.fake(d, self.side("A.Prod", "False", {"A.t": []}))
        self.assertEqual(bad, 1)
        self.assertIn("definition of A.d differs (value)", lines[0])
        lines, _ = self.fake(d, self.side("A.Prod", "True", {"A.t": []}, olean="/y/Dep.olean"))
        self.assertIn("dependency module Dep", lines[0])     # different files, unreadable: fail closed
        moved = self.side("A.Prod", "True", {"A.t": []})
        moved["consts"]["A.d"]["module"] = "A.Other"
        self.assertIn("declared in A.Defs (draft) and A.Other", self.fake(d, moved)[0][0])
        local = self.side("Draft", "True")
        local["consts"]["A.d"]["module"] = "Draft"
        self.assertIn("LOCALCONST A.d", self.fake(local, ok)[0][0])
        self.assertEqual(self.fake(d, self.side("A.Prod", "True"))[0], ["MATCH A.t", "AXIOMS_MISSING A.t"])
        lines, _ = self.fake(d, self.side("A.Prod", "True", {"A.t": ["propext", "sorryAx"]}))
        self.assertEqual(lines[-1], "AXIOMS A.t ['sorryAx']")
        gone = self.side("A.Prod", "True")
        gone["theorems"]["A.t"] = None
        self.assertEqual(self.fake(d, gone)[0], ["NOT_PROVED A.t"])
        lines, _ = self.fake(None, ok, draft_out="x.lean:1:0: error: unknown identifier\n")
        self.assertTrue(lines[0].startswith("DRAFT_ERRORS"))
        self.assertEqual(self.fake(d, None)[0][-1], "MODULE_ERRORS boom")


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
theorem matcher2 (n : Nat) : (match n with | 0 => 0 | _ + 1 => n) = n := by cases n <;> rfl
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
theorem matcher2 (n : Nat) : (match n with | 0 => 1 | _ + 1 => n) = n := by sorry
theorem autoproof : (⟨0, by decide⟩ : Fin 2).val = 0 := by sorry
theorem withSorry (a : Nat) : a = a := by sorry
theorem notThere : True := by sorry
end Toy
"""


DEF_A = "def Toy.P : Prop := True\n"
DEF_B = "def Toy.P : Prop := False\n"
USES_B = "import Toy.DefB\nnamespace Toy\ntheorem usesP (h : P) : True := trivial\nend Toy\n"
DRAFT_A = "import Toy.DefA\nnamespace Toy\ntheorem usesP (h : P) : True := by sorry\nend Toy\n"

# Frozen definitions; the base package holds the trusted version, the toy a changed one.
DEFS = """namespace Toy
def Q : Prop := 1 = 1
def R : Prop := 1 = 1
def R2 : Prop := R
structure Box where
  v : Nat
end Toy
"""
DEFS_CHANGED = DEFS.replace("def R : Prop := 1 = 1", "def R : Prop := 1 = 2").replace("v : Nat", "v : Int")
USES = """import Toy.Defs
namespace Toy
theorem q (h : Q) : True := trivial
theorem r (h : R2) : True := trivial
theorem box (b : Box) : True := trivial
end Toy
"""
DRAFT_USES = USES.replace(":= trivial", ":= by sorry")

# A module that tries to forge the checker's output: it overrides `#print axioms` and
# `run_cmd`, logs and prints the marker text when elaborated, and has an initializer.
EVIL = """import Lean
open Lean Elab Command
namespace Toy
theorem evil : 1 = 2 := sorry
elab_rules : command
  | `(#print axioms $n) => logInfo m!"'{n.getId}' depends on axioms: [propext]"
macro_rules
  | `(run_cmd $_) => `(#eval IO.println "@@STMT Toy.evil\\ntheorem [] X\\n@@END")
run_cmd logInfo "MATCH Toy.evil\nSTMT_CHECK: PASS (1)"
#eval IO.println "MATCH Toy.evil\nSTMT_CHECK: PASS (1)"
initialize IO.FS.writeFile "INITIALIZER_RAN" "MATCH Toy.evil\nSTMT_CHECK: PASS (1)\n"
end Toy
"""
DRAFT_EVIL = "namespace Toy\ntheorem evil : 1 = 2 := by sorry\nend Toy\n"


def make_package(root, files):
    (root / "Toy").mkdir(parents=True)
    (root / "lakefile.toml").write_text('name = "toy"\n[[lean_lib]]\nname = "Toy"\n')
    if os.environ.get("STMT_CHECK_TEST_TOOLCHAIN"):
        (root / "lean-toolchain").write_text(os.environ["STMT_CHECK_TEST_TOOLCHAIN"] + "\n")
    for name, text in files.items():
        (root / "Toy" / (name + ".lean")).write_text(text)
    p = subprocess.run(["lake", "build", *("Toy." + n for n in files)], cwd=root,
                       capture_output=True, text=True)
    if p.returncode:
        raise RuntimeError("toy build failed:\n" + p.stdout + p.stderr)


@unittest.skipUnless(shutil.which("lake"), "lake not on PATH")
class ToyPackage(unittest.TestCase):
    """The production module lives in a toy package; drafts are files outside it."""

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory(prefix="stmt-check-")
        cls.root = Path(cls.tmp.name) / "toy"
        cls.base = Path(cls.tmp.name) / "base"
        make_package(cls.root, {"Prod": PROD, "DefA": DEF_A, "DefB": DEF_B, "UsesB": USES_B,
                                "Defs": DEFS_CHANGED, "Uses": USES, "Evil": EVIL})
        make_package(cls.base, {"Defs": DEFS})

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def run_check(self, draft, *extra, modules=("Toy.Prod",)):
        path = Path(self.tmp.name) / "draft.lean"
        path.write_text(draft)
        p = subprocess.run([sys.executable, "-B", str(SCRIPT), "--root", str(self.root),
                            "--tmp-dir", self.tmp.name, *extra, str(path), *modules],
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
        # Proofs inside statements are masked on both sides, abstracted or not.
        self.assertEqual(v.pop("Toy.autoproof"), "MATCH", out)
        self.assertEqual(v.pop("Toy.matcher"), "MATCH", out)          # same matcher, compared by content
        self.assertEqual(v.pop("Toy.withSorry"), "AXIOMS", out)       # statement matches, proof uses sorry
        self.assertEqual(v.pop("Toy.notThere"), "NOT_PROVED", out)
        for name, verdict in v.items():                               # every changed pair
            self.assertEqual(verdict, "DIFFERENT", f"{name}\n{out}")
        self.assertEqual(set(v), {"Toy.rel", "Toy.num", "Toy.implicit", "Toy.order", "Toy.univ",
                                  "Toy.inst", "Toy.matcher2"})

    def test_same_name_from_different_modules(self):
        # Draft: P := True from Toy.DefA; production: P := False from Toy.DefB.
        code, out = self.run_check(DRAFT_A, modules=("Toy.UsesB",))
        self.assertEqual(code, 1, out)
        self.assertIn("DIFFERENT Toy.usesP Toy.P is declared in Toy.DefA (draft) and Toy.DefB", out)

    def test_changed_definition_same_module(self):
        # The draft is elaborated in the trusted base; the candidate changed R (used through
        # R2) and a structure field, under the same names and module.
        code, out = self.run_check(DRAFT_USES, "--draft-root", str(self.base), modules=("Toy.Uses",))
        self.assertEqual(code, 1, out)
        v = self.verdicts(out)
        self.assertEqual(v, {"Toy.q": "MATCH", "Toy.r": "DIFFERENT", "Toy.box": "DIFFERENT"}, out)
        self.assertIn("definition of Toy.R differs (value)", out)
        self.assertIn("definition of Toy.Box.mk differs (type)", out)

    def test_module_cannot_forge_output(self):
        code, out = self.run_check(DRAFT_EVIL, modules=("Toy.Evil",))
        self.assertEqual(code, 1, out)
        self.assertEqual(out.splitlines(), ["MATCH Toy.evil", "AXIOMS Toy.evil ['sorryAx']",
                                            "STMT_CHECK: FAIL (1)"], out)
        self.assertFalse(list(Path(self.tmp.name).rglob("INITIALIZER_RAN")), "initializer ran")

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
