"""Seal-body rule: the export, or the export applied to the explicit binders in order, nothing else."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import check_frozen_anchors as c

PREFIX = """module

/-- A docstring with (x : y) and theorem words. -/
theorem foo (d : ℕ) (hd : 3 ≤ d) {α : ℝ} (hα hβ : (1 : ℝ) < α) [inst : Fintype d]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    (∃ b : ℝ, 0 < b) ∧ ∀ c : ℝ, c = c :=
"""
EXPORT = "A.Provider.foo"
GOOD = "d hd hα hβ P"


def accepts(body: str) -> bool:
    return c.seal_body_ok(PREFIX, body, EXPORT)


class SealBody(unittest.TestCase):
    def yes(self, body): self.assertTrue(accepts(body), body)
    def no(self, body): self.assertFalse(accepts(body), body)

    def test_bare(self): self.yes("\n  by exact A.Provider.foo\n")
    def test_simpa_refused(self): self.no(" by simpa using A.Provider.foo")
    def test_applied(self): self.yes(f"\n  by exact A.Provider.foo {GOOD}\n")
    def test_newline_args_refused(self): self.no(" by exact A.Provider.foo d hd\n    hα hβ P")
    def test_tactic_name_binder_on_new_line(self):
        pre = "theorem bar (skip : T) : skip = skip :=\n"
        self.assertFalse(c.seal_body_ok(pre, " by exact A.Provider.bar\n  skip", "A.Provider.bar"))
    def test_shadowed_binders(self):
        pre = "theorem bar (a : T) (a : S) : True :=\n"
        self.assertFalse(c.seal_body_ok(pre, " by exact A.Provider.bar a a", "A.Provider.bar"))
    def test_implicit_not_passed(self): self.no(" by exact A.Provider.foo d hd α hα hβ P")
    def test_conclusion_binder(self): self.no(" by exact A.Provider.foo d hd hα hβ b")
    def test_conclusion_binder_alone(self): self.no(" by exact A.Provider.foo b")
    def test_docstring_name(self): self.no(" by exact A.Provider.foo x")
    def test_missing(self): self.no(" by exact A.Provider.foo d hd hα hβ")
    def test_extra(self): self.no(f" by exact A.Provider.foo {GOOD} hidden")
    def test_repeat(self): self.no(" by exact A.Provider.foo d d hd hα hβ P")
    def test_reordered(self): self.no(" by exact A.Provider.foo hd d hα hβ P")
    def test_nbsp(self): self.no(" by exact A.Provider.foo d hd hα hβ P")
    def test_sorry_arg(self): self.no(" by exact A.Provider.foo sorry")
    def test_term(self): self.no(" by exact A.Provider.foo (d + 1) hd hα hβ P")
    def test_dotted(self): self.no(" by exact A.Provider.foo d hd.le hα hβ P")
    def test_other_export(self): self.no(f" by exact A.Provider.bar {GOOD}")
    def test_longer_export(self): self.no(f" by exact A.Provider.foo2 {GOOD}")
    def test_tactic_block(self): self.no(" by\n  intro x\n  exact A.Provider.foo")
    def test_at_syntax(self): self.no(f" by exact @A.Provider.foo {GOOD}")
    def test_by_arg(self): self.no(" by exact A.Provider.foo by simp")
    def test_modifiers_on_header_line(self):
        for head in ("@[simp] theorem foo", "protected theorem foo", "@[simp] protected theorem foo"):
            prefix = PREFIX.replace("theorem foo", head)
            self.assertTrue(c.seal_body_ok(prefix, f" by exact A.Provider.foo {GOOD}", EXPORT), head)

    def test_comment(self): self.no(f" by exact A.Provider.foo {GOOD} -- note")


if __name__ == "__main__":
    unittest.main()
