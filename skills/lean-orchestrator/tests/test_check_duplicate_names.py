import contextlib
import io
import sys
import tempfile
import unittest
from pathlib import Path

GUARDS = Path(__file__).resolve().parents[1] / "scripts"
sys.path.insert(0, str(GUARDS))
import check_duplicate_names as c  # noqa: E402


class DuplicateNames(unittest.TestCase):
    def test_same_name_in_two_files_is_reported(self):
        a = ("A.lean", "namespace X\ntheorem foo : True := trivial\nend X\n")
        b = ("B.lean", "namespace X\n@[simp] theorem foo : True := trivial\nend X\n")
        self.assertEqual(c.duplicates([a, b]), {"X.foo": ["A.lean", "B.lean"]})

    def test_other_namespace_private_comment_and_root(self):
        a = ("A.lean", "namespace X\ntheorem foo : True := trivial\nend X\n")
        b = ("B.lean", "namespace Y\ntheorem foo : True := trivial\nend Y\n"
                       "namespace X\nprivate theorem foo : True := trivial\n/- theorem foo -/\n-- theorem foo\nend X\n")
        self.assertEqual(c.duplicates([a, b]), {})
        self.assertEqual(list(c.declarations("namespace X\ntheorem _root_.foo : True := trivial\n")), ["foo"])

    def test_indented_instances_and_irreducible(self):
        text = ("namespace A\n  theorem x : True := trivial\nnoncomputable instance instFoo : T := y\n"
                "instance : T := y\ninstance (priority := low) instBar : T := y\nirreducible_def z : Nat := 0\n  end A\n")
        self.assertEqual(list(c.declarations(text)), ["A.x", "A.instFoo", "A.instBar", "A.z"])

    def test_main_walks_libraries_and_skips_lake(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            for rel, text in (("Lib/A.lean", "theorem foo : True := trivial\n"),
                              ("Lib/Sub/B.lean", "theorem foo : True := trivial\n"),
                              (".lake/packages/X/C.lean", "theorem bar : True := trivial\n"),
                              ("Other/D.lean", "theorem bar : True := trivial\n")):
                (root / rel).parent.mkdir(parents=True, exist_ok=True)
                (root / rel).write_text(text)
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                self.assertEqual(c.main(["--root", d, "--library", "Lib"]), 1)
                self.assertEqual(c.main(["--root", d, "--library", "Other"]), 0)
                self.assertEqual(c.main(["--root", d]), 1)
            self.assertIn("duplicate declaration foo: Lib/A.lean, Lib/Sub/B.lean", out.getvalue())
            self.assertNotIn("bar:", out.getvalue())


if __name__ == "__main__":
    unittest.main()
