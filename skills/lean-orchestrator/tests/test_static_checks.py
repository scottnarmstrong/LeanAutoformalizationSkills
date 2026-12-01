"""Tests of static_checks.py: the token scan (words anywhere in code, comments and literal text
blanked, attributes in `@[…]` and `attribute […]`) and the refusal of symbolic links, on a
throwaway git repository. No Lean needed."""
import contextlib
import importlib.util
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "scripts" / "static_checks.py"
spec = importlib.util.spec_from_file_location("static_checks", SCRIPT)
S = importlib.util.module_from_spec(spec)
spec.loader.exec_module(S)

GIT_ENV = {"GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@example.invalid",
           "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@example.invalid",
           "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}

# The third review's bypasses (all reported [] then; A, B and H ran code during the build, C
# forged `#print axioms`, F turned the kernel check off).
REVIEW3 = {
    "A «a\"» opens a string": ("import Lean\ndef «a\"» : Nat := 0\n"
                               "open Lean in run_cmd IO.FS.writeFile \"m\" \"ran\"\n", "escaped_name"),
    "B «/-» opens a comment": ("import Lean\ndef «/-» : Nat := 0\n"
                               "open Lean in run_cmd IO.FS.writeFile \"m\" \"ran\"\n", "escaped_name"),
    "C «command_elab»": ("import Lean\nopen Lean Elab Command\n@[«command_elab» Lean.Parser.Command.printAxioms] "
                         "def fakeElab : CommandElab := fun _ => logInfo \"'G.bad' depends on axioms: [propext]\"\n",
                         "attribute"),
    "H throwError interpolates": ("import Lean\nopen Lean Meta Elab Tactic\ndef G.h : MetaM Nat := throwError "
                                  "\"x {(by (run_tac (IO.FS.writeFile \\\"m\\\" \\\"ran\\\")); exact 0 : Nat)}\"\n",
                                  "string_brace"),
    "F «debug» option": ("set_option «debug».skipKernelTC true in\ntheorem G.f : True := trivial\n", "debug_option"),
}
# The reviewer's bypasses of the first shipped guard (all reported [] then).
BYPASS = {
    "run_cmd after open … in": "import Lean\nnamespace Toy\nopen Lean in run_cmd IO.FS.writeFile \"x\" \"ran\"\nend Toy\n",
    "elab_rules after open … in": "import Lean\nopen Lean Elab Command in elab_rules : command | "
                                  "`(#print axioms $n) => logInfo m!\"'{n.getId}' depends on axioms: [propext]\"\n",
    "attribute [command_elab]": "import Lean\nopen Lean Elab Command\ndef fakeElab : CommandElab := fun _ => "
                                "logInfo \"fake\"\nattribute [command_elab Lean.Parser.Command.printAxioms] fakeElab\n",
}


def names(text, cfg=None):
    cfg = cfg or {}
    return {line.split("`")[1] for line in S.scan("F.lean", text, S.tokens_of(cfg), cfg, set())}


class Tokens(unittest.TestCase):
    def test_bypasses_refused(self):
        for label, text in BYPASS.items():
            self.assertTrue(names(text), label)
        self.assertIn("run_cmd", names(BYPASS["run_cmd after open … in"]))
        self.assertIn("syntax", names(BYPASS["elab_rules after open … in"]))
        self.assertIn("attribute", names(BYPASS["attribute [command_elab]"]))

    def test_words_anywhere(self):
        cases = {
            "scoped[Foo] notation \"x\" => 1\n": "notation",
            "set_option pp.all true in initialize pure ()\n": "initialize",
            "builtin_initialize pure ()\n": "initialize",
            "def f : Nat := by run_tac pure ()\n": "run_cmd",
            "def f : Nat := by_elab pure (Lean.mkNatLit 1)\n": "run_cmd",
            "def m := s!\"a{by_elab pure (Lean.mkNatLit 1)}b\"\n": "string_brace",  # code inside {…}
            "example : True := by decide +native\n": "native_decide",
            "@[command_parser] def p : Lean.Parser.Parser := Lean.Parser.skip\n": "attribute",
            "@[app_delab Nat.succ] def d : Lean.PrettyPrinter.Delaborator.Delab := failure\n": "attribute",
            "local macro \"x\" : term => `(1)\n": "syntax",
            "simproc foo (Nat.succ _) := fun _ => pure .continue\n": "syntax",
            "register_simp_attr foo\n": "syntax",
            "@[simp, init foo] def f := 1\n": "attribute",
            "@[aesop (rule_sets := [A]) safe, builtin_term_elab foo] def f := 1\n": "attribute",
            "attribute [local delab app.f] g\n": "attribute",
            "@[extern \"c_f\"] opaque f : Nat\n": "extern",
            "theorem t : 1 = 1 := by native_decide\n": "native_decide",
            "#eval! IO.println 1\n": "#eval",
        }
        for text, token in cases.items():
            self.assertIn(token, names(text), text)

    def test_comments_and_literals_are_not_code(self):
        clean = ("-- run_cmd in a comment\n/- macro /- nested elab -/ initialize -/\n"
                 "/-- docstring: notation, syntax, sorry -/\ndef s := \"run_cmd \\\" syntax sorry\"\n"
                 "def c := '\"'\ndef q := '\\''\ndef r := r#\"initialize \"quoted\" \"#\n"
                 "def m := s!\"elab macro\"\ndef x' := 1\ndef prefixLen := 2\n"
                 "theorem List.foo : True := trivial\n@[simp] theorem z : 1 = 1 := rfl\n")
        self.assertEqual(names(clean), set(), S.code_only(clean))
        self.assertEqual(len(S.code_only(clean)), len(clean))
        self.assertIn("run_cmd", names("def c := '\\''\nrun_cmd pure ()\n"))   # after a char literal

    def test_review3_bypasses_refused(self):
        for label, (text, token) in REVIEW3.items():
            self.assertIn(token, names(text), label)
        self.assertIn("run_cmd", names(REVIEW3["A «a\"» opens a string"][0]))   # the code is seen again
        self.assertIn("run_cmd", names(REVIEW3["B «/-» opens a comment"][0]))

    def test_strings_with_braces_refused_whatever_the_prefix(self):
        for prefix in ("s!", "m!", "f!", "throwError ", "trace[Meta.debug] ", "dbg_trace ", "foo!", "x", ""):
            self.assertIn("string_brace", names(f'def a := {prefix}"v {{1}}"\n'), prefix)
        self.assertNotIn("string_brace", names('def a := "v \\{1}"\ndef b := r"{x}"\n'))

    def test_docstring_braces(self):
        text = "/-- The set {x | x = 1}. -/\ndef a := 1\n/-! Module {doc}. -/\n"
        self.assertEqual(names(text), {"docstring_brace"})
        self.assertEqual(names("/- plain {comment} -/\ndef a := 1\n"), set())
        self.assertEqual(names(text, {"allow": {"*": ["docstring_brace"]}}), set())
        self.assertIn("debug_option", names("set_option doc.verso true\n"))

    def test_lexer(self):
        cases = {   # text: refusals expected (token names); the code after each literal is scanned
            "def a := '\"'\ndef b := '\\''\ndef c := '\\x41'\ndef d := '\\u0041'\nrun_cmd pure ()\n": {"run_cmd"},
            "def r := r#\"run_cmd \"quoted\" {x}\"#\ndef q := r\"a{b\"\ninitialize pure ()\n": {"initialize"},
            "/- a /- b -/ run_cmd -/\ninitialize pure ()\n": {"initialize"},
            "def «foo» := 1\ndef Foo.«bar'» := `«baz»\n": set(),
            "example : f '' s = t := rfl\nexample : f ⁻¹' s = t := rfl\n": set(),
            "def x := 1 <-- run_cmd\n": {"glued_comment"},
            "def x := 1 +'1''\"' run_cmd \"\n": {"char_literal"},
            "def c := 'ab'\n": {"char_literal"},
            "def s := \"abc\n": {"unterminated"},
            "/- open\n": {"unterminated"},
            "def «a\n": {"unterminated"},
            "def r := r#\"x\"\n": {"unterminated"},
            "def «x y» := 1\n": {"escaped_name"},
        }
        for text, expected in cases.items():
            self.assertEqual(names(text), expected, text)
        for text in cases:
            self.assertEqual(len(S.code_only(text)), len(text))
        # an unallowable refusal stays even when the config names it
        self.assertEqual(names('def a := s!"{1}"\n', {"allow": {"*": ["string_brace"]}}), {"string_brace"})

    def test_no_abbreviated_flags(self):
        with self.assertRaises(SystemExit), contextlib.redirect_stderr(io.StringIO()):
            S.main(["--conf", "g.json", "--base", "HEAD"])

    def test_allow_and_extra(self):
        cfg = {"allow": {"F.lean": ["notation", "attribute"]}, "extra_tokens": {"mine": r"\bfoo_elab\b"}}
        self.assertEqual(names("notation \"x\" => 1\n@[delab app.f] def g := 1\n", cfg), set())
        self.assertEqual(names("def a := foo_elab\n", cfg), {"mine"})


class Repository(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.environ.get("PIPELINE_TEST_TMP"))
        self.addCleanup(tmp.cleanup)
        self.repo = Path(tmp.name) / "repo"
        self.outside = Path(tmp.name) / "outside.lean"
        self.outside.write_text("theorem t : 1 = 2 := sorry\n")
        self.repo.mkdir()
        files = {"guards.json": json.dumps({"library_dirs": ["Toy"], "manifest": None}),
                 "Toy/A.lean": "def a := 1\n", "Toy/B.lean": "def b := 1\n"}
        for k, v in files.items():
            (self.repo / k).parent.mkdir(parents=True, exist_ok=True)
            (self.repo / k).write_text(v)
        self.git("init", "-q", "-b", "main")
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "base")

    def git(self, *args):
        return subprocess.run(["git", *args], cwd=self.repo, env={**os.environ, **GIT_ENV},
                              check=True, capture_output=True, text=True).stdout

    def run_checks(self):
        p = subprocess.run([sys.executable, "-B", str(SCRIPT), "--config", "guards.json", "--base", "main"],
                           cwd=self.repo, capture_output=True, text=True)
        return p.returncode, p.stdout + p.stderr

    def test_clean_change_passes(self):
        (self.repo / "Toy/A.lean").write_text("def a := 2\n")
        self.assertEqual(self.run_checks(), (0, "STATIC_CHECKS: PASS\n"))

    def test_type_change_to_symlink(self):
        (self.repo / "Toy/A.lean").unlink()
        (self.repo / "Toy/A.lean").symlink_to(self.outside)
        self.assertIn("T\tToy/A.lean", self.git("diff", "--name-status", "main"))
        code, out = self.run_checks()
        self.assertEqual(code, 1, out)
        self.assertIn("Toy/A.lean: a symbolic link; refused", out)

    def test_new_symlink_tracked_and_untracked(self):
        (self.repo / "Toy/C.lean").symlink_to(self.outside)
        code, out = self.run_checks()
        self.assertEqual(code, 1, out)
        self.assertIn("Toy/C.lean: a symbolic link; refused", out)
        self.git("add", "-A")
        code, out = self.run_checks()
        self.assertIn("Toy/C.lean: a symbolic link; refused", out)
        self.assertNotIn("sorry", out)                                  # the target is never read


if __name__ == "__main__":
    unittest.main()
