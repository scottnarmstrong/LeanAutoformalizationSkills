#!/usr/bin/env python3
"""Compare the statements of a draft file with the proved theorems of the same names.

    stmt_check.py [options] DRAFT.lean MODULE [MODULE ...]

DRAFT.lean holds statements with `by sorry` bodies, kept outside the package (it is not a
`module`). Each theorem of the draft is looked up, by its full name, in the built MODULEs.
Both elaborated types are canonicalized inside Lean and compared as expressions:

  * binder names become `x` and metadata is dropped; binder kinds (explicit, implicit,
    instance, strict) and universe parameters are kept;
  * a constant `X._proof_n` (a proof that Lean abstracted and named after the first
    declaration using it) becomes `AUTO_PROOF`, but only if its type is a proposition;
  * the check fails closed: a draft that does not elaborate, a constant declared in the
    draft itself, a generated matcher (`.match_n`) or a `_proof_` constant that is not a
    proof makes the theorem DIFFERENT; a missing `#print axioms` answer is an error.
    A proof term inside a statement (e.g. `⟨0, by decide⟩`) that Lean abstracts in the
    module but not in the plain draft also gives DIFFERENT: compare such a pair by hand.

Then `#print axioms` of every production theorem must stay within the allowed axioms.

Output, one line per theorem: MATCH, DIFFERENT (with the first differing position),
NOT_PROVED, NO_STATEMENT, AXIOMS, AXIOMS_UNPARSED; last line `STMT_CHECK: PASS (n)` or
`STMT_CHECK: FAIL (k)`. Exit 0 pass, 1 fail, 2 usage or tool error.

Options (a --config JSON file may set the same keys: lake_cmd, allowed_axioms, tmp_dir,
root; command-line values win):
  --root DIR            Lean package directory (default: current directory)
  --only a,b / --skip a,b   select theorems by full or short name
  --allowed-axioms a,b  default propext,Classical.choice,Quot.sound
  --lake CMD            default "lake" (split on spaces)
  --tmp-dir DIR         where the transient .lean files go (default: system temp)

Needs the package's modules built (`lake build MODULE...`); it runs `lake lean` three times
at most and builds nothing.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

DEFAULT_AXIOMS = ("propext", "Classical.choice", "Quot.sound")
FLAGS = ("NOTPROOF", "LOCALCONST", "MATCHER")

META = r'''
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  for n in [NAMES] do
    let env ← getEnv
    match env.find? n with
    | none => logInfo m!"@@STMT {n}\nMISSING\n@@END"
    | some ci =>
      let mut proofs : Array Name := #[]
      let mut bad : String := ""
      for c in ci.type.getUsedConstants do
        if c.components.any (fun q => (q.toString.splitOn "_proof_").length > 1) then
          match env.find? c with
          | some cc =>
            if ← Meta.isProp cc.type then proofs := proofs.push c
            else bad := bad ++ s!" NOTPROOF {c}"
          | none => bad := bad ++ s!" NOTPROOF {c}"
      for c in ci.type.getUsedConstants do
        if (env.getModuleIdxFor? c).isNone && !proofs.contains c then
          bad := bad ++ s!" LOCALCONST {c}"
        if (c.toString.splitOn ".match_").length > 1 then
          bad := bad ++ s!" MATCHER {c}"
      let ps := proofs
      let t ← Core.transform ci.type (post := fun e => match e with
        | .lam _ ty b bi => return .done (.lam `x ty b bi)
        | .forallE _ ty b bi => return .done (.forallE `x ty b bi)
        | .letE _ ty v b nd => return .done (.letE `x ty v b nd)
        | .mdata _ e' => return .done e'
        | .const c us => return .done (if ps.contains c then .const `AUTO_PROOF us else e)
        | _ => return .done e)
      let kind := match ci with
        | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque" | _ => "other"
      let body := (repr t).pretty 1000000000
      logInfo m!"@@STMT {n}\n{kind} {ci.levelParams} {body}{bad}\n@@END"
'''


class ToolError(Exception):
    pass


def strip_comments(text: str) -> str:
    """Remove `--` comments and nested `/- -/` comments, keeping line breaks."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith("-/", i):
            depth, i = depth - 1, i + 2
        elif depth:
            out.append("\n" if text[i] == "\n" else "")
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


DECL = re.compile(r"(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable)\s+)*"
                  r"(?:theorem|lemma)\s+([^\s:({\[⦃]+)")


def theorem_names(text: str) -> list[str]:
    """Full names of the theorems of a draft (lexical: namespace/section/end nesting)."""
    stack: list[tuple[str, str]] = []
    names = []
    for raw in strip_comments(text).splitlines():
        line = raw.strip()
        if m := re.match(r"namespace\s+(\S+)", line):
            stack.append(("ns", m.group(1)))
        elif m := re.match(r"(?:noncomputable\s+)?section\b\s*(\S*)", line):
            stack.append(("sec", m.group(1)))
        elif m := re.match(r"end\b\s*(\S*)\s*$", line):
            if stack:
                stack.pop()
        elif m := DECL.match(line):
            name = m.group(1)
            if name.startswith("_root_."):
                names.append(name[len("_root_."):])
            else:
                names.append(".".join([n for k, n in stack if k == "ns"] + [name]))
    return names


def select(names: list[str], only: set[str], skip: set[str]) -> list[str]:
    def hit(n, qs):
        return any(n == q or n.endswith("." + q) for q in qs)
    return [n for n in names if (not only or hit(n, only)) and not hit(n, skip)]


def add_lean_import(draft: str) -> str:
    """Make `Lean` available to the appended metaprogram: insert `import Lean` before the
    first import of the header (or at the top)."""
    m = re.search(r"(?m)^import\s", draft)
    if m:
        return draft[:m.start()] + "import Lean\n" + draft[m.start():]
    return "import Lean\n" + draft


def meta(names: list[str]) -> str:
    return META.replace("NAMES", ", ".join("`" + n for n in names))


def parse_statements(output: str) -> dict[str, str]:
    found = {}
    for m in re.finditer(r"@@STMT (\S+)\n(.*?)\n@@END", output, re.S):
        found[m.group(1)] = m.group(2).strip()
    return found


def errors_of(output: str) -> list[str]:
    return [line for line in output.splitlines() if re.search(r"(^|: )error(\([^)]*\))?: ", line)]


def first_difference(a: str, b: str) -> str:
    i = next((k for k in range(min(len(a), len(b))) if a[k] != b[k]), min(len(a), len(b)))
    lo = max(0, i - 60)
    return f"at char {i}: draft …{a[lo:i + 60]}… / proved …{b[lo:i + 60]}…"


class Runner:
    def __init__(self, root: Path, lake: list[str], tmp_dir: str | None):
        self.root, self.lake, self.tmp_dir = root, lake, tmp_dir

    def __call__(self, source: str) -> str:
        with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=self.tmp_dir, delete=False,
                                         encoding="utf-8") as f:
            f.write(source)
        try:
            p = subprocess.run([*self.lake, "lean", f.name], cwd=self.root, capture_output=True,
                               text=True, errors="replace")
        except OSError as e:
            raise ToolError(f"cannot run {self.lake[0]}: {e}")
        finally:
            os.unlink(f.name)
        return p.stdout + p.stderr


def check(draft_text: str, modules: list[str], names: list[str], run, allowed) -> tuple[list[str], int]:
    """Return (report lines, number of problems)."""
    lines, bad = [], 0
    if re.match(r"\s*(?:/-.*?-/\s*|--[^\n]*\n\s*)*module\b", draft_text, re.S):
        return ["DRAFT_ERRORS the draft is a `module`; keep drafts outside the package as plain files"], 1
    draft_out = run(add_lean_import(draft_text) + "\n" + meta(names))
    imports = "".join(f"import {m}\n" for m in modules) + "import Lean\n"
    prod_out = run(imports + meta(names) + "".join(f"\n#print axioms {n}" for n in names) + "\n")
    errs = errors_of(draft_out)
    if errs:
        lines.append("DRAFT_ERRORS " + errs[0][:300])
        bad += 1
    perrs = [e for e in errors_of(prod_out) if "unknown constant" not in e.lower()]
    if perrs:
        lines.append("MODULE_ERRORS " + perrs[0][:300])
        bad += 1
    d1, d2 = parse_statements(draft_out), parse_statements(prod_out)
    for n in names:
        if n not in d1 or d1[n] == "MISSING":
            lines.append(f"NO_STATEMENT {n}")
            bad += 1
            continue
        if n not in d2 or d2[n] == "MISSING":
            lines.append(f"NOT_PROVED {n}")
            bad += 1
            continue
        flags = re.findall(r" (?:%s) \S+" % "|".join(FLAGS), d1[n] + " " + d2[n])
        if d1[n] == d2[n] and not flags:
            lines.append(f"MATCH {n}")
            continue
        bad += 1
        lines.append(f"DIFFERENT {n}" + (f" flags:{''.join(flags[:3])}" if flags else
                                         " " + first_difference(d1[n], d2[n])))
    found = {m.group(1): m.group(2) for m in re.finditer(
        r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", prod_out)}
    for n in names:
        if d2.get(n, "MISSING") == "MISSING":
            continue
        if n not in found:
            lines.append(f"AXIOMS_UNPARSED {n}")
            bad += 1
            continue
        extra = {x.strip() for x in (found[n] or "").split(",") if x.strip()} - set(allowed)
        if extra:
            lines.append(f"AXIOMS {n} {sorted(extra)}")
            bad += 1
    return lines, bad


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("draft")
    ap.add_argument("modules", nargs="+")
    ap.add_argument("--config")
    ap.add_argument("--root")
    ap.add_argument("--only", default="")
    ap.add_argument("--skip", default="")
    ap.add_argument("--allowed-axioms")
    ap.add_argument("--lake")
    ap.add_argument("--tmp-dir")
    a = ap.parse_args(argv)
    try:
        cfg = json.loads(Path(a.config).read_text(encoding="utf-8")) if a.config else {}
        unknown = set(cfg) - {"lake_cmd", "allowed_axioms", "tmp_dir", "root"}
        if unknown:
            raise ToolError(f"unknown config keys {sorted(unknown)}")
        lake = a.lake.split() if a.lake else cfg.get("lake_cmd", ["lake"])
        lake = lake.split() if isinstance(lake, str) else list(lake)
        allowed = (a.allowed_axioms.split(",") if a.allowed_axioms is not None
                   else cfg.get("allowed_axioms", list(DEFAULT_AXIOMS)))
        root = Path(a.root or cfg.get("root") or ".").resolve()
        tmp_dir = a.tmp_dir or cfg.get("tmp_dir") or os.environ.get("STMT_CHECK_TMP") or None
        text = Path(a.draft).read_text(encoding="utf-8")
        names = select(theorem_names(text), set(filter(None, a.only.split(","))),
                       set(filter(None, a.skip.split(","))))
        if not names:
            raise ToolError("no theorems selected in the draft")
        lines, bad = check(text, a.modules, names, Runner(root, lake, tmp_dir), allowed)
    except (OSError, ValueError, ToolError) as e:
        print(f"stmt_check: {e}", file=sys.stderr)
        return 2
    print("\n".join(lines))
    print(f"STMT_CHECK: {'FAIL' if bad else 'PASS'} ({bad if bad else len(names)})")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
