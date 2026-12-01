#!/usr/bin/env python3
"""Compare the statements of a draft file with the proved theorems of the same names.

    stmt_check.py [options] DRAFT.lean MODULE [MODULE ...]

DRAFT.lean holds statements with `by sorry` bodies, kept outside the package (it is not a
`module`). Each theorem of the draft is looked up, by its full name, in the built MODULEs.

How it runs (no output of the checked modules is ever read):

  1. The draft is compiled to a transient `.olean` with the `lean` of the draft package
     (`--draft-root`, default `--root`). Only its error lines are read.
  2. The driver `StmtCheckDriver.lean` (next to this script; it imports only `Lean`) is
     elaborated by its own `lean --run`, with no project module on the search path. At run
     time it loads each side's environment with `importModules`: no project syntax is
     parsed, no initializer of the loaded modules runs, environment extensions are not
     loaded. It writes JSON to a file in a fresh random directory; that file is the only
     result read. Axioms come from Lean's own `collectAxioms` on that environment, which
     then walks every body (no axiom list stored in an `.olean` is used).
  3. Comparison. For each theorem: kind, universe parameters and canonical type; then, for
     every constant reachable from the type (transitively through definition types and
     values, constructor types, so structure fields too):
       * a constant of the package (its `.olean` under a project directory) must have the
         same kind, universe parameters, canonical type and value, and inductive data, on
         both sides;
       * a constant of a dependency must come from the same module on both sides and that
         module's `.olean` must be the same file or have the same SHA-256; there the walk
         stops;
       * a constant declared in different modules on the two sides, or in the draft itself
         (other than the theorem's own auxiliary constants), makes the theorem DIFFERENT.
     Canonical form: every subterm that is a proof is replaced by `AUTO_PROOF` (proof
     irrelevance; this covers proofs that Lean abstracts as `_proof_n` constants on one
     side only), binder names become `x`, metadata is dropped; binder kinds and universe
     parameters are kept. So MATCH means: equal types up to proofs, built from equal
     definitions, under the same dependencies.
  4. The axioms of every production theorem must stay within the allowed axioms.

Limits. The draft's elaboration uses the notation and elaborators of the modules it
imports: for adversarial use, elaborate drafts in a checkout of the trusted base revision
(`--draft-root`), not in the candidate. A MATCH says nothing about the proof beyond its
axioms; the kernel replay of a clean build is the evidence.

Output, one line per theorem: MATCH, DIFFERENT (with the first difference), NOT_PROVED,
NO_STATEMENT, AXIOMS, AXIOMS_MISSING; DRAFT_ERRORS or MODULE_ERRORS for the whole run; last
line `STMT_CHECK: PASS (n)` or `STMT_CHECK: FAIL (k)`. Exit 0 pass, 1 fail, 2 usage or tool
error.

Options (a --config JSON file may set the same keys: lake_cmd, allowed_axioms, tmp_dir,
root, draft_root, project_dirs; command-line values win):
  --root DIR            Lean package of the production modules (default: current directory)
  --draft-root DIR      Lean package in which the draft is elaborated (default: --root)
  --project-dir DIR     an `.olean` directory whose constants are compared by content
                        (repeatable; default: ROOT/.lake/build/lib/lean of each side)
  --only a,b / --skip a,b   select theorems by full or short name
  --allowed-axioms a,b  default propext,Classical.choice,Quot.sound
  --lake CMD            default "lake" (split on spaces); used only for `lake env`
  --tmp-dir DIR         where the transient files go (default: system temp)

Needs the package's modules built (`lake build MODULE...`); builds nothing.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import secrets
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

DEFAULT_AXIOMS = ("propext", "Classical.choice", "Quot.sound")
DRIVER = Path(__file__).resolve().with_name("StmtCheckDriver.lean")
META_KEYS = ("module", "olean", "project", "refs")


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


def errors_of(output: str) -> list[str]:
    return [line for line in output.splitlines() if re.search(r"(^|: )error(\([^)]*\))?: ", line)]


def first_difference(a: str, b: str) -> str:
    i = next((k for k in range(min(len(a), len(b))) if a[k] != b[k]), min(len(a), len(b)))
    lo = max(0, i - 60)
    return f"at char {i}: draft …{a[lo:i + 60]}… / proved …{b[lo:i + 60]}…"


class Olean:
    """Same-file-or-same-hash test for dependency `.olean` files, with a cache."""

    def __init__(self):
        self.cache: dict[str, str] = {}

    def digest(self, path: str) -> str:
        if path not in self.cache:
            h = hashlib.sha256()
            with open(path, "rb") as f:
                for block in iter(lambda: f.read(1 << 20), b""):
                    h.update(block)
            self.cache[path] = h.hexdigest()
        return self.cache[path]

    def same(self, a: str, b: str) -> bool:
        if not a or not b:
            return False
        if a == b:
            return True
        try:
            return self.digest(a) == self.digest(b)
        except OSError:
            return False


def is_aux(c: str, theorem: str) -> bool:
    """An auxiliary constant of the theorem itself (`T.match_1`, `T._proof_1`, ...)."""
    return c.startswith(theorem + ".")


def compare(n: str, d: dict, p: dict, draft_module: str, oleans: Olean) -> str | None:
    """None if theorem n matches; else the reason it is DIFFERENT."""
    dt, pt = d["theorems"][n], p["theorems"][n]
    if dt["kind"] != "theorem" or pt["kind"] != "theorem":
        return f"kind: draft {dt['kind']} / proved {pt['kind']}"
    for c in dt.get("refs", []):
        if (d["consts"].get(c) or {}).get("module") == draft_module and not is_aux(c, n):
            return f"LOCALCONST {c} is declared in the draft"
    if dt["levels"] != pt["levels"]:
        return f"universe parameters: draft {dt['levels']} / proved {pt['levels']}"
    if dt["type"] != pt["type"]:
        return first_difference(dt["type"], pt["type"])
    todo, seen = list(dt.get("refs", [])) + list(pt.get("refs", [])), set()
    while todo:
        c = todo.pop()
        if c in seen or c == "AUTO_PROOF":
            continue
        seen.add(c)
        dc, pc = d["consts"].get(c), p["consts"].get(c)
        if not dc or not pc or dc.get("missing") or pc.get("missing"):
            return f"constant {c} is unknown on one side"
        aux = is_aux(c, n)
        if dc.get("module") == draft_module and not aux:
            return f"LOCALCONST {c} is declared in the draft"
        if not aux and dc.get("module") != pc.get("module"):
            return f"{c} is declared in {dc.get('module')} (draft) and {pc.get('module')} (proved)"
        if not dc["project"] and not pc["project"]:
            if not oleans.same(dc.get("olean", ""), pc.get("olean", "")):
                return f"dependency module {dc.get('module')} (of {c}) differs between the two sides"
            continue
        if dc["project"] != pc["project"]:
            return f"{c} belongs to the package on one side only"
        for k in sorted(set(dc) | set(pc)):
            if k not in META_KEYS and dc.get(k) != pc.get(k):
                detail = (first_difference(dc[k], pc[k]) if isinstance(dc.get(k), str)
                          and isinstance(pc.get(k), str) else f"{dc.get(k)} / {pc.get(k)}")
                return f"definition of {c} differs ({k}) {detail}"
        todo += list(dc.get("refs", [])) + list(pc.get("refs", []))
    return None


def check(draft_text: str, modules: list[str], names: list[str], backend, allowed) -> tuple[list[str], int]:
    """Return (report lines, number of problems). `backend.draft(text, names)` returns
    (compiler output, draft module name, data or None); `backend.prod(modules, names)` returns
    (error text, data or None)."""
    lines, bad = [], 0
    if re.match(r"\s*(?:/-.*?-/\s*|--[^\n]*\n\s*)*module\b", draft_text, re.S):
        return ["DRAFT_ERRORS the draft is a `module`; keep drafts outside the package as plain files"], 1
    draft_out, draft_module, d = backend.draft(draft_text, names)
    errs = errors_of(draft_out)
    if errs or d is None:
        lines.append("DRAFT_ERRORS " + (errs[0] if errs else draft_out.strip()[-300:])[:300])
        bad += 1
    prod_err, p = backend.prod(modules, names)
    if p is None:
        lines.append("MODULE_ERRORS " + prod_err.strip()[-300:])
        return lines, bad + 1
    if d is None:
        return lines, bad
    oleans = Olean()
    for n in names:
        dt, pt = d["theorems"].get(n), p["theorems"].get(n)
        if dt is None or "`sorryAx" in dt.get("type", ""):
            lines.append(f"NO_STATEMENT {n}")
            bad += 1
            continue
        if pt is None:
            lines.append(f"NOT_PROVED {n}")
            bad += 1
            continue
        why = compare(n, d, p, draft_module, oleans)
        if why is None:
            lines.append(f"MATCH {n}")
        else:
            lines.append(f"DIFFERENT {n} {why}")
            bad += 1
    for n in names:
        if p["theorems"].get(n) is None:
            continue
        if n not in p.get("axioms", {}):
            lines.append(f"AXIOMS_MISSING {n}")
            bad += 1
            continue
        extra = set(p["axioms"][n]) - set(allowed)
        if extra:
            lines.append(f"AXIOMS {n} {sorted(extra)}")
            bad += 1
    return lines, bad


class LeanSide:
    """The `lean`, sysroot and search path of one Lean package, from `lake env`."""

    def __init__(self, root: Path, lake: list[str], project_dirs: list[str] | None):
        self.root = root
        try:
            p = subprocess.run([*lake, "env"], cwd=root, capture_output=True, text=True,
                               errors="replace")
        except OSError as e:
            raise ToolError(f"cannot run {lake[0]}: {e}")
        if p.returncode:
            raise ToolError(f"`lake env` failed in {root}: {p.stderr.strip()[-300:]}")
        env = dict(line.split("=", 1) for line in p.stdout.splitlines() if "=" in line)
        self.lean = env.get("LEAN") or shutil.which("lean") or "lean"
        self.sysroot = env.get("LEAN_SYSROOT", "")
        self.path = [x for x in env.get("LEAN_PATH", "").split(os.pathsep) if x]
        if not self.sysroot:
            raise ToolError(f"`lake env` in {root} gives no LEAN_SYSROOT")
        dirs = project_dirs or [str(root / ".lake" / "build" / "lib" / "lean")]
        self.project_dirs = [os.path.realpath(x) for x in dirs]

    def dump(self, work: Path, extra_path: list[str], imports: list[str], names: list[str],
             project_dirs: list[str], axioms: bool, all_in_modules: bool = False
             ) -> tuple[str, dict | None]:
        out = work / (secrets.token_hex(16) + ".json")
        spec = work / (secrets.token_hex(16) + ".spec")
        spec.write_text(json.dumps({
            "sysroot": self.sysroot, "searchPath": self.path + extra_path, "imports": imports,
            "names": names, "projectDirs": project_dirs, "axioms": axioms, "out": str(out),
            "allInModules": all_in_modules}))
        env = {k: v for k, v in os.environ.items() if k not in ("LEAN_PATH", "LEAN_SRC_PATH")}
        p = subprocess.run([self.lean, "--run", str(DRIVER), str(spec)], cwd=work, env=env,
                           capture_output=True, text=True, errors="replace")
        try:
            data = json.loads(out.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            return (p.stderr + p.stdout)[-2000:] or f"driver exit {p.returncode}", None
        if p.returncode or not data.get("complete"):
            return (p.stderr + p.stdout)[-2000:], None
        return "", data


class Backend:
    def __init__(self, prod: LeanSide, draft: LeanSide, tmp_dir: str | None):
        self.p, self.d = prod, draft
        self.work = Path(tempfile.mkdtemp(prefix="stmt-check-", dir=tmp_dir))

    def close(self):
        shutil.rmtree(self.work, ignore_errors=True)

    def draft(self, text: str, names: list[str]):
        mod = "StmtCheckDraft" + secrets.token_hex(8)
        src = self.work / (mod + ".lean")
        src.write_text(text, encoding="utf-8")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(self.d.path))
        p = subprocess.run([self.d.lean, "-R", str(self.work), "-o", str(self.work / (mod + ".olean")),
                            str(src)], cwd=self.d.root, env=env, capture_output=True, text=True,
                           errors="replace")
        out = p.stdout + p.stderr
        if p.returncode or errors_of(out):
            return out or f"lean exit {p.returncode}", mod, None
        err, data = self.d.dump(self.work, [str(self.work)], [mod], names,
                                self.d.project_dirs + [os.path.realpath(self.work)], False)
        return out + err, mod, data

    def prod(self, modules: list[str], names: list[str]):
        return self.p.dump(self.work, [], modules, names, self.p.project_dirs, True)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("draft")
    ap.add_argument("modules", nargs="+")
    ap.add_argument("--config")
    ap.add_argument("--root")
    ap.add_argument("--draft-root")
    ap.add_argument("--project-dir", action="append")
    ap.add_argument("--only", default="")
    ap.add_argument("--skip", default="")
    ap.add_argument("--allowed-axioms")
    ap.add_argument("--lake")
    ap.add_argument("--tmp-dir")
    a = ap.parse_args(argv)
    backend = None
    try:
        cfg = json.loads(Path(a.config).read_text(encoding="utf-8")) if a.config else {}
        unknown = set(cfg) - {"lake_cmd", "allowed_axioms", "tmp_dir", "root", "draft_root",
                              "project_dirs"}
        if unknown:
            raise ToolError(f"unknown config keys {sorted(unknown)}")
        lake = a.lake.split() if a.lake else cfg.get("lake_cmd", ["lake"])
        lake = lake.split() if isinstance(lake, str) else list(lake)
        allowed = (a.allowed_axioms.split(",") if a.allowed_axioms is not None
                   else cfg.get("allowed_axioms", list(DEFAULT_AXIOMS)))
        root = Path(a.root or cfg.get("root") or ".").resolve()
        draft_root = Path(a.draft_root or cfg.get("draft_root") or root).resolve()
        project_dirs = a.project_dir or cfg.get("project_dirs")
        tmp_dir = a.tmp_dir or cfg.get("tmp_dir") or os.environ.get("STMT_CHECK_TMP") or None
        text = Path(a.draft).read_text(encoding="utf-8")
        names = select(theorem_names(text), set(filter(None, a.only.split(","))),
                       set(filter(None, a.skip.split(","))))
        if not names:
            raise ToolError("no theorems selected in the draft")
        if not DRIVER.is_file():
            raise ToolError(f"missing {DRIVER.name} next to this script")
        prod = LeanSide(root, lake, project_dirs)
        draft = prod if draft_root == root else LeanSide(draft_root, lake, project_dirs)
        backend = Backend(prod, draft, tmp_dir)
        lines, bad = check(text, a.modules, names, backend, allowed)
    except (OSError, ValueError, ToolError) as e:
        print(f"stmt_check: {e}", file=sys.stderr)
        return 2
    finally:
        if backend:
            backend.close()
    print("\n".join(lines))
    print(f"STMT_CHECK: {'FAIL' if bad else 'PASS'} ({bad if bad else len(names)})")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
