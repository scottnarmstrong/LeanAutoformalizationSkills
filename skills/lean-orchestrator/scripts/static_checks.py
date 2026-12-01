#!/usr/bin/env python3
"""Static guards of a landing, run by the integrator before `lake build` (static_cmd).

    static_checks.py --config GUARDS.json --base REF [--print-tokens]

Run in the package directory of the candidate. REF is the trusted commit (`land.py` passes
the verified campaign commit, plus the protected files of approved policy packets). The guard
configuration and the frozen manifest are read from REF with `git show`, never from the
candidate; this script and its siblings are protected files, so a packet cannot change them
without an approval.

Checks, each failure naming the file:
  1. forbidden tokens in every `.lean` file that differs from REF (comments stripped): by
     default `sorry`/`admit` (except files whose frozen anchor is DRAFT_SORRY), `axiom`,
     `native_decide`, `unsafe`, `implemented_by`, `extern`, `initialize`, `run_cmd`,
     `run_elab`, `run_meta`, `#eval`, `#exit`, `debug.` options, and the declaration of
     syntax, notation, macros and elaborators. Such code runs at build time with the
     integrator's rights or changes what the checkers read. Allow a token for some paths
     with `allow` (glob → token names), e.g. notation in one reviewed file;
  2. `check_frozen_anchors.py` with the manifest of REF (if the config names one);
  3. `check_duplicate_names.py` over the library directories.

--print-tokens prints the token table for prompts: generate the prompt's list from this
configuration so that the rule and the guard are the same text.

GUARDS.json (package-relative path; keys): library_dirs (list, required), manifest (path
or null), allow ({glob: [token, ...]}), extra_tokens ({name: regex}).
Exit 0 pass, 1 fail, 2 configuration error.
"""
from __future__ import annotations

import argparse
import fnmatch
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAD = r"(?m)^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*(?:(?:private|protected|public|scoped|local|noncomputable|meta)\s+)*"
TOKENS = {
    "sorry": r"\b(?:sorry|admit)\b",
    "axiom": LEAD + r"axiom\b",
    "native_decide": r"\bnative_decide\b",
    "unsafe": r"\bunsafe\b",
    "implemented_by": r"\bimplemented_by\b",
    "extern": r"@\[[^\]]*\bextern\b",
    "initialize": LEAD + r"(?:builtin_)?initialize\b",
    "run_cmd": r"(?m)^[ \t]*(?:run_cmd|run_elab|run_meta)\b",
    "#eval": r"#eval\b|#exit\b",
    "debug_option": r"\bset_option\s+debug\.",
    "syntax": LEAD + r"(?:syntax|declare_syntax_cat|macro|macro_rules|elab|elab_rules|"
                     r"command_elab|term_elab|tactic_elab)\b|@\[[^\]]*\b(?:command_elab|term_elab|"
                     r"tactic|macro)\b",
    "notation": LEAD + r"(?:notation|infix|infixl|infixr|prefix|postfix|notation3)\b",
}


def strip_comments(text: str) -> str:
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


def git(*args: str) -> subprocess.CompletedProcess:
    return subprocess.run(["git", "-c", "core.quotepath=off", *args], capture_output=True, text=True)


def at_base(base: str, path: str) -> str | None:
    p = git("show", f"{base}:./{path}")
    return p.stdout if p.returncode == 0 else None


def tokens_of(cfg: dict) -> dict[str, str]:
    return {**TOKENS, **cfg.get("extra_tokens", {})}


def scan(path: str, text: str, tokens: dict[str, str], cfg: dict, drafts: set[str]) -> list[str]:
    allowed = {t for glob, ts in cfg.get("allow", {}).items() if fnmatch.fnmatchcase(path, glob) for t in ts}
    if path in drafts:
        allowed.add("sorry")
    body, bad = strip_comments(text), []
    for name, rx in tokens.items():
        if name in allowed:
            continue
        m = re.search(rx, body)
        if m:
            line = body.count("\n", 0, m.start()) + 1
            bad.append(f"{path}:{line}: forbidden token `{name}`")
    return bad


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--config", required=True)
    ap.add_argument("--base")
    ap.add_argument("--print-tokens", action="store_true")
    a = ap.parse_args(argv)
    if a.print_tokens:
        cfg = json.loads(Path(a.config).read_text(encoding="utf-8"))
        for name, rx in tokens_of(cfg).items():
            print(f"{name}\t{rx}")
        return 0
    if not a.base:
        print("static_checks: --base REF is required", file=sys.stderr)
        return 2
    raw = at_base(a.base, a.config)
    try:
        cfg = json.loads(raw) if raw is not None else None
        if not isinstance(cfg, dict) or not cfg.get("library_dirs"):
            raise ValueError("library_dirs missing")
    except ValueError as e:
        print(f"static_checks: no valid {a.config} at {a.base[:12]}: {e}", file=sys.stderr)
        return 2
    problems: list[str] = []
    manifest = at_base(a.base, cfg["manifest"]) if cfg.get("manifest") else None
    drafts: set[str] = set()
    if cfg.get("manifest"):
        if manifest is None:
            problems.append(f"{cfg['manifest']}: missing at the trusted base")
        else:
            try:
                drafts = {x["path"] for x in json.loads(manifest)["anchors"] if x.get("state") == "DRAFT_SORRY"}
            except (ValueError, KeyError, TypeError) as e:
                problems.append(f"{cfg['manifest']}: malformed at the trusted base: {e!r}")
    changed = git("diff", "--name-only", "--no-renames", "--diff-filter=AM", "--relative", a.base).stdout.split("\n")
    changed += git("ls-files", "--others", "--exclude-standard").stdout.split("\n")
    tokens = tokens_of(cfg)
    for path in sorted({p for p in changed if p.endswith(".lean")}):
        try:
            problems += scan(path, Path(path).read_text(encoding="utf-8"), tokens, cfg, drafts)
        except OSError:
            continue
    if manifest is not None:
        with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
            f.write(manifest)
        p = subprocess.run([sys.executable, "-B", str(HERE / "check_frozen_anchors.py"), "--root", ".",
                            "--manifest", f.name], capture_output=True, text=True)
        Path(f.name).unlink()
        if p.returncode:
            problems.append((p.stdout + p.stderr).strip())
    libs = [x for d in cfg["library_dirs"] for x in ("--library", d)]
    p = subprocess.run([sys.executable, "-B", str(HERE / "check_duplicate_names.py"), "--root", ".", *libs],
                       capture_output=True, text=True)
    if p.returncode:
        problems.append((p.stdout + p.stderr).strip())
    print("\n".join(problems) if problems else "STATIC_CHECKS: PASS")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
