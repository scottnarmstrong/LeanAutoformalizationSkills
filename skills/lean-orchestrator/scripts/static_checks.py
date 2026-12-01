#!/usr/bin/env python3
"""Static guards of a landing, run by the integrator before `lake build` (static_cmd).

    static_checks.py --config GUARDS.json --base REF [--print-tokens]

Run in the package directory of the candidate. REF is the trusted commit (`land.py` passes
the verified campaign commit, plus the protected files of approved policy packets). The guard
configuration and the frozen manifest are read from REF with `git show`, never from the
candidate; this script and its siblings are protected files, so a packet cannot change them
without an approval.

Checks, each failure naming the file:
  0. every path that differs from REF (added, modified or changed in type, and untracked
     files) must not be a symbolic link: a link is scanned through a target that can change
     between the scan and `lake build`;
  1. forbidden tokens in every `.lean` file that differs from REF. Comments and the text of
     string and character literals are blanked first (the code inside `{…}` of an
     interpolated string `s!"…"`/`m!"…"` is kept), then each word is matched anywhere, not
     only at the start of a line, so `open Lean in run_cmd …` and `scoped[NS] notation …`
     are caught. By default: `sorry`/`admit` (except files whose frozen anchor is
     DRAFT_SORRY), `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`,
     `initialize`/`builtin_initialize`, `run_cmd`, `run_elab`, `run_meta`, `run_tac`,
     `by_elab`, `#eval`, `#exit`, `debug.` options, the declaration of syntax, notation,
     macros, elaborators, simprocs and `register_…`/`declare_…` commands, and, inside both
     `@[…]` and `attribute […]`, the attributes that install code (`command_elab`,
     `term_elab`, `tactic`, `macro`, `init`, `builtin_init`, every `builtin_…`, `delab`,
     `app_unexpander`, `simproc`, `extern`, …). Such code runs at build time with the
     integrator's rights or changes what the checkers read. The words are a fixed list:
     project extensions that install code under another name need `extra_tokens`. Allow a
     token for some paths with `allow` (glob → token names), e.g. notation in one reviewed
     file;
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
# A word starts where no identifier character, `.`, `'` or `«` precedes it, and ends where
# no identifier character, `'`, `!` or `?` follows; matched in code with comments and
# literal text blanked (see `code_only`).
W = r"(?<![\w.'«])"
E = r"(?![\w'!?])"
ATTR_WORDS = (r"command_elab|term_elab|tactic|macro|init|builtin_init|builtin_\w+|delab|"
              r"app_unexpander|simproc|dsimproc|extern|implemented_by|env_linter|"
              r"code_action|norm_num|positivity")
TOKENS = {
    "sorry": r"\b(?:sorry|admit)\b",
    "axiom": W + r"axiom" + E,
    "native_decide": r"\bnative_decide\b",
    "unsafe": r"\bunsafe\b",
    "implemented_by": r"\bimplemented_by\b",
    "extern": W + r"extern" + E,
    "initialize": W + r"(?:builtin_)?initialize" + E,
    "run_cmd": W + r"(?:run_cmd|run_elab|run_meta|run_tac|by_elab)" + E,
    "#eval": r"#(?:eval|exit)\b",
    "debug_option": r"\bset_option\s+debug\.",
    "syntax": W + r"(?:syntax|declare_syntax_cat|macro|macro_rules|elab|elab_rules|"
                  r"command_elab|term_elab|tactic_elab|simproc|dsimproc|builtin_simproc|"
                  r"binder_predicate|register_\w+|declare_\w+)" + E,
    "notation": W + r"(?:notation|notation3|infix|infixl|infixr|prefix|postfix)" + E,
}
# Checked inside the brackets of every `@[…]` and `attribute […]` (nesting respected).
ATTRIBUTE = W + r"(?:" + ATTR_WORDS + r")" + E


def _blank(s: str) -> str:
    return "".join("\n" if c == "\n" else " " for c in s)


CHAR_LIT = re.compile(r"'(?:\\(?:u\{[0-9a-fA-F]+\}|x[0-9a-fA-F]{2}|.)|[^\\'\n])'")
RAW_STR = re.compile(r'r(#*)"')


def code_only(text: str) -> str:
    """The text with comments and the contents of string and character literals replaced by
    blanks (line breaks kept, so offsets and line numbers are unchanged). In an interpolated
    string (`"` right after `!`) the code inside `{…}` is kept. Unterminated literals and
    comments blank the rest of the text, which can only hide code that does not compile."""
    out: list[str] = []
    i, n = 0, len(text)

    def ident_char(k: int) -> bool:
        return k >= 0 and (text[k].isalnum() or text[k] in "_'!?.")

    def string(j: int, interp: bool) -> int:
        """j is just after the opening quote; return the index after the closing quote."""
        while j < n:
            c = text[j]
            if c == "\\":
                out.append(_blank(text[j:j + 2]))
                j += 2
            elif c == '"':
                out.append('"')
                return j + 1
            elif interp and c == "{":
                out.append("{")
                j = code(j + 1, closing="}")
            else:
                out.append(_blank(c))
                j += 1
        return j

    def code(j: int, closing: str | None = None) -> int:
        depth = 0
        while j < n:
            c = text[j]
            if text.startswith("/-", j):
                k, d = j + 2, 1
                while k < n and d:
                    if text.startswith("/-", k):
                        d, k = d + 1, k + 2
                    elif text.startswith("-/", k):
                        d, k = d - 1, k + 2
                    else:
                        k += 1
                out.append(_blank(text[j:k]))
                j = k
            elif text.startswith("--", j):
                k = text.find("\n", j)
                k = n if k < 0 else k
                out.append(_blank(text[j:k]))
                j = k
            elif c == '"':
                out.append('"')
                j = string(j + 1, interp=j > 0 and text[j - 1] == "!")
            elif c == "r" and not ident_char(j - 1) and (m := RAW_STR.match(text, j)):
                end = text.find('"' + m.group(1), m.end())
                k = n if end < 0 else end + 1 + len(m.group(1))
                out.append(m.group(0) + _blank(text[m.end():k]))
                j = k
            elif c == "'" and not ident_char(j - 1) and (m := CHAR_LIT.match(text, j)):
                out.append("'" + _blank(m.group(0)[1:-1]) + "'")
                j = m.end()
            elif closing and c == "{":
                depth += 1
                out.append(c)
                j += 1
            elif closing and c == closing:
                if depth == 0:
                    out.append(c)
                    return j + 1
                depth -= 1
                out.append(c)
                j += 1
            else:
                out.append(c)
                j += 1
        return j

    while i < n:
        i = code(i)
    return "".join(out)


def attribute_spans(body: str) -> list[tuple[int, int]]:
    """(start, end) of the bracket contents of every `@[…]` and `attribute […]`."""
    spans = []
    for m in re.finditer(r"@\[|" + W + r"attribute\s*\[", body):
        j, depth = m.end(), 1
        while j < len(body) and depth:
            depth += {"[": 1, "]": -1}.get(body[j], 0)
            j += 1
        spans.append((m.end(), j))
    return spans


def symlinks(changed: list[str]) -> list[str]:
    return sorted(p for p in changed if p and Path(p).is_symlink())


def git(*args: str) -> subprocess.CompletedProcess:
    return subprocess.run(["git", "-c", "core.quotepath=off", *args], capture_output=True, text=True)


def at_base(base: str, path: str) -> str | None:
    p = git("show", f"{base}:./{path}")
    return p.stdout if p.returncode == 0 else None


def tokens_of(cfg: dict) -> dict[str, str]:
    return {**TOKENS, "attribute": "@[…] / attribute […] containing " + ATTRIBUTE,
            **cfg.get("extra_tokens", {})}


def scan(path: str, text: str, tokens: dict[str, str], cfg: dict, drafts: set[str]) -> list[str]:
    allowed = {t for glob, ts in cfg.get("allow", {}).items() if fnmatch.fnmatchcase(path, glob) for t in ts}
    if path in drafts:
        allowed.add("sorry")
    body, bad = code_only(text), []
    for name, rx in tokens.items():
        if name in allowed or name == "attribute":
            continue
        m = re.search(rx, body)
        if m:
            line = body.count("\n", 0, m.start()) + 1
            bad.append(f"{path}:{line}: forbidden token `{name}`")
    if "attribute" not in allowed:
        for lo, hi in attribute_spans(body):
            if m := re.search(ATTRIBUTE, body[lo:hi]):
                line = body.count("\n", 0, lo + m.start()) + 1
                bad.append(f"{path}:{line}: forbidden token `attribute` ({m.group(0)})")
                break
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
    changed = git("diff", "--name-only", "--no-renames", "--diff-filter=AMT", "--relative", "-z",
                  a.base).stdout.split("\0")
    changed += git("ls-files", "--others", "--exclude-standard", "-z").stdout.split("\0")
    problems += [f"{p}: a symbolic link; refused" for p in symlinks(changed)]
    tokens = tokens_of(cfg)
    for path in sorted({p for p in changed if p.endswith(".lean") and not Path(p).is_symlink()}):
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
