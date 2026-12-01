#!/usr/bin/env python3
"""Static guards of a landing, run by the integrator before `lake build` (static_cmd).

    static_checks.py --config GUARDS.json --base REF [--print-tokens]

This is a lint, not a security boundary: it refuses the known ways for a packet to run code
or change what the checkers read during the build, and it errs on the side of refusing, but
a list of words cannot be complete, so packet code may still run during any build, the
nightly clean rebuild included. Credit rests on the clean rebuild in a fresh clone with the
trusted base's toolchain, its kernel replay and its axiom scan (the only gate against
`sorry`), and always assumes that no packet code ran during the rebuild, which this guard
cannot guarantee: the replay and the scan read the `.olean` files the build wrote, so isolating
them from the build protects the checkers and their answers, not the build output. Only
per-module sandboxed compiles would remove the assumption; this repository does not provide
them. Never on this guard.

Run in the package directory of the candidate. REF is the trusted commit (`land.py` passes
the verified campaign commit, plus the protected files of approved policy packets). The guard
configuration and the frozen manifest are read from REF with `git show`, never from the
candidate; this script and its siblings are protected files, so a packet cannot change them
without an approval.

Checks, each failure naming the file:
  0. every path that differs from REF (added, modified or changed in type, and untracked
     files) must not be a symbolic link: a link is scanned through a target that can change
     between the scan and `lake build`;
  1. a lexer refusal or a forbidden token in every `.lean` file that differs from REF.
     The lexer follows Lean's tokenizer far enough to blank comments and the text of
     literals, and fails closed where it would otherwise have to guess (see `lex`): a
     string literal holding `{` (whatever precedes it: `s!`, `m!`, `f!`, `throwError`,
     `trace[…]`, any word glued to the quote, or nothing), a doc comment holding `{`
     (`docstring_brace`; with `doc.verso` braces elaborate code; `allow` may lift this one
     while `doc.verso` is off for the package), an escaped name `«…»` that is not an
     ordinary identifier, a malformed or ambiguous character literal, a comment opener
     glued to a symbol, and anything unterminated. Character literals, nested block
     comments and raw strings (`r"…"`, `r#"…"#`) are read as Lean reads them. Then each
     word is matched anywhere, not only at the start of a line, so `open Lean in run_cmd
     …` and `scoped[NS] notation …` are caught. By default: `sorry`/`admit` (except files
     whose frozen anchor is DRAFT_SORRY), `axiom`, `native_decide` (and `decide +native`),
     `unsafe`, `implemented_by`, `extern`, `initialize`/`builtin_initialize`, `run_cmd`,
     `run_elab`, `run_meta`, `run_tac`, `by_elab`, `#eval`, `#exit`, `set_option` of a
     `debug.` option, of `doc.verso` or with an escaped (`«…»`) option name, the
     declaration of syntax, notation, macros, elaborators, simprocs and
     `register_…`/`declare_…` commands, and, inside both `@[…]` and `attribute […]`, any
     escaped name and every attribute that is not on the allow-list of plain attributes
     (`PLAIN_ATTRIBUTES`: `simp`, `ext`, `instance`, `reducible`, `inline`, `norm_cast`,
     `to_additive`, `gcongr`, `fun_prop`, `aesop`, …; extend it per project with
     `extra_attributes`), so `formatter`, `parenthesizer`, `command_elab`, `tactic`,
     `macro`, `init`, every `builtin_…`, `…_parser`, `…_elab`, `delab`, `app_unexpander`,
     `positivity`, `norm_num` and any other attribute name nobody listed are refused there.
     The arguments of an allowed attribute are checked only against the deny-list
     `ATTR_WORDS`, not the allow-list, so an attribute applied through another and missing
     from that list passes (`to_additive (attr := missing_docs_handler …)` runs code at
     build time). Such code runs at build time with the builder's rights, or changes what
     the checkers read. The
     other words are a fixed list: project extensions that install code under another name
     need `extra_tokens`. Allow a token for some paths with `allow` (glob → token names),
     e.g. notation in one reviewed file; the lexer refusals other than `docstring_brace`
     cannot be allowed;
  2. `check_frozen_anchors.py` with the manifest of REF (if the config names one);
  3. `check_duplicate_names.py` over the library directories.

--print-tokens prints the token table for prompts: generate the prompt's list from this
configuration so that the rule and the guard are the same text.

GUARDS.json (package-relative path; keys): library_dirs (list, required), manifest (path
or null), allow ({glob: [token, ...]}), extra_tokens ({name: regex}), extra_attributes
([attribute name, ...]: plain attributes of the project's dependencies, reviewed).
git runs with GIT_NO_REPLACE_OBJECTS=1 (a replace ref cannot change what REF names).
Exit 0 pass, 1 fail, 2 configuration error.
"""
from __future__ import annotations

import argparse
import fnmatch
import json
import os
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
ATTR_WORDS = (r"command_elab|term_elab|tactic|macro|init|builtin_init|builtin_\w+|delab|app_delab|"
              r"\w+_parser|\w+_elab|\w*formatter|\w*parenthesizer|doc_\w+|"
              r"app_unexpander|simproc|dsimproc|\w+_simproc|\w+_dsimproc|extern|implemented_by|"
              r"env_linter|\w*code_action\w*|norm_num|positivity|csimp|export")
# Attributes whose handler only records data about the declaration (simp and other lemma
# sets, instances, reducibility, code generation hints, generated lemmas). Every other
# attribute in `@[…]` or `attribute […]` is refused unless guards.json lists it in
# `extra_attributes`: Lean 4.35 registers about 190 attributes, and many evaluate the tagged
# declaration at build time (`formatter`, `parenthesizer`, `combinator_formatter`,
# `combinator_parenthesizer`, `category_parenthesizer`, every `…_parser`, `…_elab`,
# `builtin_…`, `delab`, `app_unexpander`, `tactic`, `macro`, `init`, `doc_role` and the other
# `doc_…`, `code_action_provider`, `quot_precheck`, `missing_docs_handler`,
# `unused_variables_ignore_fn`, `server_rpc_method`, `widget_module`, `cbv_eval`, `cpass`,
# `frameproc`, `sym_simproc`, `try_tactic`, `grind_tactic`, …; Mathlib adds `positivity`,
# `norm_num` and other extensions). The allow-list fails closed on the attribute names nobody
# listed in `@[…]` and `attribute […]`. The arguments of an allowed attribute (an attribute
# applied through another, as in `to_additive (attr := …)`, or an Aesop `tactic` rule) are
# only scanned for the deny-list ATTR_WORDS, which lacks several of the names above
# (`cpass`, `missing_docs_handler`, `try_tactic`, `quot_precheck`, …): there the guard does
# not fail closed.
PLAIN_ATTRIBUTES = frozenset("""
    simp seval grind grind! grind? grind!? ext expose no_expose reducible irreducible
    semireducible implicit_reducible instance_reducible inline noinline macro_inline
    always_inline inline_if_reduce specialize nospecialize weak_specialize never_extract
    instance default_instance class norm_cast push_cast coe refl symm trans congr
    match_pattern elab_as_elim elab_without_expected_type induction_eliminator
    cases_eliminator recursor deprecated inherit_doc pp_nodot pp_using_anonymous_constructor
    wf_preprocess bv_normalize partial_fixpoint_monotone
    to_additive to_dual simps gcongr fun_prop measurability continuity aesop mono bound
    nontriviality field_simps mfld_simps nolint reassoc elementwise mk_iff zify_simps
    qify_simps stacks kerodon
""".split())
TOKENS = {
    "sorry": r"\b(?:sorry|admit)\b",
    "axiom": W + r"axiom" + E,
    "native_decide": r"\bnative_decide\b|\+native" + E + r"|\bnative\s*:=\s*true\b",
    "unsafe": r"\bunsafe\b",
    "implemented_by": r"\bimplemented_by\b",
    "extern": W + r"extern" + E,
    "initialize": W + r"(?:builtin_)?initialize" + E,
    "run_cmd": W + r"(?:run_cmd|run_elab|run_meta|run_tac|by_elab)" + E,
    "#eval": r"#(?:eval|exit)\b",
    "debug_option": r"\bset_option\s+(?:debug\.|doc\.verso\b|\S*«)",
    "syntax": W + r"(?:syntax|declare_syntax_cat|macro|macro_rules|elab|elab_rules|"
                  r"command_elab|term_elab|tactic_elab|simproc|dsimproc|builtin_simproc|"
                  r"binder_predicate|register_\w+|declare_\w+)" + E,
    "notation": W + r"(?:notation|notation3|infix|infixl|infixr|prefix|postfix)" + E,
}
# Lexer refusals that `allow` may lift for reviewed paths; the others never can, because the
# scan itself would no longer be reliable (an accepted brace in a string could hide code).
ALLOWABLE = {"docstring_brace"}
# Checked inside the brackets of every `@[…]` and `attribute […]` (nesting respected).
ATTRIBUTE = W + r"(?:" + ATTR_WORDS + r")" + E


def _blank(s: str) -> str:
    return "".join("\n" if c == "\n" else " " for c in s)


def _letter_like(c: str) -> bool:
    v = ord(c)
    return ((0x3b1 <= v <= 0x3c9 and v != 0x3bb) or (0x391 <= v <= 0x3a9 and v not in (0x3a0, 0x3a3))
            or 0x3ca <= v <= 0x3fb or 0x1f00 <= v <= 0x1ffe or 0x2100 <= v <= 0x214f
            or 0x1d49c <= v <= 0x1d59f)


def id_first(c: str) -> bool:
    """Lean's `isIdFirst` (ASCII letters, `_`, letter-like symbols)."""
    return (c.isascii() and c.isalpha()) or c == "_" or _letter_like(c)


def id_rest(c: str) -> bool:
    """Lean's `isIdRest`."""
    v = ord(c)
    return (id_first(c) or (c.isascii() and c.isdigit()) or c in "'!?" or 0x2080 <= v <= 0x2089
            or 0x2090 <= v <= 0x209c or 0x1d62 <= v <= 0x1d6a or v == 0x2c7c)


CHAR_LIT = re.compile(r"""'(?:\\(?:[\\"'rnt]|x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4})|[^\\'\n])'""")
NUMBER = re.compile(r"0[xX][0-9a-fA-F_]+|0[bB][01_]+|0[oO][0-7_]+|[0-9][0-9_]*(?:\.[0-9][0-9_]*)?"
                    r"(?:[eE][+-]?[0-9]+)?")
RAW_STR = re.compile(r'r(#*)"')
# A comment opener directly after one of these could be the end of a longer symbol token
# (`<--` is `<-` then `-`), so a glued opener is refused rather than guessed.
GLUE_OK = set(" \t\r\n()[]{}⟨⟩,;")


def ordinary_name(name: str) -> bool:
    return bool(name) and id_first(name[0]) and all(id_rest(c) for c in name[1:])


def lex(text: str) -> tuple[str, list[tuple[int, str, str]]]:
    """Follow Lean's tokenizer far enough to find comments, literals and escaped names.
    Returns the text with comments and literal contents blanked (same length, line breaks
    kept) and the refusals (offset, token name, detail): it fails closed instead of guessing:
      * `string_brace`: a string literal holding `{` (in an interpolated string, whatever its
        prefix, `{` opens code that runs; a string is delimited as a plain one, and since a
        brace is refused before its closing quote, the two readings agree on every string
        that is accepted);
      * `docstring_brace`: a doc comment (`/--`, `/-!`) holding `{` (with `doc.verso`, roles
        in braces elaborate code);
      * `escaped_name`: `«…»` whose text is not an ordinary identifier;
      * `char_literal`: a `'` after white space that is not a well-formed character literal,
        or a `'` after a symbol that could start a character literal of a non-letter (Lean's
        token table decides whether `'` belongs to the symbol, e.g. `⁻¹'`);
      * `glued_comment`: `--` or `/-` directly after a symbol character;
      * `unterminated`: a string, raw string, comment or `«` without its end."""
    out: list[str] = []
    bad: list[tuple[int, str, str]] = []
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c.isspace():
            out.append(c)
            i += 1
        elif text.startswith("--", i) or text.startswith("/-", i):
            if i and text[i - 1] not in GLUE_OK and not id_rest(text[i - 1]) and text[i - 1] != "»":
                bad.append((i, "glued_comment", text[i - 1:i + 2]))
            if c == "-":
                k = text.find("\n", i)
                k = n if k < 0 else k
            else:
                k, depth = i + 2, 1
                while k < n and depth:
                    if text.startswith("/-", k):
                        depth, k = depth + 1, k + 2
                    elif text.startswith("-/", k):
                        depth, k = depth - 1, k + 2
                    else:
                        k += 1
                if depth:
                    bad.append((i, "unterminated", "block comment"))
                elif text[i + 2:i + 3] in ("-", "!") and "{" in text[i + 3:k - 2]:
                    bad.append((i + 3 + text[i + 3:k - 2].index("{"), "docstring_brace", "{"))
            out.append(_blank(text[i:k]))
            i = k
        elif c == '"':
            k, brace = i + 1, None
            while k < n and text[k] != '"':
                if text[k] == "\\":
                    k += 2
                    continue
                if text[k] == "{" and brace is None:
                    brace = k
                k += 1
            if k >= n:
                bad.append((i, "unterminated", "string"))
            if brace is not None:
                bad.append((brace, "string_brace", "{"))
            k = min(k + 1, n)
            out.append('"' + _blank(text[i + 1:k - 1]) + ('"' if k - 1 > i else ""))
            i = k
        elif c == "'":
            m = CHAR_LIT.match(text, i)
            if (i == 0 or text[i - 1].isspace()) and text[i + 1:i + 2] != "'":
                # at a token start Lean always reads a character literal here
                if not m:
                    bad.append((i, "char_literal", text[i:i + 4]))
                    out.append(c)
                    i += 1
                else:
                    out.append("'" + _blank(m.group(0)[1:-1]) + "'")
                    i = m.end()
            else:
                # after a symbol Lean's token table decides (`⁻¹'`, `''` are tokens of
                # Mathlib); both readings end at the same place only for a letter
                if m and not id_first(m.group(0)[1]):
                    bad.append((i, "char_literal", f"ambiguous {m.group(0)}"))
                out.append(c)
                i += 1
        elif c.isascii() and c.isdigit():
            m = NUMBER.match(text, i)
            out.append(m.group(0))
            i = m.end()
        elif c == "r" and (m := RAW_STR.match(text, i)):
            end = text.find('"' + m.group(1), m.end())
            if end < 0:
                bad.append((i, "unterminated", "raw string"))
            k = n if end < 0 else end + 1 + len(m.group(1))
            out.append(m.group(0) + _blank(text[m.end():k]))
            i = k
        elif id_first(c) or c == "«" or (c == "`" and i + 1 < n and (id_first(text[i + 1]) or text[i + 1] == "«")):
            k = i + 1 if c == "`" else i
            while True:                                   # identifier parts joined by `.`
                if k < n and text[k] == "«":
                    end = text.find("»", k + 1)
                    if end < 0:
                        bad.append((k, "unterminated", "«"))
                        end = n - 1
                    elif not ordinary_name(text[k + 1:end]):
                        bad.append((k, "escaped_name", text[k:end + 1][:40]))
                    k = end + 1
                elif k < n and id_first(text[k]):
                    k += 1
                    while k < n and id_rest(text[k]):
                        k += 1
                else:
                    break
                if k + 1 < n and text[k] == "." and (id_first(text[k + 1]) or text[k + 1] == "«"):
                    k += 1
                else:
                    break
            piece = text[i:k]
            out.append(piece if not any(x[1] in ("escaped_name", "unterminated") and i <= x[0] < k
                                        for x in bad) else _blank(piece))
            i = k
        else:
            out.append(c)
            i += 1
    return "".join(out), bad


def code_only(text: str) -> str:
    """The text with comments and the contents of literals blanked (see `lex`)."""
    return lex(text)[0]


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


def attribute_entries(s: str) -> list[str]:
    """The comma-separated entries of an attribute list (commas inside brackets excluded)."""
    entries, depth, cur = [], 0, []
    for c in s:
        depth += 1 if c in "([{⟨" else -1 if c in ")]}⟩" else 0
        if c == "," and depth <= 0:
            entries.append("".join(cur))
            cur = []
        else:
            cur.append(c)
    entries.append("".join(cur))
    return [e.strip() for e in entries if e.strip()]


ATTR_HEAD = re.compile(r"(?:(?:scoped|local)\s+)*-?\s*([^\W\d][\w.']*[!?]*)")


def attribute_problem(entry: str, plain: set[str]) -> str | None:
    """None if an attribute entry is a plain attribute with harmless arguments; else why not."""
    m = ATTR_HEAD.match(entry)
    if not m:
        return f"an attribute that is not a plain name: {entry[:40]!r}"
    if m.group(1) not in plain:
        return (f"`{m.group(1)}` is not on the list of plain attributes; if its handler runs no "
                "code at build time, add it to extra_attributes in guards.json")
    if w := re.search(ATTRIBUTE, entry[m.end():]):
        return f"`{w.group(0)}` in the arguments of `{m.group(1)}`"
    return None


def symlinks(changed: list[str]) -> list[str]:
    return sorted(p for p in changed if p and Path(p).is_symlink())


def git(*args: str) -> subprocess.CompletedProcess:
    """git with replace refs ignored: `git replace` in any worktree would otherwise change what
    the trusted commit names (its guard configuration, its frozen manifest, the diff)."""
    return subprocess.run(["git", "-c", "core.quotepath=off", *args], capture_output=True, text=True,
                          env={**os.environ, "GIT_NO_REPLACE_OBJECTS": "1"})


def at_base(base: str, path: str) -> str | None:
    p = git("show", f"{base}:./{path}")
    return p.stdout if p.returncode == 0 else None


def tokens_of(cfg: dict) -> dict[str, str]:
    plain = sorted(PLAIN_ATTRIBUTES | set(cfg.get("extra_attributes", [])))
    return {**TOKENS, "attribute": "@[…] / attribute […] naming an attribute not in ["
            + " ".join(plain) + "], or with arguments containing " + ATTRIBUTE,
            **cfg.get("extra_tokens", {})}


def scan(path: str, text: str, tokens: dict[str, str], cfg: dict, drafts: set[str]) -> list[str]:
    allowed = {t for glob, ts in cfg.get("allow", {}).items() if fnmatch.fnmatchcase(path, glob) for t in ts}
    if path in drafts:
        allowed.add("sorry")
    body, problems = lex(text)
    bad = [f"{path}:{text.count(chr(10), 0, pos) + 1}: forbidden token `{name}` ({detail})"
           for pos, name, detail in problems if name not in allowed or name not in ALLOWABLE]
    for name, rx in tokens.items():
        if name in allowed or name == "attribute":
            continue
        m = re.search(rx, body)
        if m:
            line = body.count("\n", 0, m.start()) + 1
            bad.append(f"{path}:{line}: forbidden token `{name}`")
    if "attribute" not in allowed:
        plain = PLAIN_ATTRIBUTES | set(cfg.get("extra_attributes", []))
        for lo, hi in attribute_spans(body):
            line = body.count("\n", 0, lo) + 1
            inner = body[lo:hi - 1] if body[hi - 1:hi] == "]" else body[lo:hi]
            if "«" in inner:
                bad.append(f"{path}:{line}: forbidden token `attribute` (an escaped name «…» in an attribute)")
                break
            why = next(filter(None, (attribute_problem(e, plain) for e in attribute_entries(inner))), None)
            if why:
                bad.append(f"{path}:{line}: forbidden token `attribute` ({why})")
                break
    return bad


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, allow_abbrev=False,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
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
        extra = cfg.get("extra_attributes", [])
        if not isinstance(extra, list) or not all(isinstance(x, str) for x in extra):
            raise ValueError("extra_attributes must be a list of attribute names")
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
