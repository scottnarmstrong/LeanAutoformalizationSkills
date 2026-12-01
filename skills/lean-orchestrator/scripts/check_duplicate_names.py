#!/usr/bin/env python3
"""Reject two public declarations of the same full name in different files of the package.

Lean accepts such a pair until one file imports both modules; the failure then appears in an unrelated
landing.  The check is lexical: `namespace`/`end` nesting, then the name after the declaration keyword.
Private declarations are ignored.  Run it at submission time, after the branch was merged into the
candidate: two packets can each pass alone.

    check_duplicate_names.py --root PACKAGE [--library DIR ...]

Without --library every `.lean` file below the root is read (`.lake` and hidden directories excluded).
Exit 0 when no name is declared twice, 1 otherwise."""
import argparse, collections, pathlib, re, sys

MODS = r"\s*(?:@\[[^\]]*\]\s*)*(?:protected\s+|noncomputable\s+|public\s+|scoped\s+)*"
DECL = re.compile(MODS + r"(?:theorem|lemma|def|irreducible_def|abbrev|structure|class|inductive|opaque)\s+([^\s:({\[⦃]+)")
INST = re.compile(MODS + r"instance\s+(?:\(priority[^)]*\)\s*)?([^\s:({\[⦃]+)")   # named instances only
NS, END = re.compile(r"\s*namespace\s+(\S+)"), re.compile(r"\s*end\s+(\S+)\s*$")


def strip_comments(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1; i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1; i += 2
        elif depth:
            if text[i] == "\n": out.append("\n")
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i); i = len(text) if j < 0 else j
        else:
            out.append(text[i]); i += 1
    return "".join(out)


def declarations(text):
    stack = []
    for line in strip_comments(text).splitlines():
        if m := NS.match(line): stack.append(m.group(1)); continue
        if (m := END.match(line)) and stack and stack[-1] == m.group(1): stack.pop(); continue
        if (m := DECL.match(line) or INST.match(line)) and m.group(1) != "where":
            name = m.group(1)
            yield name[7:] if name.startswith("_root_.") else ".".join(stack + [name])


def duplicates(files):
    seen = collections.defaultdict(set)
    for path, text in files:
        for name in declarations(text): seen[name].add(path)
    return {n: sorted(p) for n, p in seen.items() if len(p) > 1}


def lean_files(root, libraries):
    bases = [root / lib for lib in libraries] or [root]
    for base in bases:
        for p in sorted(base.rglob("*.lean")):
            rel = p.relative_to(root)
            if not any(part.startswith(".") for part in rel.parts):
                yield str(rel), p.read_text(encoding="utf-8")


def main(argv=None):
    ap = argparse.ArgumentParser(allow_abbrev=False, description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--root", required=True)
    ap.add_argument("--library", action="append", default=[], help="library directory below the root")
    args = ap.parse_args(argv)
    files = list(lean_files(pathlib.Path(args.root), args.library))
    bad = duplicates(files)
    for name, paths in sorted(bad.items()): print(f"duplicate declaration {name}: {', '.join(paths)}")
    print("check_duplicate_names: " + ("FAILED" if bad else f"PASSED ({len(files)} files)"))
    return 1 if bad else 0

if __name__ == "__main__":
    sys.exit(main())
