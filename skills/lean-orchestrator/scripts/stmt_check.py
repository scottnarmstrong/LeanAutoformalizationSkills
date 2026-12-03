#!/usr/bin/env python3
"""Compare the statements of a draft file with the proved theorems of the same names.

    stmt_check.py --root CANDIDATE --draft-root TRUSTED_BASE [options] DRAFT.lean MODULE [MODULE ...]

DRAFT.lean holds statements with `by sorry` bodies, kept outside the package (it is not a
`module`). Each theorem of the draft is looked up, by its full name, in the built MODULEs of
the package at --root (the candidate: a prover's or the integrator's tree).

What this check is worth. It is sound only on a candidate built by the trusted base's Lean
with a trusted Lake configuration, it trusts the `.olean` files it loads, and it requires that
nothing writes to the candidate or its dependency directories while it runs (see Limits).
Credit rests on the clean rebuild in a fresh clone with the base's toolchain, its kernel replay
and its axiom scan (the only gate against `sorry`: the kernel accepts `sorryAx`), and always on
the assumption that no packet code ran during that rebuild: the replay and the scan read the
`.olean` files the build wrote, which such code can forge, and isolating them from the build
protects the checkers, not the build output (see Limits). This check is fast feedback that a
statement was not changed, not evidence for credit.

Trust. Compiling the draft runs the code of every module the draft imports: their
initializers, macros, elaborators and notation. That package must be trusted, so the draft is
elaborated in --draft-root, a checkout of the trusted base revision, built. --draft-root is
required, and it must be a different package from --root, with no build directory of --root
on its search path. Only when the production package is itself the trusted base (a reviewed
commit, nothing unreviewed in the tree) may it be named with
--production-root-is-trusted-base instead; this flag is not accepted from a --config file
and must be spelled out in full (no abbreviation is accepted).

How it runs:

  0. Before any tool runs for --root (the candidate), and refusing (exit 2) otherwise:
     * `lakefile.lean`, `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` of --root
       are regular files (not a symbolic link, FIFO, socket, device or directory), each read
       once through one descriptor, and byte-identical to those of --draft-root; a file
       present on one side only differs, and the manifest must exist;
     * every dependency directory (each package of the manifest, path or git, and every
       directory under its packagesDir) is the trusted base's own directory outside --root,
       or a byte-identical copy of it, every entry a regular file, a directory or a symbolic
       link on both sides (a FIFO, socket or device anywhere in it is a difference and is
       never opened); all that differ are listed;
     * the driver lies outside --root and has the SHA-256 recorded in this script (checked
       again before each run; the verified bytes go to `lean --stdin`, no copy is written).
     `lean` and `lake` are the trusted base's, by absolute path: the toolchain directory of
     --toolchain (config `toolchain`), else the one `lean --print-prefix` reports in
     --draft-root. elan never looks up a toolchain in --root. Every tool runs with LEAN_*
     and LAKE_* removed from the environment, ELAN_TOOLCHAIN set to that directory and its
     bin/ first on PATH.
     Lake then runs in a private staged copy of --root (`stage`), never in --root: the four
     files written from the bytes that were compared, the dependency directories linked to
     the accepted ones (the base's own when --root holds a copy), `.lake/build` and the
     sources linked to --root's. So the Lake code that runs is the base's configuration and
     the base's dependencies, elaborated afresh (`lake -R`, and no `.lake/lakefile.olean` of
     --root is in the copy), whatever is written into --root after the comparison. The
     search path that `lake env` reports may contain only --root's build, the toolchain and
     the accepted dependency directories.
  1. `lake build --no-build MODULE...` in the staged copy: a stale or missing build is
     MODULE_ERRORS (an `.olean` older than its source would be checked instead of the
     source).
  2. The draft is compiled to a transient `.olean` in a fresh directory with the base's
     `lean` and the search path of --draft-root. Only its error lines are read.
  3. The driver `StmtCheckDriver.lean` (next to this script; it imports only `Lean`) is
     elaborated by its own `lean --stdin --run`, with no project module on the search path. At run
     time it loads each side's environment with `importModules`: no project syntax is
     parsed, no initializer of the loaded modules runs, environment extensions are not
     loaded. Its spec is its command-line argument and its JSON result comes back on standard
     output, a pipe opened by this script before any module is loaded; no driver, spec or
     result file exists, so nothing else can read or rewrite them. Its working directory is
     a separate private temporary directory, never shown to the draft compile. Axioms come
     from Lean's own `collectAxioms` on that environment, which walks every body (no axiom
     list stored in an `.olean` is used).
  4. Comparison. For each theorem: kind, universe parameters and canonical type; then, for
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
  5. The axioms of every production theorem must stay within the allowed axioms.

Limits. The check trusts the `.olean` files it loads (they are up to date with their sources,
step 1, but whoever can write them can forge them, and code that ran during the build that wrote
them can have rewritten them before the build ended, leaving Lake's `.hash` files as they were;
both sides of the comparison then load the forged files). Running the check as another user or
in a sandbox after the build protects the check and its answer, not its input; only compiling
each module in its own sandbox whose output nothing else can write (per-module sandboxed
compiles) would, and this repository does not provide it. It trusts the toolchain directory, the
trusted base checkout, the shared dependency directories and this script with its driver:
install them where no prover can write (the hash protects the driver against a dependency that
patches it, not against a patched copy of this script). It reads --root's sources and build, and
the dependency directories it compares, while it runs, so it requires that nothing writes to the
candidate or its dependencies during the check: no process of the prover alive, so check in a
quiescent checkout (a fresh checkout of the packet's tip, or a worktree whose job has ended and
every process of it is gone), never in a tree a running prover writes (its worktree, or the
shared prover tree). A process
that writes there during the check cannot make Lake run its code (Lake reads only the staged
copy and the accepted directories, the base's own for a compared copy), but it can change the
`.olean` files and sources read from --root, and a dependency tree while it is being compared. A
process of the same user can also rewrite this script, the driver or the toolchain. Lake must
find every dependency at a path inside the package (a path dependency whose directory is outside
it by its own path, `../dep`, cannot be staged and is refused). Comparing a copied dependency
tree reads all of it; share dependency directories (a symbolic link to one directory) to keep
that cheap. A MATCH says nothing about the proof beyond its axioms.

Output, one line per theorem: MATCH, DIFFERENT (with the first difference), NOT_PROVED,
NO_STATEMENT, AXIOMS, AXIOMS_MISSING; DRAFT_ERRORS or MODULE_ERRORS for the whole run; last
line `STMT_CHECK: PASS (n)` or `STMT_CHECK: FAIL (k)`. Exit 0 pass, 1 fail, 2 usage or tool
error.

Options (a --config JSON file may set the same keys: toolchain, allowed_axioms, tmp_dir,
root, draft_root, project_dirs; command-line values win; flags must be spelled in full):
  --root DIR            Lean package of the production modules (default: current directory)
  --draft-root DIR      the trusted base package in which the draft is elaborated (required)
  --production-root-is-trusted-base
                        elaborate the draft in --root itself; only for a reviewed tree
  --project-dir DIR     an `.olean` directory whose constants are compared by content
                        (repeatable; default: ROOT/.lake/build/lib/lean of each side)
  --only a,b / --skip a,b   select theorems by full or short name
  --allowed-axioms a,b  default propext,Classical.choice,Quot.sound
  --toolchain DIR       the trusted toolchain directory (bin/lean, bin/lake); default: the
                        one `lean --print-prefix` reports in --draft-root
  --tmp-dir DIR         where the transient files go (default: system temp)

Needs the modules built (`lake build MODULE...`) in both packages, by the base's toolchain;
builds nothing.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import secrets
import shutil
import stat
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


CLASH = re.compile(r"import (\S+) failed, environment already contains '([^']+)' from (\S+)")


def clash(stderr: str) -> str | None:
    """Lean's error for two imported modules that declare the same constant, restated."""
    m = CLASH.search(stderr)
    return (f"modules {m.group(3)} and {m.group(1)} both declare {m.group(2)}; they cannot be "
            f"imported together" if m else None)


CONFIG_FILES = ("lakefile.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain")


def inside(path, top) -> bool:
    """Whether the real path of `path` is `top` or lies under it (real path too)."""
    a, b = os.path.realpath(path), os.path.realpath(top)
    return a == b or a.startswith(b.rstrip(os.sep) + os.sep)


class Base:
    """The trusted reference for the Lake configuration: a directory (a checkout of the
    trusted base) or, for axiom_check only, a full commit id read with `git show` in the
    candidate's repository (a branch name could be moved; a commit id is read with replace
    refs ignored, GIT_NO_REPLACE_OBJECTS=1, since a prover's worktree can write
    `refs/replace/`)."""

    def __init__(self, directory: Path | None = None, rev: str | None = None,
                 candidate: Path | None = None):
        self.dir, self.rev, self.prefix = directory, rev, ""
        if rev is not None:
            if not re.fullmatch(r"[0-9a-f]{40}|[0-9a-f]{64}", rev):
                raise ToolError(f"--trusted-rev must be a full commit id, not {rev!r}")
            p = subprocess.run(["git", "-C", str(candidate), "rev-parse", "--show-prefix"],
                               capture_output=True, text=True, env=git_env())
            if p.returncode:
                raise ToolError(f"{candidate} is not in a git repository: {p.stderr.strip()}")
            self.prefix, self.git_dir = p.stdout.strip(), candidate

    def read(self, name: str) -> bytes | None:
        if self.dir is not None:
            try:
                return read_regular(self.dir / name)
            except NotRegular:
                raise ToolError(f"{self.dir / name} of the trusted base is not a regular file")
        p = subprocess.run(["git", "-C", str(self.git_dir), "cat-file", "blob",
                            f"{self.rev}:{self.prefix}{name}"], capture_output=True, env=git_env())
        return p.stdout if p.returncode == 0 else None


def git_env() -> dict:
    """git without the user's or the repository's hooks and helpers that could run code, and
    without replace refs (`git replace` would make a commit id name other contents)."""
    return {**{k: v for k, v in os.environ.items() if not k.startswith("GIT_")},
            "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull,
            "GIT_NO_REPLACE_OBJECTS": "1"}


class NotRegular(Exception):
    pass


def read_regular(path) -> bytes | None:
    """The bytes of the regular file at `path`; None if nothing is there. Anything else (a
    symbolic link, a directory, a FIFO, a socket, a device) raises NotRegular, and is never
    opened for reading. The file is opened once, without following a link and without
    blocking, and checked again through that descriptor, so what is read is what was checked."""
    try:
        mode = os.lstat(path).st_mode
    except FileNotFoundError:
        return None
    if not stat.S_ISREG(mode):
        raise NotRegular(str(path))
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_NOCTTY)
    except FileNotFoundError:
        return None
    except OSError:
        raise NotRegular(str(path))
    try:
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            raise NotRegular(str(path))
        chunks = []
        while block := os.read(fd, 1 << 20):
            chunks.append(block)
        return b"".join(chunks)
    finally:
        os.close(fd)


def check_config(root: Path, base: Base) -> dict[str, bytes | None]:
    """Before any tool runs: the four files that Lake and elan read are regular files,
    byte-identical to the trusted base's (a file missing on one side differs; the manifest
    must exist). Each is read once (`read_regular`); returns those bytes, which are what Lake
    is given (`stage`), never the candidate's files themselves."""
    bad, files = [], {}
    for name in CONFIG_FILES:
        try:
            mine = read_regular(root / name)
        except NotRegular:
            bad.append(f"{name} (not a regular file in the candidate)")
            continue
        theirs = files[name] = base.read(name)
        if mine != theirs:
            bad.append(f"{name} (" + ("missing in the candidate" if mine is None else
                                      "absent from the trusted base" if theirs is None
                                      else "differs") + ")")
    if not bad and base.read("lake-manifest.json") is None:
        bad.append("lake-manifest.json (missing on both sides; lake would resolve the requires)")
    if bad:
        raise ToolError("the candidate's Lake configuration is not the trusted base's; nothing "
                        "was run: " + ", ".join(bad))
    return files


def dependency_dirs(root: Path, manifest: bytes) -> list[str]:
    """Package-relative directories of every package of the manifest (path and git
    dependencies, inherited ones included) and every directory under packagesDir."""
    try:
        m = json.loads(manifest)
        pkgs_dir = m.get("packagesDir") or ".lake/packages"
        dirs = [p["dir"] if p.get("type") == "path" else os.path.join(pkgs_dir, p["name"])
                for p in m.get("packages", [])]
    except (ValueError, KeyError, TypeError, AttributeError) as e:
        raise ToolError(f"lake-manifest.json is malformed: {e!r}")
    top = root / pkgs_dir
    if top.is_dir():
        dirs += [os.path.join(pkgs_dir, d.name) for d in sorted(top.iterdir())]
    return list(dict.fromkeys(os.path.normpath(d) for d in dirs))


def tree_difference(a: str, b: str) -> str | None:
    """None if the two directory trees are byte-identical (names, file contents, symbolic
    link targets); else the first difference. Every entry must be a regular file, a directory
    or a symbolic link, on both sides: a FIFO, a socket or a device is a difference (its
    contents could be anything when it is read), and is never opened."""
    if os.path.isdir(a) != os.path.isdir(b):
        return "present on one side only"
    for da, subdirs, files in os.walk(a):
        rel = os.path.relpath(da, a)
        db = os.path.join(b, rel)
        rel = "" if rel == "." else rel
        try:
            ea, eb = sorted(os.listdir(da)), sorted(os.listdir(db))
        except OSError as e:
            return f"{rel or '.'}: {e}"
        if ea != eb:
            return f"{rel or '.'}: entries {sorted(set(ea) ^ set(eb))[:5]}"
        for name in ea:
            pa, pb = os.path.join(da, name), os.path.join(db, name)
            try:
                ma, mb = os.lstat(pa).st_mode, os.lstat(pb).st_mode
            except OSError as e:
                return f"{os.path.join(rel, name)}: {e}"
            if not all(stat.S_ISREG(m) or stat.S_ISDIR(m) or stat.S_ISLNK(m) for m in (ma, mb)):
                return (f"{os.path.join(rel, name)}: not a regular file, directory or symbolic "
                        "link (a FIFO, socket or device)")
            if stat.S_ISLNK(ma) or stat.S_ISLNK(mb):
                if not (stat.S_ISLNK(ma) and stat.S_ISLNK(mb)
                        and os.path.realpath(pa) == os.path.realpath(pb)):
                    return f"{os.path.join(rel, name)}: symbolic link"
            elif stat.S_ISDIR(ma) != stat.S_ISDIR(mb):
                return f"{os.path.join(rel, name)}: file on one side, directory on the other"
            elif stat.S_ISREG(ma):
                if os.path.getsize(pa) != os.path.getsize(pb) or not same_bytes(pa, pb):
                    return f"{os.path.join(rel, name)}: contents"
        subdirs[:] = [d for d in subdirs if not os.path.islink(os.path.join(da, d))]
    return None


def same_bytes(a: str, b: str) -> bool:
    """Both are regular files (checked on the open descriptors) with the same bytes."""
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_NOCTTY
    try:
        fa = os.open(a, flags)
    except OSError:
        return False
    try:
        fb = os.open(b, flags)
    except OSError:
        os.close(fa)
        return False
    try:
        if not (stat.S_ISREG(os.fstat(fa).st_mode) and stat.S_ISREG(os.fstat(fb).st_mode)):
            return False
        while True:
            x, y = os.read(fa, 1 << 20), os.read(fb, 1 << 20)
            if x != y:
                return False
            if not x:
                return True
    finally:
        os.close(fa)
        os.close(fb)


def check_dependencies(root: Path, base: Base, manifest: bytes) -> dict[str, str]:
    """Every dependency directory of the candidate must be the trusted base's: the same real
    directory, or (with a base directory) a byte-identical tree. With a commit id as base,
    a dependency directory must lie outside the candidate. Refuses with the full list;
    returns, for each package-relative directory, the real directory that Lake is given
    (`stage`): the base's own directory when the candidate holds a copy, so that a later
    change of the copy is never read."""
    bad, ok = [], {}
    for rel in dependency_dirs(root, manifest):
        if os.path.isabs(rel) or rel == ".." or rel.startswith(".." + os.sep):
            bad.append(f"{rel} (outside the package by its own path; it cannot be staged)")
            continue
        mine = os.path.realpath(root / rel)
        if not os.path.isdir(mine):
            bad.append(f"{rel} (missing in the candidate; lake would fetch it)")
            continue
        if base.dir is None:
            if inside(mine, root):
                bad.append(f"{rel} (inside the candidate; no base directory to compare with)")
            else:
                ok[rel] = mine
            continue
        theirs = os.path.realpath(base.dir / rel)
        if inside(theirs, root):
            bad.append(f"{rel} (the trusted base's own directory lies inside the candidate)")
            continue
        if mine == theirs:
            ok[rel] = mine
            continue
        why = tree_difference(mine, theirs)
        if why:
            bad.append(f"{rel} ({why})")
        else:
            ok[rel] = theirs
    if bad:
        raise ToolError("dependency directories of the candidate differ from the trusted base's; "
                        "nothing was run: " + "; ".join(bad))
    return ok


DRIVER_SHA256 = "106061a888333b4213205d12dccd46eb7aa8ccbd671243c3d0b6883c8fe8b850"


def driver_source(candidates: list[Path]) -> bytes:
    """The driver's text, after checking that it lies outside every candidate tree and has
    the SHA-256 recorded in this script. Called before each run; the verified bytes are what
    runs (given to `lean --stdin`; no copy is written), so nothing can change them between
    the check and the use."""
    for c in candidates:
        if inside(DRIVER, c):
            raise ToolError(f"{DRIVER.name} lies inside the candidate {c}; install the checker "
                            "outside every tree that is checked")
    try:
        data = read_regular(DRIVER)
    except NotRegular:
        data = None
    if data is None:
        raise ToolError(f"missing {DRIVER.name} next to this script (or not a regular file)")
    if hashlib.sha256(data).hexdigest() != DRIVER_SHA256:
        raise ToolError(f"{DRIVER} does not have the recorded SHA-256; it was modified")
    return data


def stage(root: Path, files: dict[str, bytes | None], deps: dict[str, str], scratch: Path) -> Path:
    """A private copy of the package for Lake, in `scratch/workspace`: the four files are
    written from the bytes that were compared (`check_config`), read-only; every dependency
    directory is a link to the directory that was accepted (`check_dependencies`: the base's
    own when the candidate holds a copy); `.lake/build` is a link to the candidate's build;
    every other entry of --root (its sources) is a link to the candidate's. So Lake elaborates
    only the base's configuration files and the accepted dependencies, whatever is written into
    --root after the comparison; nothing of the candidate's `.lake/` other than its build is
    seen (no cached `lakefile.olean`). The sources and the build are still read from --root:
    they must not change during the check (see Limits)."""
    work = scratch / "workspace"
    work.mkdir(mode=0o700)
    for name, data in files.items():
        if data is not None:
            (work / name).write_bytes(data)
            (work / name).chmod(0o400)
    for rel, target in deps.items():
        link = work / rel
        link.parent.mkdir(parents=True, exist_ok=True)
        link.symlink_to(target, target_is_directory=True)
    (work / ".lake").mkdir(exist_ok=True)
    if os.path.isdir(root / ".lake" / "build"):
        (work / ".lake" / "build").symlink_to(os.path.realpath(root / ".lake" / "build"),
                                              target_is_directory=True)
    taken = set(CONFIG_FILES) | {".lake"} | set(deps)

    def mirror(rel: str) -> None:
        for name in sorted(os.listdir(root / rel)):
            r = os.path.normpath(os.path.join(rel, name))
            if r in taken:
                continue
            if any(t.startswith(r + os.sep) for t in taken):
                (work / r).mkdir(exist_ok=True)
                mirror(r)
            else:
                (work / r).symlink_to(root / r)
    mirror(".")
    return work


class Toolchain:
    """The trusted base's `lean` and `lake`, by absolute path. From --toolchain (a toolchain
    directory with bin/lean and bin/lake), else from `lean --print-prefix` run in the trusted
    base (elan resolves there, never in a candidate). Every tool runs with LEAN_* and LAKE_*
    removed from the environment, ELAN_TOOLCHAIN set to this directory and its bin/ first on
    PATH."""

    def __init__(self, configured: str | None, base: Base, scratch: Path):
        if configured:
            prefix = Path(configured).expanduser().resolve()
            if prefix.name == "bin" and (prefix / "lean").is_file():
                prefix = prefix.parent
        else:
            cwd = base.dir
            if cwd is None:
                cwd = scratch / "toolchain-lookup"
                cwd.mkdir()
                tc = base.read("lean-toolchain")
                if tc is not None:
                    (cwd / "lean-toolchain").write_bytes(tc)
            env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN", "LAKE"))}
            try:
                p = subprocess.run(["lean", "--print-prefix"], cwd=cwd, env=env,
                                   capture_output=True, text=True, errors="replace")
            except OSError as e:
                raise ToolError(f"cannot run lean in the trusted base: {e}")
            if p.returncode or not p.stdout.strip():
                raise ToolError(f"`lean --print-prefix` failed in the trusted base: {p.stderr.strip()[-300:]}")
            prefix = Path(p.stdout.strip()).resolve()
        self.prefix = prefix
        self.lean, self.lake = str(prefix / "bin" / "lean"), str(prefix / "bin" / "lake")
        if not (os.path.isfile(self.lean) and os.path.isfile(self.lake)):
            raise ToolError(f"{prefix} is not a Lean toolchain (bin/lean, bin/lake)")
        if (prefix / "bin" / "elan").exists():
            raise ToolError(f"{prefix} is elan's directory, not a toolchain; its lean would look "
                            "up a toolchain in the working directory")

    def env(self, **extra: str) -> dict:
        env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN", "LAKE"))}
        env.update(ELAN_TOOLCHAIN=str(self.prefix),
                   PATH=str(self.prefix / "bin") + os.pathsep + os.environ.get("PATH", ""), **extra)
        return env


class LeanSide:
    """Search path of one Lean package, from `lake -R env` (the trusted base's lake, its
    configuration elaborated afresh, no cached `.lake/lakefile.olean` used), run in `cwd`:
    the staged copy of a candidate (`stage`), or the trusted base itself. Entries of the
    search path are real paths."""

    def __init__(self, root: Path, tc: Toolchain, project_dirs: list[str] | None,
                 trusted_drivers: list[Path], cwd: Path | None = None):
        self.root, self.tc, self.candidates = root, tc, trusted_drivers
        self.cwd = cwd or root
        p = self.lake("env")
        if p.returncode:
            raise ToolError(f"`lake env` failed in {root}: {p.stderr.strip()[-300:]}")
        env = dict(line.split("=", 1) for line in p.stdout.splitlines() if "=" in line)
        self.lean, self.sysroot = tc.lean, str(tc.prefix)
        self.path = [os.path.realpath(x) for x in env.get("LEAN_PATH", "").split(os.pathsep) if x]
        dirs = project_dirs or [str(root / ".lake" / "build" / "lib" / "lean")]
        self.project_dirs = [os.path.realpath(x) for x in dirs]

    def lake(self, *args: str) -> subprocess.CompletedProcess:
        try:
            return subprocess.run([self.tc.lake, "-R", *args], cwd=self.cwd, env=self.tc.env(),
                                  capture_output=True, text=True, errors="replace")
        except OSError as e:
            raise ToolError(f"cannot run {self.tc.lake}: {e}")

    def check_path(self, accepted: list[str]) -> None:
        """Every entry of the search path is this package's build, the toolchain's library or
        the build of an accepted dependency directory."""
        allowed = [str(self.root / ".lake" / "build"), str(self.tc.prefix),
                   str(self.tc.prefix / "lib" / "lean"), *accepted]
        bad = [x for x in self.path if not any(inside(x, a) for a in allowed)]
        if bad:
            raise ToolError(f"`lake env` in {self.root} puts unchecked directories on the search "
                            f"path: {bad[:5]}")

    def stale(self, modules: list[str]) -> str | None:
        """None if `lake build --no-build MODULE...` says the build is up to date; else why not."""
        p = self.lake("build", "--no-build", *modules)
        if p.returncode == 0:
            return None
        return (f"stale build: `lake build --no-build` exit {p.returncode} in {self.root}: "
                + " ".join((p.stdout + p.stderr).split())[-300:])

    def dump(self, cwd: Path, extra_path: list[str], imports: list[str], names: list[str],
             project_dirs: list[str], axioms: bool, all_in_modules: bool = False
             ) -> tuple[str, dict | None]:
        """Run the driver: its verified source on stdin, the spec as its argument, the result
        from its stdout (no file)."""
        spec = json.dumps({
            "sysroot": self.sysroot, "searchPath": self.path + extra_path, "imports": imports,
            "names": names, "projectDirs": project_dirs, "axioms": axioms,
            "allInModules": all_in_modules})
        source = driver_source(self.candidates)
        p = subprocess.run([self.lean, "--stdin", "--run", DRIVER.name, spec], cwd=cwd,
                           env=self.tc.env(), input=source, capture_output=True)
        p = subprocess.CompletedProcess(p.args, p.returncode, p.stdout.decode("utf-8", "replace"),
                                        p.stderr.decode("utf-8", "replace"))
        try:
            data = json.loads(p.stdout)
        except ValueError:
            data = None
        if p.returncode or not isinstance(data, dict) or data.get("complete") is not True:
            return clash(p.stderr) or p.stderr[-2000:] or f"driver exit {p.returncode}", None
        return "", data


def prepare(root: Path, base: Base | None, toolchain: str | None, project_dirs, scratch: Path
            ) -> tuple[LeanSide, LeanSide]:
    """The trust checks, in order, then the two sides (candidate, base). `base` None means
    --root is itself the trusted base (Lake runs there). Otherwise no tool runs before the
    candidate's Lake configuration and dependency directories are shown to be the trusted
    base's, and then Lake runs in a private staged copy (`stage`) holding the compared bytes
    and the accepted dependency directories, never the candidate's files themselves."""
    if base is None:
        trusted = Base(directory=root)
        tc = Toolchain(toolchain, trusted, scratch)
        driver_source([])
        side = LeanSide(root, tc, project_dirs, [])
        return side, side
    if base.dir is not None and os.path.realpath(base.dir) == os.path.realpath(root):
        raise ToolError("the trusted base is the production package; name a built checkout of "
                        "the trusted base (or pass --production-root-is-trusted-base for a "
                        "reviewed tree)")
    files = check_config(root, base)
    accepted = check_dependencies(root, base, files["lake-manifest.json"])
    driver_source([root])
    tc = Toolchain(toolchain, base, scratch)
    draft = LeanSide(base.dir, tc, project_dirs, [root]) if base.dir is not None else None
    prod = LeanSide(root, tc, project_dirs, [root], cwd=stage(root, files, accepted, scratch))
    prod.check_path(list(accepted.values()))
    if draft is not None:
        trust_paths(prod, draft)
    return prod, draft


class Backend:
    """Two unrelated temporary directories with random names: `work` holds the draft and its
    `.olean` (the draft compile sees it); `private` is only the driver's working directory."""

    def __init__(self, prod: LeanSide, draft: LeanSide, private: Path, tmp_dir: str | None):
        self.p, self.d = prod, draft
        self.work = Path(tempfile.mkdtemp(dir=tmp_dir))
        self.private = private

    def close(self):
        shutil.rmtree(self.work, ignore_errors=True)

    def draft(self, text: str, names: list[str]):
        mod = "StmtCheckDraft" + secrets.token_hex(8)
        src = self.work / (mod + ".lean")
        src.write_text(text, encoding="utf-8")
        env = self.d.tc.env(LEAN_PATH=os.pathsep.join(self.d.path))
        p = subprocess.run([self.d.lean, "-R", str(self.work), "-o", str(self.work / (mod + ".olean")),
                            str(src)], cwd=self.d.root, env=env, capture_output=True, text=True,
                           errors="replace")
        out = p.stdout + p.stderr
        if p.returncode or errors_of(out):
            return out or f"lean exit {p.returncode}", mod, None
        err, data = self.d.dump(self.private, [str(self.work)], [mod], names,
                                self.d.project_dirs + [os.path.realpath(self.work)], False)
        return out + err, mod, data

    def prod(self, modules: list[str], names: list[str]):
        stale = self.p.stale(modules)
        if stale:
            return stale, None
        return self.p.dump(self.private, [], modules, names, self.p.project_dirs, True)


def trust_paths(prod: LeanSide, draft: LeanSide) -> None:
    """The draft compile must not see the production build."""
    build = {os.path.realpath(x) for x in prod.project_dirs}
    build.add(os.path.realpath(prod.root / ".lake" / "build" / "lib" / "lean"))
    shared = sorted(build & {os.path.realpath(x) for x in draft.path})
    if shared:
        raise ToolError(f"the draft package's search path contains the production build {shared[0]}")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, allow_abbrev=False,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("draft")
    ap.add_argument("modules", nargs="+")
    ap.add_argument("--config")
    ap.add_argument("--root")
    ap.add_argument("--draft-root")
    ap.add_argument("--production-root-is-trusted-base", action="store_true")
    ap.add_argument("--project-dir", action="append")
    ap.add_argument("--only", default="")
    ap.add_argument("--skip", default="")
    ap.add_argument("--allowed-axioms")
    ap.add_argument("--toolchain")
    ap.add_argument("--tmp-dir")
    a = ap.parse_args(argv)
    backend = private = None
    try:
        cfg = json.loads(Path(a.config).read_text(encoding="utf-8")) if a.config else {}
        unknown = set(cfg) - {"toolchain", "allowed_axioms", "tmp_dir", "root", "draft_root",
                              "project_dirs"}
        if unknown:
            raise ToolError(f"unknown config keys {sorted(unknown)}")
        toolchain = a.toolchain or cfg.get("toolchain")
        allowed = (a.allowed_axioms.split(",") if a.allowed_axioms is not None
                   else cfg.get("allowed_axioms", list(DEFAULT_AXIOMS)))
        root = Path(a.root or cfg.get("root") or ".").resolve()
        given = a.draft_root or cfg.get("draft_root")
        if a.production_root_is_trusted_base:
            if given and Path(given).resolve() != root:
                raise ToolError("--production-root-is-trusted-base and a different --draft-root")
            base = None
        elif not given:
            raise ToolError("--draft-root (a built checkout of the trusted base) is required; the "
                            "draft compile runs the code of the modules it imports")
        else:
            base = Base(directory=Path(given).resolve())
        project_dirs = a.project_dir or cfg.get("project_dirs")
        tmp_dir = a.tmp_dir or cfg.get("tmp_dir") or os.environ.get("STMT_CHECK_TMP") or None
        text = Path(a.draft).read_text(encoding="utf-8")
        names = select(theorem_names(text), set(filter(None, a.only.split(","))),
                       set(filter(None, a.skip.split(","))))
        if not names:
            raise ToolError("no theorems selected in the draft")
        private = Path(tempfile.mkdtemp(dir=tmp_dir))
        prod, draft = prepare(root, base, toolchain, project_dirs, private)
        backend = Backend(prod, draft, private, tmp_dir)
        lines, bad = check(text, a.modules, names, backend, allowed)
    except (OSError, ValueError, ToolError) as e:
        print(f"stmt_check: {e}", file=sys.stderr)
        return 2
    finally:
        if backend:
            backend.close()
        if private:
            shutil.rmtree(private, ignore_errors=True)
    print("\n".join(lines))
    print(f"STMT_CHECK: {'FAIL' if bad else 'PASS'} ({bad if bad else len(names)})")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
