#!/usr/bin/env python3
"""Axiom scan of built modules, for the integrator's axiom_cmd and the nightly.

    axiom_check.py --root DIR (--trusted-base DIR | --trusted-rev COMMIT |
                   --production-root-is-trusted-base) [--allowed-axioms a,b]
                   [--toolchain DIR] MODULE [MODULE ...]

Every non-internal constant declared in the MODULEs must depend only on the allowed axioms
(default propext, Classical.choice, Quot.sound). A changed declaration is the only way a new
axiom can enter, so the integrator scans the changed modules (axiom_cmd
`["python3", "PATH/axiom_check.py", "--toolchain", "TOOLCHAIN", "--trusted-rev", "{base}",
"{modules}"]`, TOOLCHAIN the trusted toolchain directory, so that no toolchain is looked up
through git); the nightly
scans every module of the reviewed tree (`--production-root-is-trusted-base`).

What the scan is worth. It is sound only on a tree built by the trusted base's Lean with a
trusted Lake configuration, it trusts the `.olean` files it loads (whoever can write them can
forge them), and it requires that nothing writes to the tree or its dependency directories
while it runs (check a quiescent checkout; see stmt_check.py, Limits). It is the only gate
against `sorry`: the kernel replay accepts `sorryAx`, an axiom. For credit, only the scan on
the clean rebuild in a fresh clone (with the base's toolchain), next to its kernel replay,
counts, and always on the stated assumption that no packet code ran during the rebuild. Packet
code may run during the build (the static guard is a lint), with the rights of the user that
builds. Isolation (the nightly builds in a sandbox, its own user or container, no network, and
runs the replay and this scan only after every process of the build is gone, as another user
with read-only access to the build output, a private TMPDIR, and the checkers, toolchain and
results not writable by the build's user) keeps such code from rewriting this script, its
driver or its answer; it does not protect the `.olean` files the build wrote, which this scan
and the replay read and which such code can forge before the build ends (a fifth review passed
a theorem proved by `sorry` that way). Only per-module sandboxed compiles, each module's output
writable by nothing else, would remove the assumption; this repository does not provide them.
On a prover's or the integrator's tree the scan is fast feedback.

The trust checks of stmt_check.py come first, before any tool runs (exit 2 on a refusal): the
four Lake/elan files (`lakefile.lean`, `lakefile.toml`, `lake-manifest.json`,
`lean-toolchain`) must be regular files, byte-identical to the trusted base's, given as a checkout
(--trusted-base) or as a full commit id read with `git cat-file` in --root's repository
(--trusted-rev; the integrator passes its verified commit as `{base}`); every dependency
directory must be the base's own directory outside --root or (with --trusted-base) a
byte-identical copy with no FIFO, socket or device in it, and with --trusted-rev it must lie
outside --root; the driver must lie outside --root and have its recorded SHA-256. git runs
with replace refs ignored (GIT_NO_REPLACE_OBJECTS=1). Lake then runs in a private staged copy
of --root holding the compared bytes and the accepted dependency directories (with
--production-root-is-trusted-base, in --root itself). `lean` and `lake` are the base's, by absolute
path (--toolchain, else `lean --print-prefix` in the trusted base, or in a scratch directory
holding the commit's `lean-toolchain`); LEAN_* and LAKE_* are removed from the environment
and ELAN_TOOLCHAIN is set to that toolchain.

Then `lake -R build --no-build MODULE...` there: a stale or missing build is a tool error (an
`.olean` older than its source would be scanned instead of the source). Then the driver of
stmt_check.py (`StmtCheckDriver.lean`, same directory) loads the modules' environment with
`importModules` in a separate `lean --stdin --run` process (no syntax or initializer of the
checked modules runs; the verified driver source travels on its stdin, the spec as its
argument and the result on its stdout, no file), and axioms
come from Lean's `collectAxioms` on it. So a module cannot forge its answer from its own
code, unlike `#print axioms` in a file that imports it.

Output: `AXIOMS Module Name [extra axioms]` per offending constant, last line
`AXIOM_CHECK: PASS (n)` (n constants scanned) or `AXIOM_CHECK: FAIL (k)`. Exit 0, 1, or 2 on a
tool error (a refused configuration, stale or missing build, unknown module, two modules
that declare the same constant: the message names both and the constant). Every nonzero
exit is a failure for the caller, never a skip. Flags must be spelled in full.
"""
from __future__ import annotations

import argparse
import os
import shutil
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from stmt_check import DEFAULT_AXIOMS, Base, LeanSide, ToolError, prepare  # noqa: E402


def scan(side: LeanSide, work: Path, modules: list[str]) -> dict:
    stale = side.stale(modules)
    if stale:
        raise ToolError(stale)
    err, data = side.dump(work, [], modules, [], side.project_dirs, True, all_in_modules=True)
    if data is None:
        raise ToolError("the driver failed: " + err.strip()[-1500:])
    return data


def report(data: dict, allowed) -> tuple[list[str], int]:
    lines = []
    for name, module in sorted(data["declared"].items()):
        extra = sorted(set(data["axioms"].get(name, ["<missing>"])) - set(allowed))
        if extra:
            lines.append(f"AXIOMS {module} {name} {extra}")
    return lines, len(lines)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, allow_abbrev=False,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("modules", nargs="*")
    ap.add_argument("--root", default=".")
    trust = ap.add_mutually_exclusive_group()
    trust.add_argument("--trusted-base")
    trust.add_argument("--trusted-rev")
    trust.add_argument("--production-root-is-trusted-base", action="store_true")
    ap.add_argument("--allowed-axioms")
    ap.add_argument("--toolchain")
    ap.add_argument("--tmp-dir", default=os.environ.get("STMT_CHECK_TMP"))
    a = ap.parse_args(argv)
    if not a.modules:
        print("AXIOM_CHECK: PASS (0)")
        return 0
    allowed = a.allowed_axioms.split(",") if a.allowed_axioms is not None else DEFAULT_AXIOMS
    work = None
    try:
        root = Path(a.root).resolve()
        if a.trusted_base:
            base = Base(directory=Path(a.trusted_base).resolve())
        elif a.trusted_rev:
            base = Base(rev=a.trusted_rev, candidate=root)
        elif a.production_root_is_trusted_base:
            base = None
        else:
            raise ToolError("name the trusted base: --trusted-base DIR, --trusted-rev COMMIT, or "
                            "--production-root-is-trusted-base for a reviewed tree")
        work = Path(tempfile.mkdtemp(dir=a.tmp_dir))
        side, _ = prepare(root, base, a.toolchain, None, work)
        data = scan(side, work, a.modules)
    except (OSError, ValueError, ToolError) as e:
        print(f"axiom_check: {e}", file=sys.stderr)
        return 2
    finally:
        if work:
            shutil.rmtree(work, ignore_errors=True)
    lines, bad = report(data, allowed)
    print("\n".join(lines + [f"AXIOM_CHECK: {'FAIL' if bad else 'PASS'} ({bad or len(data['declared'])})"]))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
