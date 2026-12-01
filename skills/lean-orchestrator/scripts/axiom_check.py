#!/usr/bin/env python3
"""Axiom scan of built modules, for the integrator's axiom_cmd and the nightly.

    axiom_check.py [--root DIR] [--allowed-axioms a,b] [--lake CMD] MODULE [MODULE ...]

Every non-internal constant declared in the MODULEs must depend only on the allowed axioms
(default propext, Classical.choice, Quot.sound). A changed declaration is the only way a new
axiom can enter, so the integrator scans the changed modules (axiom_cmd
`["python3", "PATH/axiom_check.py", "{modules}"]`); the nightly scans every module.

First `lake build --no-build MODULE...`: a stale or missing build is a tool error (an
`.olean` older than its source would be scanned instead of the source). Then the driver of
stmt_check.py (`StmtCheckDriver.lean`, same directory) loads the modules' environment with
`importModules` in a separate `lean --run` process (no syntax or initializer of the checked
modules runs; spec and result travel on the driver's stdin and stdout, no file), and axioms
come from Lean's `collectAxioms` on it. So a module cannot forge its answer from its own
code, unlike `#print axioms` in a file that imports it. The scan trusts the `.olean` files it
loads: whoever can write them can forge them, so only the clean rebuild in a fresh clone and
its kernel replay are evidence for credit. `lake` runs in --root, so a `lakefile.lean` there
must be a protected file.

Output: `AXIOMS Module Name [extra axioms]` per offending constant, last line
`AXIOM_CHECK: PASS (n)` (n constants scanned) or `AXIOM_CHECK: FAIL (k)`. Exit 0, 1, or 2 on a
tool error (stale or missing build, unknown module, two modules that declare the same
constant: the message names both and the constant). Every nonzero exit is a failure for the
caller, never a skip.
"""
from __future__ import annotations

import argparse
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from stmt_check import DEFAULT_AXIOMS, DRIVER, LeanSide, ToolError  # noqa: E402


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
    import shutil
    import tempfile
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("modules", nargs="*")
    ap.add_argument("--root", default=".")
    ap.add_argument("--allowed-axioms")
    ap.add_argument("--lake", default="lake")
    ap.add_argument("--tmp-dir", default=os.environ.get("STMT_CHECK_TMP"))
    a = ap.parse_args(argv)
    if not a.modules:
        print("AXIOM_CHECK: PASS (0)")
        return 0
    allowed = a.allowed_axioms.split(",") if a.allowed_axioms is not None else DEFAULT_AXIOMS
    work = None
    try:
        if not DRIVER.is_file():
            raise ToolError(f"missing {DRIVER.name} next to this script")
        side = LeanSide(Path(a.root).resolve(), a.lake.split(), None)
        work = Path(tempfile.mkdtemp(dir=a.tmp_dir))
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
