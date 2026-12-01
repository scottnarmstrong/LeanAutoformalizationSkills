#!/usr/bin/env python3
"""How many provers may run now: a measured function of the compile gate's waits and the load.

    compile_report.py --since 30m --json | prover_limit.py --config limits.json
    prover_limit.py --config limits.json --report report.json [--load 0.9]

limits.json:
    {"levels": [{"provers": 22, "max_wait_p90_s": 10, "max_wait_over_run": 0.5, "max_load_per_core": 1.2},
                {"provers": 18, "max_wait_p90_s": 20, "max_wait_over_run": 0.8, "max_load_per_core": 1.5}],
     "floor": 14, "min_compiles": 20}

The first level whose three bounds all hold wins; otherwise `floor`. An unreadable report, or
one with fewer than `min_compiles` compiles in the window (default 20: gate not installed, log
not written, nothing measured yet), gives `floor` (fail low). Load per core is the 5-minute load average over the core count unless --load
is given. Prints one integer. The launcher counts running provers (by exact session prefix, never
by substring) and refuses to start one at or above this number.
"""
import argparse
import json
import os
import sys


def limit(cfg: dict, report: dict | None, load_per_core: float) -> int:
    floor = int(cfg["floor"])
    if not report or (report.get("compiles") or 0) < int(cfg.get("min_compiles", 20)):
        return floor
    p90 = report.get("wait_p90_s") or 0.0
    ratio = report.get("wait_over_run") or 0.0
    for level in cfg.get("levels", []):
        if (p90 <= level["max_wait_p90_s"] and ratio <= level["max_wait_over_run"]
                and load_per_core <= level["max_load_per_core"]):
            return int(level["provers"])
    return floor


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(allow_abbrev=False, description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--config", required=True)
    ap.add_argument("--report", default="-", help="compile_report.py --json output (default: stdin)")
    ap.add_argument("--load", type=float, help="load per core (default: measured)")
    a = ap.parse_args(argv)
    with open(a.config, encoding="utf-8") as f:
        cfg = json.load(f)
    try:
        text = sys.stdin.read() if a.report == "-" else open(a.report, encoding="utf-8").read()
        report = json.loads(text)
    except (OSError, ValueError):
        report = None
    load = a.load if a.load is not None else os.getloadavg()[1] / (os.cpu_count() or 1)
    print(limit(cfg, report, load))
    return 0


if __name__ == "__main__":
    sys.exit(main())
