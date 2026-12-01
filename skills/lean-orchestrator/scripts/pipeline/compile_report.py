#!/usr/bin/env python3
"""Report on compiles logged by compile_gate.py ($LEAN_GATE_DIR/log/YYYY-MM-DD.jsonl).

For a time window it prints the number of compiles, unique keys, the duplicate ratio
(compiles / unique successful keys: 1.0 means no compile was done twice), total run and wait
time, wait/run ratio, p50/p90/max wait, tables per class and per worktree, the top 15
modules by total run time, the 15 slowest single compiles, the duplicate compiles and the
share of failed compiles.  `--json` emits the same data for other tools.

Examples:
  compile_report.py --since 24h
  compile_report.py --since 2h --json
  compile_report.py --from 2026-11-01 --to 2026-11-07 --gate-dir /path/to/gate
"""
import argparse
import glob
import json
import os
import re
import sys
from datetime import datetime, timedelta, timezone

TOP = 15


def parse_since(text, now):
    m = re.fullmatch(r"(\d+(?:\.\d+)?)([smhdw])", text)
    if not m:
        sys.exit("error: --since expects e.g. 90m, 2h, 24h, 7d")
    unit = {"s": 1, "m": 60, "h": 3600, "d": 86400, "w": 604800}[m.group(2)]
    return now - timedelta(seconds=float(m.group(1)) * unit)


def parse_date(text, end=False):
    try:
        d = datetime.fromisoformat(text)
    except ValueError:
        sys.exit("error: bad date %r (use YYYY-MM-DD or ISO time)" % text)
    if d.tzinfo is None:
        d = d.replace(tzinfo=timezone.utc)
    if end and len(text) <= 10:
        d += timedelta(days=1)  # a bare end date includes that whole day
    return d


def load_records(gdir, start, stop):
    recs = []
    for path in sorted(glob.glob(os.path.join(gdir, "log", "*.jsonl"))):
        with open(path) as f:
            for line in f:
                try:
                    r = json.loads(line)
                    t = datetime.strptime(r["time"], "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc)
                except (ValueError, KeyError):
                    continue
                if (start is None or t >= start) and (stop is None or t < stop):
                    recs.append(r)
    return recs


def pct(sorted_vals, p):
    if not sorted_vals:
        return 0.0
    k = (len(sorted_vals) - 1) * p / 100
    lo = int(k)
    hi = min(lo + 1, len(sorted_vals) - 1)
    return sorted_vals[lo] + (sorted_vals[hi] - sorted_vals[lo]) * (k - lo)


def group(recs, field):
    out = {}
    for r in recs:
        g = out.setdefault(r.get(field, "?"), {"compiles": 0, "run_s": 0.0, "wait_s": 0.0, "failed": 0})
        g["compiles"] += 1
        g["run_s"] += r["run_s"]
        g["wait_s"] += r["wait_s"]
        g["failed"] += r["exit"] != 0
    return {k: {**v, "run_s": round(v["run_s"], 1), "wait_s": round(v["wait_s"], 1)}
            for k, v in sorted(out.items(), key=lambda kv: -kv[1]["run_s"])}


def summarize(recs):
    ok = [r for r in recs if r["exit"] == 0]
    run = sum(r["run_s"] for r in recs)
    wait = sum(r["wait_s"] for r in recs)
    waits = sorted(r["wait_s"] for r in recs)
    ok_keys = {r["key"] for r in ok}
    by_key = {}
    for r in ok:
        by_key.setdefault(r["key"], []).append(r)
    dups = [{"module": v[0]["module"], "count": len(v),
             "worktrees": sorted({r["worktree"] for r in v}),
             "wasted_run_s": round(sum(r["run_s"] for r in v) - max(r["run_s"] for r in v), 1)}
            for v in by_key.values() if len(v) > 1]
    dups.sort(key=lambda d: -d["wasted_run_s"])
    modules = {}
    for r in recs:
        m = modules.setdefault(r["module"], {"module": r["module"], "compiles": 0, "run_s": 0.0})
        m["compiles"] += 1
        m["run_s"] += r["run_s"]
    top_modules = sorted(modules.values(), key=lambda m: -m["run_s"])[:TOP]
    slowest = sorted(recs, key=lambda r: -r["run_s"])[:TOP]
    return {
        "compiles": len(recs),
        "unique_keys": len({r["key"] for r in recs}),
        "unique_successful_keys": len(ok_keys),
        "duplicate_ratio": round(len(recs) / len(ok_keys), 3) if ok_keys else None,
        "run_s": round(run, 1),
        "wait_s": round(wait, 1),
        "wait_over_run": round(wait / run, 3) if run else None,
        "wait_p50_s": round(pct(waits, 50), 2),
        "wait_p90_s": round(pct(waits, 90), 2),
        "wait_max_s": round(waits[-1], 2) if waits else 0.0,
        "failed": len(recs) - len(ok),
        "failed_share": round((len(recs) - len(ok)) / len(recs), 4) if recs else 0.0,
        "by_class": group(recs, "class"),
        "by_worktree": group(recs, "worktree"),
        "top_modules": [{**m, "run_s": round(m["run_s"], 1)} for m in top_modules],
        "slowest": [{k: r[k] for k in ("time", "module", "worktree", "run_s", "wait_s", "exit")}
                    for r in slowest],
        "duplicates": dups,
    }


def table(rows, headers):
    rows = [[str(c) for c in r] for r in rows]
    w = [max(len(h), *(len(r[i]) for r in rows)) if rows else len(h) for i, h in enumerate(headers)]
    lines = ["  ".join(h.ljust(w[i]) for i, h in enumerate(headers))]
    lines += ["  ".join(c.ljust(w[i]) for i, c in enumerate(r)) for r in rows]
    return "\n".join(lines)


def render(s, title):
    out = [title, ""]
    out.append("compiles %d   unique keys %d   unique successful keys %d   duplicates ratio %s"
               % (s["compiles"], s["unique_keys"], s["unique_successful_keys"], s["duplicate_ratio"]))
    out.append("run total %.0fs   wait total %.0fs   wait/run %s" % (s["run_s"], s["wait_s"], s["wait_over_run"]))
    out.append("wait p50 %.2fs   p90 %.2fs   max %.2fs" % (s["wait_p50_s"], s["wait_p90_s"], s["wait_max_s"]))
    out.append("failed %d (%.1f%%)" % (s["failed"], 100 * s["failed_share"]))
    for name, key in (("class", "by_class"), ("worktree", "by_worktree")):
        out += ["", "per " + name]
        out.append(table([[k, v["compiles"], v["run_s"], v["wait_s"], v["failed"]] for k, v in s[key].items()],
                         [name, "compiles", "run_s", "wait_s", "failed"]))
    out += ["", "top modules by total run time"]
    out.append(table([[m["module"], m["compiles"], m["run_s"]] for m in s["top_modules"]],
                     ["module", "compiles", "run_s"]))
    out += ["", "slowest single compiles"]
    out.append(table([[r["run_s"], r["wait_s"], r["module"], os.path.basename(r["worktree"]), r["time"]]
                      for r in s["slowest"]], ["run_s", "wait_s", "module", "worktree", "time"]))
    out += ["", "duplicate compiles (same key, successful)"]
    out.append(table([[d["module"], d["count"], d["wasted_run_s"], ",".join(os.path.basename(w) for w in d["worktrees"])]
                      for d in s["duplicates"]], ["module", "count", "wasted_run_s", "worktrees"])
               if s["duplicates"] else "none")
    return "\n".join(out)


def main(argv=None):
    p = argparse.ArgumentParser(allow_abbrev=False, description=__doc__.split("\n\n")[0], epilog=__doc__.split("\n\n", 1)[1],
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--gate-dir", default=os.environ.get("LEAN_GATE_DIR"), help="default: $LEAN_GATE_DIR")
    p.add_argument("--since", help="window length, e.g. 2h, 24h, 7d")
    p.add_argument("--from", dest="start", help="window start (YYYY-MM-DD or ISO time, UTC)")
    p.add_argument("--to", dest="stop", help="window end (a bare date includes that day)")
    p.add_argument("--json", action="store_true", help="machine-readable output")
    a = p.parse_args(argv)
    if not a.gate_dir:
        sys.exit("error: set LEAN_GATE_DIR or pass --gate-dir")
    now = datetime.now(timezone.utc)
    start = parse_since(a.since, now) if a.since else (parse_date(a.start) if a.start else None)
    stop = parse_date(a.stop, end=True) if a.stop else None
    summary = summarize(load_records(a.gate_dir, start, stop))
    summary["window"] = {"from": start.isoformat() if start else None, "to": stop.isoformat() if stop else None}
    if a.json:
        print(json.dumps(summary, indent=1))
    else:
        title = "compile report  window: %s .. %s" % (summary["window"]["from"] or "start",
                                                      summary["window"]["to"] or "now")
        print(render(summary, title))


if __name__ == "__main__":
    main()
