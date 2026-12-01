#!/usr/bin/env python3
"""Keep a shared Lake artifact cache below a size budget.

Cache layout (Lake `Cache.lean`):  <cache>/artifacts/<hash>.<ext>   content-addressed files,
                                   <cache>/outputs/<scope>/<inputhash>.json   input -> artifact names.

Only the package scope given by --package is ever touched: its outputs entries may be
deleted, and an artifact is deleted only if every outputs entry that names it (in that scope
or any other) is gone.  Dependency artifacts (other scopes) are never deleted.

Kept (never evicted):
  * outputs entries of the package last used (mtime or atime, of the entry or its artifacts)
    within --keep-days (default 3);
  * entries naming an artifact referenced by a `.trace` file under <worktree>/.lake/build
    of any --worktree (repeatable);
  * anything named by another scope.
Evicted, oldest first, until the whole cache is under --max-gb: the remaining entries of the
package.  Entries whose artifacts are gone are always deleted.  Artifacts with link count > 1
are hard-linked into some `.lake/build`; they are never counted as reclaimable or deleted, and
are reported separately.

Dry run by default; `--apply` deletes, but refuses while a `lake build` runs unless --force.
"""
import argparse
import json
import os
import re
import sys
import time

ART = re.compile(r"^[0-9a-f]{16}\.[A-Za-z0-9_.]+$")
GB = 1 << 30


def read_json(path):
    """Read without touching atime (atime is the 'last used' signal)."""
    flags = os.O_RDONLY | getattr(os, "O_NOATIME", 0)
    try:
        fd = os.open(path, flags)
    except PermissionError:
        fd = os.open(path, os.O_RDONLY)
    with os.fdopen(fd) as f:
        return json.load(f)


def art_names(obj):
    """All artifact file names mentioned anywhere in a JSON value."""
    if isinstance(obj, str):
        return {obj} if ART.match(obj) else set()
    out = set()
    if isinstance(obj, list):
        for v in obj:
            out |= art_names(v)
    elif isinstance(obj, dict):
        for v in obj.values():
            out |= art_names(v)
    return out


def used_time(st):
    return max(st.st_mtime, st.st_atime)


def disk_size(st):
    return st.st_blocks * 512 if hasattr(st, "st_blocks") else st.st_size


def scan_artifacts(cache):
    arts = {}
    d = os.path.join(cache, "artifacts")
    for name in os.listdir(d):
        st = os.lstat(os.path.join(d, name))
        arts[name] = {"size": disk_size(st), "nlink": st.st_nlink, "used": used_time(st)}
    return arts


def scan_outputs(cache, package):
    """Returns (entries of the package, artifact names named by other scopes, bytes of outputs)."""
    root = os.path.join(cache, "outputs")
    mine, other, size = [], set(), 0
    for dirpath, _dirs, files in os.walk(root):
        scope = os.path.relpath(dirpath, root)
        in_scope = scope == package or scope.startswith(package.rstrip("/") + "/")
        for fn in files:
            path = os.path.join(dirpath, fn)
            st = os.lstat(path)
            size += disk_size(st)
            try:
                names = art_names(read_json(path))
            except (OSError, ValueError):
                names = set()
            if in_scope:
                mine.append({"path": path, "arts": names, "used": used_time(st)})
            else:
                other |= names
    return mine, other, size


def trace_refs(worktrees):
    refs = set()
    for wt in worktrees:
        for dirpath, _dirs, files in os.walk(os.path.join(wt, ".lake", "build")):
            for fn in files:
                if fn.endswith(".trace"):
                    try:
                        with open(os.path.join(dirpath, fn)) as f:
                            refs |= art_names(json.load(f).get("outputs", {}))
                    except (OSError, ValueError, AttributeError):
                        pass
    return refs


def plan(cache, package, max_bytes, keep_days=3.0, worktrees=(), now=None):
    now = now or time.time()
    arts = scan_artifacts(cache)
    entries, other_refs, out_size = scan_outputs(cache, package)
    traced = trace_refs(worktrees)
    for e in entries:
        e["used"] = max([e["used"]] + [arts[a]["used"] for a in e["arts"] if a in arts])
    total = sum(a["size"] for a in arts.values()) + out_size
    cutoff = now - keep_days * 86400
    refs = {}
    for e in entries:
        for a in e["arts"]:
            refs[a] = refs.get(a, 0) + 1
    deleted, reclaim, hardlinked = [], {}, {}
    stats = {"stale": 0, "evicted": 0}

    def drop(e, reason):
        deleted.append((e["path"], reason))
        stats[reason] += 1
        for a in e["arts"]:
            if a not in arts:
                continue
            refs[a] -= 1
            if refs[a] == 0 and a not in other_refs and a not in traced:
                (hardlinked if arts[a]["nlink"] > 1 else reclaim)[a] = arts[a]["size"]

    def freed():
        return sum(reclaim.values())

    stale = [e for e in entries if any(a not in arts for a in e["arts"])]
    for e in stale:
        drop(e, "stale")
    candidates = sorted((e for e in entries if e not in stale and e["used"] < cutoff
                         and not (e["arts"] & traced)), key=lambda e: e["used"])
    for e in candidates:
        if total - freed() <= max_bytes:
            break
        drop(e, "evicted")
    return {"cache": cache, "package": package, "total_bytes": total, "max_bytes": max_bytes,
            "entries": len(entries), "kept_entries": len(entries) - len(deleted),
            "stale_entries": stats["stale"], "evicted_entries": stats["evicted"],
            "reclaim_bytes": freed(), "after_bytes": total - freed(),
            "under_budget": total - freed() <= max_bytes,
            "hardlinked_artifacts": len(hardlinked), "hardlinked_bytes": sum(hardlinked.values()),
            "delete_outputs": [p for p, _ in deleted], "delete_artifacts": sorted(reclaim),
            "skipped_hardlinked": sorted(hardlinked)}


def lake_build_running():
    """True if some other process looks like `lake build`."""
    me = os.getpid()
    for pid in filter(str.isdigit, os.listdir("/proc")):
        if int(pid) == me:
            continue
        try:
            with open("/proc/%s/cmdline" % pid, "rb") as f:
                argv = f.read().split(b"\0")
        except OSError:
            continue
        if argv and os.path.basename(argv[0]) == b"lake" and b"build" in argv[1:]:
            return True
    return False


def apply(p):
    for path in p["delete_outputs"]:
        os.unlink(path)
    for name in p["delete_artifacts"]:
        os.unlink(os.path.join(p["cache"], "artifacts", name))


def main(argv=None):
    ap = argparse.ArgumentParser(allow_abbrev=False, description=__doc__.split("\n\n")[0], epilog=__doc__.split("\n\n", 1)[1],
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--cache-dir", default=os.environ.get("LAKE_CACHE_DIR"), help="default: $LAKE_CACHE_DIR")
    ap.add_argument("--package", required=True, help="outputs scope to clean, e.g. my_package")
    ap.add_argument("--max-gb", type=float, required=True, help="size budget of the whole cache")
    ap.add_argument("--keep-days", type=float, default=3.0)
    ap.add_argument("--worktree", action="append", default=[], help="keep what its build traces use")
    ap.add_argument("--apply", action="store_true", help="delete (default: dry run)")
    ap.add_argument("--force", action="store_true", help="allow --apply while a lake build runs")
    ap.add_argument("--json", action="store_true")
    a = ap.parse_args(argv)
    if not a.cache_dir:
        sys.exit("error: set LAKE_CACHE_DIR or pass --cache-dir")
    if a.apply and not a.force and lake_build_running():
        sys.exit("error: a `lake build` is running; wait for it or pass --force")
    p = plan(a.cache_dir, a.package, int(a.max_gb * GB), a.keep_days, a.worktree)
    if a.apply:
        apply(p)
    if a.json:
        print(json.dumps(p, indent=1))
        return
    print("%s: %s" % ("APPLIED" if a.apply else "dry run (use --apply to delete)", a.cache_dir))
    print("package %s: %d outputs entries, keep %d, stale %d, evict %d"
          % (a.package, p["entries"], p["kept_entries"], p["stale_entries"], p["evicted_entries"]))
    print("size %.2f GB -> %.2f GB (budget %.2f GB)%s" % (
        p["total_bytes"] / GB, p["after_bytes"] / GB, p["max_bytes"] / GB,
        "" if p["under_budget"] else "   ** still over budget: everything else is kept **"))
    print("reclaimable artifacts: %d (%.2f GB)" % (len(p["delete_artifacts"]), p["reclaim_bytes"] / GB))
    print("hard-linked, not reclaimable: %d (%.2f GB)" % (p["hardlinked_artifacts"], p["hardlinked_bytes"] / GB))


if __name__ == "__main__":
    main()
