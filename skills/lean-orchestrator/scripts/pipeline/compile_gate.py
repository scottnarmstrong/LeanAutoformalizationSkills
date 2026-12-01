#!/usr/bin/env python3
"""Machine-wide compile gate for Lean: at most N concurrent `lean` compiles.

Installed as the toolchain's `bin/lean` (the real binary is `bin/lean.real`).  A tiny bash
wrapper execs `lean.real` at once for everything that is not a compile of a `.lean` file
(`--version`, `--print-*`, `--deps`, `--server`, `--worker`, ...).  For a compile it calls
`compile_gate.py run`, which

  * queues a ticket and waits for a slot: strict FIFO within a class, order
    integrator > worker > low; a worktree already at its cap is skipped without losing
    its place; one extra slot (`integrator_reserved`) is usable only by class `integrator`;
  * runs `lean.real` as a child with stdin/stdout/stderr untouched (Lake parses them), and
    prints nothing itself unless LEAN_GATE_VERBOSE is set;
  * appends one JSON line to `$LEAN_GATE_DIR/log/YYYY-MM-DD.jsonl`.

Slots and tickets are `flock`s, so they vanish when the process dies, even on SIGKILL (the
child gets SIGKILL too, via PR_SET_PDEATHSIG).  The gate fails open: if its own bookkeeping
breaks it just execs the real compiler.

Settings (environment first, then `$LEAN_GATE_DIR/config.json`, re-read at every compile and
about once a second while waiting, so edit the file to tune live; leave the environment
variable unset for that):
  LEAN_GATE_DIR                 state directory (required)
  LEAN_GATE_SLOTS               default 7
  LEAN_GATE_PER_WORKTREE        default 2   (max concurrent compiles per git worktree)
  LEAN_GATE_INTEGRATOR_RESERVED default 1   (extra slots only for class `integrator`)
  LEAN_GATE_CLASS               integrator | worker | low   (default worker)
  LEAN_GATE_DISABLE=1           bypass the gate;  LEAN_GATE_VERBOSE=1 diagnostics on stderr
config.json keys: slots, per_worktree, integrator_reserved, class.

Commands:
  compile_gate.py install --toolchain DIR [--gate-dir DIR]   put the wrapper at DIR/bin/lean
  compile_gate.py uninstall --toolchain DIR                   restore the plain wrapper
  compile_gate.py status [--json]                             who runs, who waits, ages
  compile_gate.py run --real PATH -- LEAN_ARGS...             (used by the wrapper)
"""
import argparse
import fcntl
import hashlib
import json
import os
import random
import re
import signal
import subprocess
import sys
import time
from datetime import datetime, timezone

CLASSES = {"integrator": 0, "worker": 1, "low": 2}
DEFAULTS = {"slots": 7, "per_worktree": 2, "integrator_reserved": 1, "class": "worker"}
ENV_KEYS = {"slots": "LEAN_GATE_SLOTS", "per_worktree": "LEAN_GATE_PER_WORKTREE",
            "integrator_reserved": "LEAN_GATE_INTEGRATOR_RESERVED", "class": "LEAN_GATE_CLASS"}
NUMERIC = ("slots", "per_worktree", "integrator_reserved")
POLL = 0.15  # seconds between checks while waiting (never below 0.1)
MARK = "# lean-gate wrapper"

WRAPPER = """#!/bin/bash
%(mark)s (installed by compile_gate.py; `compile_gate.py uninstall` removes it)
d=${BASH_SOURCE[0]%%/*}
real=$d/lean.real
[ -n "$LEAN_GATE_DISABLE" ] && exec "$real" "$@"
gated=
for a in "$@"; do
  case $a in
    --version|-v|--short-version|--githash|--help|-h|--print-*|--deps|--deps-json|--server|--worker|--run) exec "$real" "$@" ;;
    -*) ;;
    *.lean) gated=1 ;;
  esac
done
[ -z "$gated" ] && exec "$real" "$@"
%(gatedir)s
[ -n "$LEAN_GATE_DIR" ] || exec "$real" "$@"
exec %(python)s -S -I %(script)s run --real "$real" -- "$@"
"""
PLAIN = '#!/bin/bash\nexec "${BASH_SOURCE[0]%/*}/lean.real" "$@"\n'


# ---------------------------------------------------------------- settings

def load_config(gdir):
    """Merge defaults, config.json and environment (environment wins)."""
    cfg = dict(DEFAULTS)
    try:
        with open(os.path.join(gdir, "config.json")) as f:
            cfg.update({k: v for k, v in json.load(f).items() if k in DEFAULTS})
    except (OSError, ValueError, AttributeError):
        pass
    for key, env in ENV_KEYS.items():
        if os.environ.get(env):
            cfg[key] = os.environ[env]
    try:
        for k in NUMERIC:
            cfg[k] = max(int(cfg[k]), 0)
    except (TypeError, ValueError):
        for k in NUMERIC:
            cfg[k] = DEFAULTS[k]
    cfg["slots"] = max(cfg["slots"], 1)
    cfg["per_worktree"] = max(cfg["per_worktree"], 1)
    if cfg["class"] not in CLASSES:
        cfg["class"] = "worker"
    return cfg


def verbose(msg):
    if os.environ.get("LEAN_GATE_VERBOSE"):
        sys.stderr.write("lean-gate: %s\n" % msg)


# ---------------------------------------------------------------- identity, keys

def worktree_of(cwd):
    """Git toplevel of cwd (walk up to a `.git` entry, no subprocess); else cwd."""
    d = os.path.realpath(cwd)
    while True:
        if os.path.exists(os.path.join(d, ".git")):
            return d
        parent = os.path.dirname(d)
        if parent == d:
            return os.path.realpath(cwd)
        d = parent


def lean_file_of(args):
    for a in args:
        if not a.startswith("-") and a.endswith(".lean"):
            return a
    return None


def module_of(path, cwd):
    """Module name: path relative to the nearest ancestor holding a lakefile (else cwd)."""
    p = os.path.abspath(os.path.join(cwd, path))
    d = os.path.dirname(p)
    root = None
    while True:
        if any(os.path.exists(os.path.join(d, n)) for n in ("lakefile.lean", "lakefile.toml")):
            root = d
            break
        if os.path.dirname(d) == d:
            break
        d = os.path.dirname(d)
    rel = os.path.relpath(p, root or cwd)
    return rel[:-5].replace(os.sep, ".") if rel.endswith(".lean") else rel


def option_value(args, flag):
    for i, a in enumerate(args):
        if a == flag and i + 1 < len(args):
            return args[i + 1]
        if a.startswith(flag + "="):
            return a.split("=", 1)[1]
    return None


def sha256_file(path):
    h = hashlib.sha256()
    try:
        with open(path, "rb") as f:
            for chunk in iter(lambda: f.read(1 << 20), b""):
                h.update(chunk)
    except OSError:
        return None
    return h.hexdigest()


HASHED = re.compile(r"^[0-9a-f]{16}\.")


def normalize_setup(obj):
    """Strip directory prefixes of absolute paths. Returns (normalized, all_content_hashed)."""
    flags = []

    def walk(x):
        if isinstance(x, str) and x.startswith("/"):
            base = os.path.basename(x)
            flags.append(bool(HASHED.match(base)))
            return base
        if isinstance(x, list):
            return [walk(v) for v in x]
        if isinstance(x, dict):
            return {k: walk(v) for k, v in x.items()}
        return x

    out = walk(obj)
    return out, all(flags)


def compile_key(source_sha, setup_path):
    """Hash of source and normalized setup; the setup only counts if its artifacts are
    content-addressed (Lake artifact cache), otherwise the source sha alone is used.
    Returns (key, sha256 of the raw setup file)."""
    h = hashlib.sha256(("src:%s\n" % source_sha).encode())
    setup_sha = None
    if setup_path:
        setup_sha = sha256_file(setup_path)
        try:
            with open(setup_path) as f:
                norm, hashed = normalize_setup(json.load(f))
            if hashed:
                h.update(json.dumps(norm, sort_keys=True).encode())
        except (OSError, ValueError):
            pass
    return h.hexdigest()[:32], setup_sha


# ---------------------------------------------------------------- queue state

def make_dirs(gdir):
    for n in ("tmp", "tickets", "running", "slots", "log"):
        os.makedirs(os.path.join(gdir, n), exist_ok=True)


def probe_dead(path, remove):
    """True if the owner of ticket/running file `path` is dead (its flock is free)."""
    try:
        fd = os.open(path, os.O_RDONLY)
    except OSError:
        return None
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        os.close(fd)
        return False
    if remove:
        try:
            os.unlink(path)
        except OSError:
            pass
    os.close(fd)
    return True


def read_entries(gdir, sub, remove):
    """Live entries of tickets/ or running/, sorted by name (= class rank, then FIFO)."""
    d = os.path.join(gdir, sub)
    out = []
    try:
        names = sorted(os.listdir(d))
    except OSError:
        return out
    for name in names:
        path = os.path.join(d, name)
        if probe_dead(path, remove) is not False:
            continue
        try:
            with open(path) as f:
                data = json.load(f)
            data["mtime"] = os.stat(path).st_mtime
        except (OSError, ValueError):
            continue
        data["name"] = name
        out.append(data)
    return out


def read_state(gdir, remove=True):
    """(running, waiting). Waiting is listed first so an entry renamed in between is seen
    twice rather than never; running wins."""
    waiting = read_entries(gdir, "tickets", remove)
    running = read_entries(gdir, "running", remove)
    names = {e["name"] for e in running}
    return running, [e for e in waiting if e["name"] not in names]


def may_start(me, running, waiting, cfg):
    """Replay the queue in priority order; `me` may start iff the replay grants it a slot."""
    n, r, cap = cfg["slots"], cfg["integrator_reserved"], cfg["per_worktree"]
    used = len(running)
    integ = sum(1 for e in running if e["class"] == "integrator")
    per_wt = {}
    for e in running:
        per_wt[e["worktree"]] = per_wt.get(e["worktree"], 0) + 1
    for t in sorted(waiting, key=lambda e: e["name"]):
        if per_wt.get(t["worktree"], 0) >= cap:
            continue  # skipped, keeps its place
        if t["class"] == "integrator":
            ok = used < n + r
        else:
            ok = used - min(integ, r) < n
        if ok:
            if t["name"] == me:
                return True
            used += 1
            integ += t["class"] == "integrator"
            per_wt[t["worktree"]] = per_wt.get(t["worktree"], 0) + 1
        elif t["name"] == me:
            return False
    return False


def try_slot(gdir, cfg, cls):
    """Hard limit: flock one of the slot files. Returns the open fd or None."""
    n, r = cfg["slots"], cfg["integrator_reserved"]
    order = list(range(n))
    if cls == "integrator":
        order = list(range(n, n + r)) + order
    for i in order:
        fd = os.open(os.path.join(gdir, "slots", "slot-%d.lock" % i), os.O_RDWR | os.O_CREAT, 0o666)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            return fd
        except BlockingIOError:
            os.close(fd)
    return None


def new_ticket(gdir, info):
    """Create a locked ticket file (written in tmp/, then renamed into tickets/)."""
    name = "%d-%020d-%08d-%04x" % (CLASSES[info["class"]], time.time_ns(), os.getpid(),
                                   random.randrange(1 << 16))
    tmp = os.path.join(gdir, "tmp", name)
    fd = os.open(tmp, os.O_RDWR | os.O_CREAT | os.O_EXCL, 0o666)
    fcntl.flock(fd, fcntl.LOCK_EX)
    os.write(fd, json.dumps(info).encode())
    os.rename(tmp, os.path.join(gdir, "tickets", name))
    return name, fd


def wait_for_slot(gdir, name, cls, cfg):
    last_cfg = time.monotonic()
    while True:
        running, waiting = read_state(gdir)
        if may_start(name, running, waiting, cfg):
            fd = try_slot(gdir, cfg, cls)
            if fd is not None:
                return fd
        time.sleep(POLL + random.random() * 0.05)
        if time.monotonic() - last_cfg > 1:
            cfg.update({k: v for k, v in load_config(gdir).items() if k in NUMERIC})
            last_cfg = time.monotonic()


# ---------------------------------------------------------------- run

CHILD = [None]


def _forward(signum, _frame):
    if CHILD[0]:
        try:
            os.kill(CHILD[0], signum)
        except OSError:
            pass
    else:
        raise SystemExit(128 + signum)


def _pdeathsig():
    try:
        import ctypes
        ctypes.CDLL(None).prctl(1, signal.SIGKILL)  # PR_SET_PDEATHSIG
    except Exception:
        pass


def append_log(gdir, rec):
    day = datetime.now(timezone.utc).strftime("%Y-%m-%d")
    line = (json.dumps(rec, separators=(",", ":")) + "\n").encode()
    fd = os.open(os.path.join(gdir, "log", day + ".jsonl"), os.O_WRONLY | os.O_APPEND | os.O_CREAT, 0o666)
    try:
        os.write(fd, line)
    finally:
        os.close(fd)


def run(real, args):
    gdir = os.environ.get("LEAN_GATE_DIR")
    if not gdir:
        os.execv(real, [real] + args)
    cwd = os.getcwd()
    t0 = time.monotonic()
    try:
        cfg = load_config(gdir)
        make_dirs(gdir)
        src = lean_file_of(args)
        info = {"pid": os.getpid(), "worktree": worktree_of(cwd), "class": cfg["class"],
                "file": os.path.abspath(os.path.join(cwd, src)), "module": module_of(src, cwd),
                "enqueued": time.time()}
        signal.signal(signal.SIGTERM, _forward)
        signal.signal(signal.SIGINT, _forward)
        name, ticket = new_ticket(gdir, info)
        slot_fd = wait_for_slot(gdir, name, info["class"], cfg)  # noqa: F841 (held until exit)
        os.rename(os.path.join(gdir, "tickets", name), os.path.join(gdir, "running", name))
        os.utime(ticket)
    except SystemExit:
        raise
    except Exception as e:  # fail open
        verbose("gate failure (%r); running without gate" % e)
        os.execv(real, [real] + args)
    wait_s = time.monotonic() - t0
    code = 1
    try:
        sha = sha256_file(info["file"])
        key, setup_sha = compile_key(sha, option_value(args, "--setup"))
        t1 = time.monotonic()
        proc = subprocess.Popen([real] + args, preexec_fn=_pdeathsig)
        CHILD[0] = proc.pid
        _, status, ru = os.wait4(proc.pid, 0)
        CHILD[0] = None
        code = os.waitstatus_to_exitcode(status)
        rec = {"time": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
               "worktree": info["worktree"], "class": info["class"], "module": info["module"],
               "file": info["file"], "source_sha256": sha, "setup_sha256": setup_sha,
               "key": key, "wait_s": round(wait_s, 3), "run_s": round(time.monotonic() - t1, 3),
               "cpu_s": round(ru.ru_utime + ru.ru_stime, 3),
               "max_rss_mb": round(ru.ru_maxrss / 1024, 1), "exit": code}
        try:
            append_log(gdir, rec)
        except OSError as e:
            verbose("cannot log: %r" % e)
    finally:
        try:
            os.unlink(os.path.join(gdir, "running", name))
        except OSError:
            pass
    return 128 - code if code < 0 else code


# ---------------------------------------------------------------- install / status

def toolchain_bin(tc):
    b = os.path.join(tc, "bin")
    if not os.path.isfile(os.path.join(b, "lean.real")):
        lean = os.path.join(b, "lean")
        with open(lean, "rb") as f:
            if f.read(4) != b"\x7fELF":
                sys.exit("error: %s/lean.real is missing and bin/lean is not the real binary" % b)
        os.rename(lean, os.path.join(b, "lean.real"))
    return b


def write_exec(path, text):
    tmp = path + ".tmp"
    with open(tmp, "w") as f:
        f.write(text)
    os.chmod(tmp, 0o755)
    os.replace(tmp, path)


def cmd_install(a):
    b = toolchain_bin(a.toolchain)
    lean = os.path.join(b, "lean")
    if os.path.exists(lean):
        with open(lean, "rb") as f:
            ours = MARK.encode() in f.read(300)
        if not ours:
            os.replace(lean, os.path.join(b, "lean.pregate"))
    gd = ("export LEAN_GATE_DIR=${LEAN_GATE_DIR:-%s}" % a.gate_dir) if a.gate_dir else ""
    write_exec(lean, WRAPPER % {"mark": MARK, "gatedir": gd, "python": sys.executable,
                                "script": os.path.abspath(__file__)})
    print("installed gate wrapper at %s" % lean)


def cmd_uninstall(a):
    b = os.path.join(a.toolchain, "bin")
    old = os.path.join(b, "lean.pregate")
    if os.path.exists(old):
        os.replace(old, os.path.join(b, "lean"))
    else:
        write_exec(os.path.join(b, "lean"), PLAIN)
    print("gate wrapper removed from %s" % b)


def cmd_status(a):
    gdir = a.gate_dir or os.environ.get("LEAN_GATE_DIR")
    if not gdir:
        sys.exit("error: set LEAN_GATE_DIR or pass --gate-dir")
    cfg = load_config(gdir)
    running, waiting = read_state(gdir, remove=False)
    now = time.time()
    rows = []
    for state, items in (("running", running), ("waiting", sorted(waiting, key=lambda e: e["name"]))):
        for e in items:
            age = now - (e["mtime"] if state == "running" else e["enqueued"])
            rows.append({"state": state, "pid": e["pid"], "class": e["class"],
                         "worktree": e["worktree"], "module": e["module"], "age_s": round(age, 1)})
    if a.json:
        print(json.dumps({"config": cfg, "entries": rows}, indent=1))
        return
    print("slots=%(slots)s per_worktree=%(per_worktree)s integrator_reserved=%(integrator_reserved)s"
          % cfg, "running=%d waiting=%d" % (len(running), len(waiting)))
    for r in rows:
        print("%-8s %6.0fs  %-10s pid %-7s %s  [%s]" % (r["state"], r["age_s"], r["class"],
                                                         r["pid"], r["module"], r["worktree"]))


def main(argv=None):
    p = argparse.ArgumentParser(allow_abbrev=False, description=__doc__.split("\n\n")[0],
                                epilog="See the module docstring for settings.")
    sub = p.add_subparsers(dest="cmd", required=True)
    i = sub.add_parser("install", allow_abbrev=False, help="install the wrapper as bin/lean")
    i.add_argument("--toolchain", required=True)
    i.add_argument("--gate-dir", help="default LEAN_GATE_DIR baked into the wrapper")
    u = sub.add_parser("uninstall", allow_abbrev=False, help="restore the plain wrapper")
    u.add_argument("--toolchain", required=True)
    s = sub.add_parser("status", allow_abbrev=False, help="show running and waiting compiles")
    s.add_argument("--gate-dir")
    s.add_argument("--json", action="store_true")
    r = sub.add_parser("run", allow_abbrev=False, help="gate one lean invocation (used by the wrapper)")
    r.add_argument("--real", help="real lean binary (or env LEAN_GATE_REAL)")
    r.add_argument("args", nargs=argparse.REMAINDER)
    a = p.parse_args(argv)
    if a.cmd == "install":
        cmd_install(a)
    elif a.cmd == "uninstall":
        cmd_uninstall(a)
    elif a.cmd == "status":
        cmd_status(a)
    else:
        args = a.args[1:] if a.args[:1] == ["--"] else a.args
        real = a.real or os.environ.get("LEAN_GATE_REAL")
        if not real:
            sys.exit("error: --real or LEAN_GATE_REAL required")
        if not lean_file_of(args):
            os.execv(real, [real] + args)
        sys.exit(run(real, args))


if __name__ == "__main__":
    main()
