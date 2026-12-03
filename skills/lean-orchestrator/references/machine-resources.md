# Machine resources: keeping workers from overloading the machine

Many agents building Lean at once can push the load average to several times
the core count and exhaust memory. Builds then slow down for everyone, checks
die silently, and the agent harness may kill background jobs, such as a merge
halfway through its checks. Treat CPU, memory, and disk as campaign resources
that the orchestrator manages.

## Why per-agent limits are not enough

- **Lake limits one build, not the machine.** Each `lake build` starts about
  one compiler per core unless `LEAN_NUM_THREADS` is set (Lake obeys it).
  "One build per agent" still means five agents start about five times the
  core count, for example 40 compilers on 8 cores.
- **Each compiler can use 1–2 GB of memory.** Thirty compiles need more memory
  than most machines have.
- **Duplicate recompilation is the real multiplier.** A fresh worktree
  compiles the whole project. A worktree based on an old main recompiles
  everything merged since then. Every helper of a long-unmerged branch
  recompiles that branch's modules. All of this runs in parallel, across
  worktrees.
- **Every Lean server has a fixed cost, paid per tree.** A language server
  holds a private reference index of the whole import closure: 1.0–1.6 GB
  each on a 14,500-module closure. One server per prover multiplies it by the
  number of provers; one shared prover tree with one concurrent server pays it
  once (see [`build-and-landing-pipeline.md`](build-and-landing-pipeline.md)).
- **The limit that bites may be per user, not per machine.** On a shared
  machine the user's processes often run in a cgroup with `memory.high` (here
  32 GiB on a 124 GB machine). When it fills, the kernel reclaims the user's
  page cache first: every `.olean` read goes back to disk, the CPU time goes
  to the kernel, and every task stalls, while `free` still reports tens of
  gigabytes available.

## Measure first

Before acting, count what is running and attribute it:

```bash
nproc; cut -d' ' -f1-3 /proc/loadavg; free -g | sed -n 2p
C=/sys/fs/cgroup/user.slice/user-$(id -u).slice   # or the cgroup the provers run in
cat $C/memory.high $C/memory.max $C/memory.current # the user's limit, not the machine's
grep -E '^(anon|file) ' $C/memory.stat             # file near 0: page cache squeezed out
cat $C/memory.pressure                             # "full avg60" above a few %: stalled
vmstat 2 3                                         # high sy and bi: re-reading .olean files
pgrep -x lean | wc -l                       # running compilers
for p in $(pgrep -x lake); do               # each build: worktree, compiler count
  echo "$(readlink /proc/$p/cwd) $(pgrep -P $p -x lean | wc -l)"
done | sort
```

Count compiles started by other projects or sessions separately. The gate
below does not limit them, but they use the same cores. Attribute memory by
process kind (`ps -u $USER -o rss=,args=`, then each Lean server's `RssAnon`
in `/proc/PID/status`): resident sizes count shared `.olean` pages in every
process that maps them, so only the private part adds up.

The symptoms of a full per-user memory limit, all seen at once on one
campaign: checks timing out although no compile waits for a slot, the load
several times the core count, `sy` near 90 % and gigabytes per second of block
reads in `vmstat`, `file` near zero in `memory.stat`, and `full` pressure
above 80 %. Stopping the per-prover servers (and moving the provers into one
shared tree) ended it within a minute.

## 1. A machine-wide compile gate

For a campaign with many provers, use the logging gate and the measured prover
count of [`build-and-landing-pipeline.md`](build-and-landing-pipeline.md); a
private copy of the toolchain (own `lake`, gated `lean`, symlinks for the
rest) gives a campaign its own gate without touching a shared one. Checks
through a warm Lean server bypass any gate: bound them by the open files and
the private memory of the one shared server. The minimal gate:

Limit the total number of compiles, not the number per agent. The bundled
[`../assets/lean-compile-gate.sh`](../assets/lean-compile-gate.sh) replaces
the toolchain's `lean` with a wrapper. Each compile of a `.lean` file waits
for one of N machine-wide `flock` slots. A slot is released when the compiler
exits, even if it is killed. Other invocations, such as `--version`,
`--print-prefix` and the language server, run directly.

- Set N to about cores − 1, and lower it if memory requires:
  N × (peak memory per compile) must leave headroom.
- Reserve one extra slot for the main checkout's merge checks
  (`LEAN_GATE_RESERVED`), so worker builds cannot block landings.
- Set `LEAN_GATE_PREFIXES` to the campaign's checkout and worktree
  directories when the toolchain is shared with other projects. Compiles of
  those other projects then run ungated.
- After installing, check that main is still up to date: `lake build
  --no-build` must succeed with no rebuild.
- Record how to remove the gate (rename `lean.real` back to `lean`).
  Reinstall it whenever the toolchain is reinstalled.
- Tell every worker: a build may print `waiting for a compile slot` and run
  slower. That is expected, not a hang. Do not retry, and do not start a
  second build.

## 2. Never recompile what main already built

- **Shared copy-on-write builds.** Mount each worktree's `.lake/build` as an
  overlay: a read-only snapshot of main's complete build below, and a
  private writable layer for the worktree above. Lake then sees a complete
  build and compiles only the modules the branch changed and their
  dependents. This needs overlayfs, normally root. Mounts do not survive a
  reboot.
- **Never hardlink a writable build to a shared copy.** Lean rewrites
  `.olean` files in place, which corrupts every linked copy. Hardlinks are
  safe only between read-only snapshots.
- **Refresh the snapshot after every merge into main**, then remount idle
  worktrees on it. Refuse to remount while a `lake` or `lean` process runs in
  that worktree. A stale snapshot makes every worktree recompile the merged
  modules at the same time.
- **Make snapshots incremental**, e.g. `rsync --link-dest=<previous
  snapshot>` into a new read-only directory. Delete unused snapshots after
  each refresh. Full copies fill a disk quickly.
- **Helpers of a branch far ahead of main** should stack the parent
  worktree's private layer, frozen read-only, on the parent's snapshot. Then
  they start fully built.

## 3. Merge often

Unmerged work is recompiled in every worktree that needs it. Landing ready
branches into main, then refreshing the snapshot, is usually the biggest
single saving. Ask long-running branches for a ready-for-main commit when
their helpers are rebuilding the same modules.

## 4. Worker discipline

Put these in every Lean worker brief:

- one targeted `nice -n 5 lake build <Module>` at a time, never several in
  parallel; build the modules being changed, not the whole project;
- a sub-orchestrator runs at most two helper builds at a time;
- research, review, and writing agents run no builds;
- after main advances: merge main, then move onto the new snapshot while idle.

The orchestrator runs heavy whole-project checks, such as import-all, freeze,
and full builds, one at a time and niced.

## 5. Make resource failures visible

- Merge checks must print build errors. A check that discards output makes an
  OOM-killed build look like an empty failure, or even a pass.
- If the harness or the OOM killer stops a merge or check, first make sure
  main is not left half-merged. Reset to the last verified commit and rerun
  the merge alone.
- When the load is high, find the cause with the measurements above before
  restarting work. Do not just wait. The rule against stopping because
  another Lean process is running still applies; the gate handles contention.
