# Build-and-landing pipeline

How to let many provers write Lean at once without compile slots or a landing
backlog becoming the bottleneck. In one campaign the design below landed about
450,000 lines of Lean (about 75,000 of them ported from an earlier
development) in two days with up to 22 provers on one 16-core machine, after an
earlier campaign on the same machine stalled on both. Scripts:
[`../scripts/pipeline/`](../scripts/pipeline/) (configuration in one JSON
file, [`pipeline.example.json`](../scripts/pipeline/pipeline.example.json));
guards: [`../scripts/static_checks.py`](../scripts/static_checks.py) and
[`../scripts/axiom_check.py`](../scripts/axiom_check.py).

## The design in one paragraph

All provers work in ONE shared git worktree of the campaign branch (the
prover tree), each writing only its owned paths, and check single files
against ONE warm Lean server that runs checks concurrently, not with `lake
build`. Every tree shares one Lake artifact cache, so a module compiled
anywhere is compiled once. When a packet is finished, its files are copied into
a landing worktree cut for it at that moment and submitted to one queue. One
integrator merges queued packets into a candidate, builds only what changed,
runs the guards and the axiom check, and only then moves the branch and
publishes. Nobody else writes the campaign branch, and nobody builds the whole
project except the integrator and the nightly clean rebuild. A machine-wide
compile gate bounds the compilers, its log measures the waits, and the number
of provers is set from those measurements.

## Parts

**One shared prover tree** (`pool.py new|sync|extract`). Do not give each
prover a worktree: a worktree per prover means a Lean server, a `lake serve`
and `lake setup-file` runs per prover, and the server's private memory is
dominated by its reference index of the whole import closure. On a
14,500-module closure (Mathlib and two large project dependencies) each server
held 1.0–1.6 GB; twenty of them, with the setup processes, filled a 32 GiB
per-user memory limit (`memory.high` of the user's cgroup) while the machine
showed 81 GB free. The page cache inside the limit fell below 1 MB, every
`.olean` page was read again from disk (3 GB/s, 88 % of the CPU in the
kernel), tasks were stalled on memory 88 % of the time, checks timed out at
300 s and the load reached 120 on 16 cores. Moving the same twenty provers into
one tree with one server brought the cgroup from 34.5 to 14–22 GiB, the load to
about 17 and checks back to 0.05–20 s. The rules of the shared tree: it has no
commits of its own; provers run no git commands in it, edit only their owned
paths, import only landed modules or their own, and never stop the check
server or start another (without it, `lean_check.py check` falls back to a
one-shot `lake lean`). `pool.py sync`, on a timer and after landings,
fast-forwards it to the branch under an exclusive lock: uncommitted copies of
files that landed with the same result are set aside by atomic rename (a copy a
prover rewrote meanwhile is detected, not lost), and every file set aside is
put back if the fast-forward fails or bytes differ. `pool.py extract PACKET
--owned P` makes a landing worktree hold exactly the packet's owned paths
(copies and deletions) on top of the branch, which `land.py submit` then takes
like any other; a landing worktree left with a rejected submission's commit is
refused unless `--reset`. A prover's edit outside its owned paths would land
with no packet and still change every other prover's checks: run `pool.py
status --owned …` with the owned paths of every live packet and act on each
STRAY path. Lake takes no lock, so two provers building the same module in
one tree write the same build files at once: after each sync, build the
landed modules that changed once (one builder; with the shared artifact cache
this mostly restores them, but only with `LAKE_RESTORE_ARTIFACTS=true`: without
it Lake reports cached modules up to date and writes no `.olean`, and a check
or an audit in that tree then finds them missing), and let provers build only
their own modules.
Never kill processes by working directory in the shared tree: that kills
every prover's processes and the server; a runner kills its own job's process
tree only.

### Imports in the shared tree

In one tree every prover can see every other prover's unfinished files, and provers import them although the brief
forbids it: in one campaign six running packets imported another packet's unlanded modules within an hour. Such a
packet cannot land before the one it imports (the landing check cannot resolve the module), the imported file can
change under it, and landings must then follow the import order. Refuse these imports when they are made, not at
landing: `lean_check.py check` runs the command named in the file `.lean-check-precheck` at the worktree root, with the
checked file as argument, and refuses the check when it exits 2, showing its output. Install a guard there that maps
the file to its packet (the running packet whose owned paths contain it) and exits 2 when the file imports a module
that is not on the branch, not in that packet's owned paths, and not in the owned paths of a finished packet awaiting
landing (those files no longer change: importing them only fixes the landing order, while re-proving them would
duplicate work and names); it must exit 0 whenever it cannot decide. Keep the
marker out of `git status` (add it to `info/exclude`), and scan the tree for such imports periodically as well, since
the guard sees a file only when it is checked.

**Worktrees on the built branch** (`worktree.py new|sync|remove`), for the
shared tree, the landing worktrees, the orchestrator, audits and the
integrator. A new worktree is cut from the campaign branch and links the
prebuilt dependencies read-only; with the shared cache it starts fully built
(0.4 s, no disk). The
older alternative, a copy-on-write overlay on a snapshot of the built branch,
is in [`machine-resources.md`](machine-resources.md); use it when the
toolchain has no artifact cache. `sync` merges the branch into an idle
worktree and refuses while a `lake`/`lean` process runs there or there are
uncommitted changes outside the owned paths. `remove` refuses unlanded or
uncommitted work; cleanup loops never pass `--force` and remove a worktree
only after the landing record names the packet.

**Artifact cache.** Point every shell at one cache (`LAKE_CACHE_DIR`), and
run the check server and the integrator with `LAKE_RESTORE_ARTIFACTS=true`, so
modules that exist only in the cache are restored before Lean loads them.
`lake env lean FILE` in a fresh worktree does not see cached modules; `lake
lean FILE` does. The first use of a dependency set ingests it once (here
1,545 modules, about 15 minutes). Collect garbage with `cache_gc.py`; disk is
a campaign resource (a launcher refuses below a free-space floor, and every
worktree is removed as soon as its packet lands).

**Warm check server** (`lean_check.py daemon|check|restart`). One daemon for
the shared prover tree runs `lake serve`, with `--workers N` checks at once
(one per file; a file being checked is never evicted, and a crashed file
worker reopens that file only, never restarting the server for everyone);
`check FILE` re-elaborates one file in about a second once it is open
(`lake lean`: 3–6 s; `lake build` far more), `--goals L:C` prints a goal. It
never builds imports: if they are stale it names the one `lake build` to run.
Server checks bypass the compile gate, so bound them by open files
(`--max-open`, about two per prover) and by the server's private memory
(`--max-rss-mb`: resident minus shared pages, so the `.olean` files every
worker maps are not counted; counting them per worker made a shared server
look several times its size and close files it needed). Size it from a
measurement of the server with that many files open: here the index (1–1.6 GB)
plus a few hundred MB per open file, 12 GB for 40 files. A second check of a
file already being checked waits ten seconds and then returns, so a hanging
file cannot hold the workers other provers need. Do not use `lean
--incr-load` as a substitute: it crashed in the setups tried with Lean
4.35.0-rc2.

**One landing queue, one integrator** (`land.py submit|run|status`). `submit`
checks that everything the worktree changed lies in its owned paths, commits it
on the packet branch and queues the tip. Two gates are approval files in
`approvals_dir`, each naming one packet and one exact tip, written with
`land.py approve` by the orchestrator or the review runner and never by a
prover: `<tip>.policy` (`POLICY_OK NAME TIP`) for a packet that changes
protected files (guards, pipeline scripts, lakefile, manifest, toolchain,
frozen files), and, with `require_review`, `<tip>.review` (`REVIEW_OK NAME
TIP`) for every packet. The review runner writes the review approval only when
the reviewer's last line is exactly `REVIEW_OK NAME`. A packet without its
approval waits in the queue; `--policy` and the flags of a queue entry are
requests, never trusted. The orchestrator's own submissions name their paths
like any packet. `run` merges queued packets (FIFO; an interface packet alone
and first) into a candidate in the integration worktree, then:

1. static guards (`static_checks.py`, run from the checkers' install outside
   every worktree; their configuration and the frozen manifest are read from
   the trusted commit passed as `--base`). They are a lint, not a security
   boundary: they refuse the known ways for packet code to run at build time or
   to change what the checkers read (`sorry`, `axiom`, `native_decide`,
   `unsafe`, `implemented_by`, `extern`, `initialize`, `run_cmd`, `#eval`,
   `debug.` options, new syntax, macros, elaborators and notation outside an
   allow-list, and in `@[…]` and `attribute […]` every attribute outside an
   allow-list of plain ones such as `simp`, `instance` or `to_additive`, so
   `formatter`, `parenthesizer`, elaborators and any other attribute name there;
   the arguments of an allowed attribute, as in `to_additive (attr := …)`, are
   checked only against a deny-list, so an attribute missing from it, such as
   `missing_docs_handler`, can still run code through them), and
   they refuse rather than guess wherever their lexer
   could read the file differently from Lean (a string or docstring holding
   `{`, an escaped name `«…»` that is not an ordinary identifier, an escaped
   attribute or option name, an ambiguous character literal). A list of words
   cannot be complete, so packet code may still run during the build; nothing
   below relies on the guard for credit. They also refuse symbolic links among
   the changed paths, as `land.py` does at submission and when loading the
   queue;
2. `lake build` of the changed modules and their dependents only;
3. zero warnings (warnings of cached modules are read from their trace);
4. axiom scan of the changed modules (`axiom_check.py --toolchain DIR
   --trusted-rev {base}`: before any tool runs, the four Lake/elan files must
   be regular files equal to the trusted commit's (read with replace refs
   ignored) and every dependency directory must lie outside the tree; the
   toolchain's own `lean` and `lake` are used by absolute path, in a private
   staged copy of the package holding the compared files; then
   `lake build --no-build`, so a stale `.olean` is an error, then Lean's
   `collectAxioms` in a separate process that loads the environment and runs
   none of the packet's code; never `#print axioms` in a file that imports the
   packet). The scan trusts the `.olean` files it loads, which the build in
   step 2 produced with packet code running, so it is feedback, not evidence;
5. on any failure, drop the responsible packets and retry the rest;
6. regenerate the project page, record the landing, fast-forward and push.

The branch moves only after verification, so a kill at any point leaves the
branch and the queue as they were. Two simultaneous builds of an uncached
module both compile; the integrator builds once, before the branch moves.

**What a landing proves.** A landing is fast feedback, not trust. It reads
inputs that provers can write: the shared artifact cache (a forged `.olean`
for a module's input hash is reused, never compiled), the `.trace` files of the
worktrees (from which the warnings of cached modules are read), and the Lean
code being built, which runs with the rights of the process that builds it.
Run the integrator, the nightly and the approvals as a user the provers cannot
impersonate; keep `queue_dir`, `approvals_dir` and the integration worktree out
of their writable roots, and let them submit through a wrapper that runs
`submit` as that user. All git calls of the pipeline and the checkers ignore
replace refs (`GIT_NO_REPLACE_OBJECTS=1`): every worktree can write
`refs/replace/`, which would make a verified commit id name other files.
Credit and seals rest only on the nightly (or pre-seal) clean rebuild in a
fresh clone with a private empty cache and no shared state, its kernel replay
and its axiom scan, the replay and the scan isolated from the build (see
**Nightly** below): a theorem is credited only once it is in a commit that
passed them. Packet code may run during that rebuild too, and the axiom scan
is the only gate against `sorry`. The replay and the scan read the `.olean`
files that the build wrote, so their isolation protects the checkers and their
answers but not the build output: every credit claim says that it assumes no
packet code ran during the rebuild, which the guard, a lint, cannot guarantee.
The only stronger option is compiling each module in its own sandbox whose
output nothing else can write (per-module sandboxed compiles, output hashes
recorded outside the sandbox); this repository does not provide it.

**Single writer.** Only the integrator writes the campaign branch; the
orchestrator works in its own worktree, not in the main clone (edits there
block fast-forwards). Generated files (project page, packet table, growth
data) have one writer each and are restored, never committed, by other
submitters. Before taking over a branch, look for other automations that write
it (a status cron of an earlier campaign kept overwriting the page). Bootstrap
once: the guards reject an empty frozen manifest, so the orchestrator makes the
first commit with the manifest and guards; after it, the integrator only.

**Compile gate and measured prover count.** Gate every compile of a `.lean`
file machine-wide (`compile_gate.py install --toolchain DIR`): FIFO by class
(integrator before workers), a per-worktree cap, one slot reserved for the
integrator, a JSON line per compile. The cap counts per tree: with one shared
prover tree, set `per_worktree` to `slots` (the reserved slot is in addition
to them and only the integrator uses it), or every prover shares a cap meant
for one. A private copy of the toolchain (own
`lake`, gated `lean`, symlinks for the rest) gives the campaign its own gate
without touching a shared one. `compile_report.py --since 30m --json` gives
p90 slot wait and wait/run; `prover_limit.py` turns them, the load and the
memory of the provers' cgroup (`memory.current` over `memory.high`, PSI
memory pressure) into the number of provers (levels in a JSON file; here 22,
18 or 14). Compile waits alone did not see the failure above: no compile
waited, every check did. Before raising the limit, start one prover, measure
what it adds to the cgroup, and add provers in steps while watching memory
pressure; never launch a batch past the launcher's memory guard by hand. The launcher
counts running provers by exact session prefix, never by substring, and refuses
at the limit. The bash gate in [`../assets/lean-compile-gate.sh`](../assets/lean-compile-gate.sh)
is the minimal version without measurement.

**Nightly clean rebuild and replay.** Every night, and before every seal:
build the branch in a fresh clone with a private empty cache, run the full
axiom scan and the kernel replay, and record commit, time, result and module
count for the project page. Landing checks do not replay the kernel; the
nightly does. A seal is submitted only after a replay of its closure passes. A
watchdog restarts the nightly or raises an alert; the page shows the age of
the last full replay and the modules added since (a dead nightly loop once left
a nine-hour-old pass of 512 modules on the page while the library grew to
3,580).

**Alerts.** Every loop that can stop (branch sync, integrator, page refresh,
nightly) writes an alert file that the orchestrator's wait loop reads. A branch
sync stopped silently for 90 minutes before this rule. A refresh of generated
files regenerates them from the branch and never merges: a refresh worktree
holding an unlanded commit conflicted with a later landing and failed for two
hours, visible only in its own log, while the page undercounted finished nodes
by a third.

## What changes rebuild

| Edit in a landed file | Rebuilds downstream |
|---|---|
| proof body, comment, `private` declaration | nothing |
| new public declaration | the public-import cone |
| statement change, or a sealed `sorry` (axiom list changes) | every consumer |

So: new lemmas go in new files; use plain `import` for what only proofs need
and `public import` only for what statements need; never change a landed
public signature inside an ordinary packet (an interface packet fixes every
consumer and lands alone); batch seals and interface changes. Lake obeys
`LEAN_NUM_THREADS` for the modules of one build.

## Measured numbers of one campaign

A worked example, not a target. Landing record: 2026-11-30 14:44 to
2026-12-01 00:28 UTC; gate log: 2026-11-30 14:27 to 2026-12-01 00:28 UTC (the
same window); line counts at 2026-12-01.

| Quantity | Value |
|---|---|
| Lean landed | 453,388 code lines (about 75,000 ported), 3,578 files, in about two days |
| Landings / packets | 316 landings carrying 360 packets in the 10 hours the landing record covers; 2 packets dropped by the integrator |
| Integrator time per landing: merge, guards, build, axioms, publish (p50 / p90 / max) | 17 s / 33 s / 336 s (max: one changed definition file, 270 dependents rebuilt) |
| Queue wait (p50 / p90); submit to landed (median) | 12 s / 20 s; 29 s |
| Modules compiled per landing (p50 / p90) | 0 / 6: the cache served the rest |
| Largest single landing | 430 ported files, 57k lines, 33 s |
| Compiles through the gate | 10,966; wait/run 0.070; p90 slot wait 0.02 s |
| Provers on 7 slots | 22, p90 wait 0 s over 30 minutes |
| New worktree | 0.4 s, no disk |
| Nightly (clean build, replay of 512 modules) | about 15 minutes, at low priority, landings continuing |
| Shared cache | 9.8 GB |

The target of at most 1.1 compiles per unique input was not met (1.78): the
nightly clean builds and failed compiles count, and continuation packets
recompiled their own files. Measure it from the gate log before claiming it.

## Setup checklist

Shipped: shared prover tree, worktrees, landing, check server, gate, reports,
prover limit, cache collection (`scripts/pipeline/`), the static guards and the axiom scan
(`scripts/`, configured by [`../assets/guards.example.json`](../assets/guards.example.json)).
Install `scripts/` once outside every worktree (e.g. `$CAMPAIGN_HOME/checkers/`,
owned by the integrator, read-only to provers): a checker whose driver lies in
the tree it checks is refused. Only `guards.json` lives in the package, at a
protected path such as `scripts/guards/guards.json`.

1. Prebuild dependencies once into a read-only directory; private toolchain copy
   with the gate, and `$CAMPAIGN_HOME/toolchain` naming the trusted toolchain
   directory for `axiom_cmd --toolchain`; shared cache directory;
   `pipeline.json`; the integrator's user, owning the queue, the approvals and
   the integration worktree.
2. Bootstrap commit by the orchestrator (`guards.json`, manifest once
   statements are frozen); after it, the integrator only.
3. Docstrings with braces (`{x | …}`): the guard's `docstring_brace` refuses
   them (with `doc.verso`, braces in a docstring elaborate code), about 3,100
   times on one campaign's repository. Lift it in `guards.json`
   (`"allow": {"*": ["docstring_brace"]}`, or narrower globs) only under two
   conditions, both kept for the whole campaign: `debug_option` is not lifted
   on the same paths (it refuses `set_option doc.verso`), and the package's
   `leanOptions` (in the protected lakefile) do not set `doc.verso`. Attributes
   of the project's dependencies that the guard does not know go into
   `extra_attributes`, each reviewed: only an attribute whose handler runs no
   code at build time.
4. One prover launch tested end to end on a trivial packet before launching
   many.
5. Nightly job, isolated as below, with its watchdog; alert files; page
   refresh on a timer.

First hour (the test `tests/pipeline/test_first_hour.py` does steps 2, 3, 5
and 6 on a toy package; `tests/pipeline/test_pool.py` tests sync, extract and
status):

```text
1. compile_gate.py install --toolchain DIR        # once per toolchain copy
2. bootstrap commit: package, guards.json; push   # checkers installed apart
3. pool.py new                                     # the shared prover tree
4. lean_check.py daemon --root POOL --workers 16 &  # one server for every prover
   lean_check.py check FILE                         # each prover, in its owned paths
5. pool.py extract p1 --owned lean/Lib/P1           # p1 done: its landing worktree
   land.py submit p1 --owned lean/Lib/P1 --summary "..."
   pool.py sync                                     # after landings, on a timer
6. land.py run --once                              # integrator; then --loop
7. land.py status                                  # landed, rejected, waiting
```

Not shipped (they depend on the machine, the agent engine and the accounts);
their contracts:

- **Launcher** (one for every job kind: packets, audits, seals). Inputs: job
  name, prompt file, owned paths, input packets. Refuses when the running
  provers, counted by exact session prefix, reach `prover_limit.py`; when the
  remaining quota of the account cannot finish the job; below the free-disk
  floor; when an owned path is owned by a running or queued packet; when a
  named input has not landed. Writes an alert file on refusal. It runs
  `stmt_check.py` or `axiom_check.py` on a packet only in a quiescent checkout:
  a fresh checkout of the packet's tip that no prover can write, or its
  landing worktree once the job has ended and every process of the job is gone
  (killing by working directory is not enough: a daemon can change directory);
  never in the shared prover tree, which other provers write. Refuses to
  launch when the provers' cgroup is near its memory limit or under memory
  pressure, whatever the prover limit says. The checkers require that
  nothing writes to the checked tree or its dependencies during the check.
- **Runner.** Starts the engine in the shared prover tree with subagents
  disabled, a read-only home, writable roots limited to that tree, the cache
  and the check mailbox; on exit kills the job's own process tree (its session
  or cgroup), never processes by working directory (in the shared tree that
  kills every prover and the check server), and records exit code and last
  lines. When the quota of the account
  ends, the job waits for the reset or the owner decides; the relaunch on the
  same owned paths is the one in [`packets.md`](packets.md).
- **Nightly.** Fresh clone, private empty cache, full build with the trusted
  toolchain, kernel replay, axiom scan of every module
  (`axiom_check.py --production-root-is-trusted-base`: the clone is the
  reviewed commit); writes commit, time, result and module count; a
  watchdog alerts when the last pass is older than a day. Packet code may run
  during the build (the guard is a lint), with the rights of the user that
  builds; the kernel replay accepts `sorry` (`sorryAx` is an axiom), so the
  axiom scan is the only gate against it, and code from the build could
  rewrite the scan or its answer (a fourth review did: a `@[formatter]`
  declaration, then accepted by the guard, started a process during `lake
  build` that patched the scan's driver, and the scan passed
  `theorem bad : 1 = 2 := sorry`). So isolate the replay and the scan from the
  build, which protects the checkers, the toolchain and the results: (a) build
  in a sandbox, its own user or container, no network, write access only to the
  clone and its cache; (b) start the replay only after every process of the
  build is gone (tear the container down, or kill every process of the build
  user and check that none is left); (c) run the replay and the scan as another
  user, or in a fresh sandbox, with read-only access to the build output and a
  private `TMPDIR`; the checkers, the toolchain and the results directory must
  not be writable by the build's user. This does not protect the build output:
  the replay and the scan read the `.olean` files that the build wrote, and
  code that ran during the build can rewrite them before it ends, leaving
  Lake's `.hash` files as they were (a fifth review did: a process started by
  the build replaced the `.olean` of `theorem main : 1 = 2 := sorry` by that of
  a proof of `1 = 1`, and the isolated scan passed). So every credit claim
  (project page, ledger, release) states that credit assumes no packet code ran
  during the rebuild. Only per-module sandboxed compiles, each module compiled
  in its own sandbox whose output nothing else can write, would remove that
  assumption; this repository does not provide them. Any nonzero exit of
  `axiom_check.py` fails the nightly with an alert, never a skip: exit 1 is an
  axiom outside the allowed three, exit 2 a tool error (stale build, unknown
  module, or two modules that declare the same constant, which the message
  names: `modules A and B both declare C`). With `check_duplicate_names.py` in
  the static guards the last should not occur on the campaign branch.
- **Seal step.** Replays the frozen theorem's closure first; then replaces the
  body by `by exact Provider.export x y z` (checked by
  `check_frozen_anchors.py`), submits with `--policy`, and waits for the seal
  audit and the orchestrator's approval of that tip.
