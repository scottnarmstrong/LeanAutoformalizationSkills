# Build-and-landing pipeline

How to let many provers write Lean at once without compile slots or a landing
backlog becoming the bottleneck. The design below landed about 450,000 lines
of Lean in two days with up to 22 provers on one 16-core machine, after an
earlier campaign on the same machine stalled on both. Scripts:
[`../scripts/pipeline/`](../scripts/pipeline/) (configuration in one JSON
file, [`pipeline.example.json`](../scripts/pipeline/pipeline.example.json)).

## The design in one paragraph

Every prover works in its own git worktree of the campaign branch. All
worktrees share one Lake artifact cache, so a module compiled anywhere is
compiled once. Provers check single files against a warm Lean server, not with
`lake build`. When a packet is finished it is submitted to one queue. One
integrator merges queued packets into a candidate, builds only what changed,
runs the guards and the axiom check, and only then moves the branch and
publishes. Nobody else writes the campaign branch, and nobody builds the whole
project except the integrator and the nightly clean rebuild. A machine-wide
compile gate bounds the compilers, its log measures the waits, and the number
of provers is set from those measurements.

## Parts

**Worktrees on the built branch** (`worktree.py new|sync|remove`). A new
worktree is cut from the campaign branch and links the prebuilt dependencies
read-only; with the shared cache it starts fully built (0.4 s, no disk). The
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

**Warm check server** (`lean_check.py daemon|check|restart`). One daemon per
worktree runs `lake serve`; `check FILE` re-elaborates one file in about a
second (`lake lean`: 3–6 s; `lake build` far more), `--goals L:C` prints a
goal. It never builds imports: if they are stale it names the one `lake build`
to run. Server checks bypass the compile gate, so bound them by open files and
memory per worktree (here 2 files, 5 GB). The runner stops every process whose
working directory is the worktree when the prover exits. Do not use `lean
--incr-load` as a substitute: it crashed in the setups tried here.

**One landing queue, one integrator** (`land.py submit|run|status`). `submit`
checks that everything the worktree changed lies in its owned paths, commits it
on the packet branch and queues the tip. Submission is gated on the
orchestrator's review: the script that reviews prints `REVIEW_OK NAME` and the
submit runs only on that line, never as a second command on the same line.
The orchestrator's own submissions name their paths like any packet. `run`
merges queued packets (FIFO; an interface packet alone and first) into a
candidate in the integration worktree, then:

1. static guards (run from the trusted base revision, not from the candidate);
2. `lake build` of the changed modules and their dependents only;
3. zero warnings (warnings of cached modules are read from their trace);
4. axiom check of the changed modules (standard axioms only);
5. on any failure, drop the responsible packets and retry the rest;
6. regenerate the project page, record the landing, fast-forward and push.

The branch moves only after verification, so a kill at any point leaves the
branch and the queue as they were. Two simultaneous builds of an uncached
module both compile; the integrator builds once, before the branch moves.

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
integrator, a JSON line per compile. A private copy of the toolchain (own
`lake`, gated `lean`, symlinks for the rest) gives the campaign its own gate
without touching a shared one. `compile_report.py --since 30m --json` gives
p90 slot wait and wait/run; `prover_limit.py` turns them and the load into the
number of provers (levels in a JSON file; here 22, 18 or 14). The launcher
counts running provers by exact session prefix, never by substring, and refuses
at the limit. The bash gate in [`../assets/lean-compile-gate.sh`](../assets/lean-compile-gate.sh)
is the minimal version without measurement.

**Nightly clean rebuild and replay.** Every night, and before every seal:
build the branch in a fresh checkout with a private empty cache, run the full
axiom sweep and the kernel replay, and record commit, time and result for the
project page. Landing checks do not replay the kernel; the nightly does. A seal
is submitted only after a replay of its closure passes.

**Alerts.** Every loop that can stop (branch sync, integrator, page refresh)
writes an alert file that the orchestrator's wait loop reads. A branch sync
stopped silently for 90 minutes before this rule.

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

## Measured numbers of this campaign

| Quantity | Value |
|---|---|
| Lean landed | 453,388 code lines, 3,578 files, in about two days |
| Landings / packets | 316 landings carrying 360 packets in the 10 hours the landing record covers; 2 packets dropped by the integrator |
| Integrator time per landing: merge, guards, build, axioms, publish (p50 / p90 / max) | 17 s / 33 s / 336 s (max: one changed definition file, 270 dependents rebuilt) |
| Queue wait (p50 / p90); submit to landed (median) | 12 s / 20 s; 29 s |
| Modules compiled per landing (p50 / p90) | 0 / 6: the cache served the rest |
| Largest single landing | 430 ported files, 57k lines, 33 s |
| Compiles through the gate | 11,026; wait/run 0.069; p90 slot wait 0.02 s |
| Provers on 7 slots | 22, p90 wait 0 s over 30 minutes |
| New worktree | 0.4 s, no disk |
| Nightly (clean build, replay of 512 modules) | about 15 minutes, at low priority, landings continuing |
| Shared cache | 9.8 GB |

The target of at most 1.1 compiles per unique input was not met (1.79): the
nightly clean builds and failed compiles count, and continuation packets
recompiled their own files. Measure it from the gate log before claiming it.

## Setup checklist

1. Prebuild dependencies once into a read-only directory; private toolchain copy
   with the gate; shared cache directory; `pipeline.json`.
2. Integration worktree; bootstrap commit (manifest, guards); first landing.
3. One prover launch tested end to end on a trivial packet (runner, sandbox
   writable roots, check daemon, submission) before launching many.
4. Nightly job; alert files; page refresh on a timer; disk floor in the
   launcher.
