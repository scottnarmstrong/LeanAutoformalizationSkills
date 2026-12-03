# Packets

A packet is one bounded proof job: one prover, owned directories in the shared prover tree,
one goal, one handoff. This reference collects what made packets finish rather
than stop.

## Cutting a packet

- **Size to the engine.** One printed paragraph, one clause, or one mechanism
  per packet. In one campaign, a packet asking for a whole subsection produced
  two helpers and stopped; the same content cut into four packets by mechanism
  finished, the first in 12 minutes. Say "do not stop early" and give a time budget.
- **Copy targets from the pinned text** at quoted lines, never from memory. If
  the source uses notation macros, give agents a generated copy with the macros
  written out and the same line numbers; a written warning about a macro did
  not stop three misreadings.
- **Owned directories.** Each packet owns new directories (or new files) and
  edits nothing else. New lemmas go in new files; landed files that others
  import are not edited. Ported code is copied with a provenance line in the
  module docstring and re-read against its new statement; the archive is never
  imported.
- **No sibling overlap.** Before launching, compare the new packet's owned
  paths, target names and goals with every running and queued packet, not only
  with landed work. Give each theorem name to one packet. The launcher refuses
  a packet whose owned path is owned by a running one. Helper names get a
  packet prefix; the duplicate-name guard
  ([`../scripts/check_duplicate_names.py`](../scripts/check_duplicate_names.py))
  runs at submission, after the merge.
- **Order by dependency.** A packet names the packets it needs; the launcher
  waits for the landing queue and refuses while a named input is unlanded. A
  packet launched minutes before its input lands stops for nothing.
- **Reuse frozen definitions.** Never re-declare a definition under another
  name or copy its body; if the body is not exposed, ask for `@[expose]` in
  the handoff and state results over the existing definition.

## Conditional theorems

When a target needs results that are not proved yet, the packet proves a
conditional theorem under a distinct name (`X_of_inputs`), never the source
theorem with extra premises.

- List every premise by the draft statement it copies, verbatim, written out
  in the theorem, and state the conclusion as the draft's text verbatim; never
  hide one in a `def … : Prop`. This made one campaign's endgame mechanical:
  the last 22 exact statements, three providers and three seals took 20
  minutes once the conditional theorems existed.
- Say where each premise is used, and before launch read the proof's citations:
  every cited result is landed or in the list.
- **Producer check.** Before a conditional theorem lands, check that the
  producer of each premise can prove it from what it will have at that point:
  the same indices, the same constants, the object not yet constructed. A
  premise about a later stage than the producer reaches, or one that assumes
  the object being constructed, compiles and lands and is found only when
  someone tries to discharge it.
- Drafts (`by sorry` statements) live outside the package and are elaborated
  with `lake lean`; the guards reject unregistered `sorry` inside it.
- Run the assembly packets early, on drafts: an assembly of the top theorem
  from its draft inputs found a missing clause and two missing drafts before
  any input was proved, for the price of one packet.

## Amendments

- If a conditional packet cannot derive its target from the producer's
  statement although the source's proof gives it, ask the producer packet for
  the stronger form its proof gives, and restate the conditional theorem.
- A packet that ran for hours, or was restarted after a quota stop, is synced
  to the current branch before it continues; its handoff states the base
  commit. Definitions that running packets import change only when necessary,
  and the affected packets are listed first.
- An amended packet is relaunched under a new name with the landed names it
  must use in its prompt.

## When stopping is allowed

Stop only when all targets are proved and build with zero warnings, at the
budget, or for a false or unprovable statement, with the exact obstruction (a
counterexample or the missing hypothesis). Not stopping conditions:

- a mismatch in an input's form (stage, index, σ-algebra level, normalization):
  that is a lemma to prove;
- an obstruction of the prover's own route: the orchestrator re-derives every
  "cannot be proved in this order" claim before touching a statement (one
  vanished with a different witness);
- an input still in the queue.

A refutation in Lean of an internal interface is a good outcome: keep the
counterexample with the handoff, and repair the interface before anything
depends on it. Audit the argument separately from the conclusion before
recording a ruling.

## Handoff (final message, at most 40 lines)

Files; base commit; each target PROVED or NOT with its exact name; `#print
axioms` of each; build commands and results; lines of code; what was ported and
from where; uncertainties; suspected source errors with quoted raw text;
pipeline problems met (slow checks, cache misses, gate waits) with times.

## Prompts and launch

- Write prompts with quoted heredocs (`<<'EOF'`); unquoted ones execute
  backticks and drop words.
- Prompts name the branch commit for the source and ledgers; in one campaign
  an agents' clone was hundreds of commits behind.
- A rule in the prompt and the guard that enforces it must be the same text:
  generate the prompt's list of forbidden tokens from the guard configuration
  (`static_checks.py --print-tokens`).
- Enforce by configuration, not by text (the runner contract in
  [`build-and-landing-pipeline.md`](build-and-landing-pipeline.md)): a prover
  spawned subagents in spite of the brief and died on the account limit.
- One launcher for every job kind (packets, audits, seals), with the same
  limit check and relaunch rule: a seal audit killed at launch by an account
  limit was relaunched by hand because the relauncher knew only packets.
- Test the launch line once on a trivial packet; a quoting error in a sandbox
  option killed every job at start.

## Relaunch after a stopped job

A job that stops mid-packet (for example at the account's usage limit) ends
with a one-line message. Detect it from the exit code and the last lines. Do
not launch a job that the remaining quota cannot finish. When the quota of the
account ends, the job waits for the reset or the owner decides. To continue:
leave the shared prover tree as it is (`pool.py sync` keeps owned files),
append a continuation note ("the previous run stopped; check the files in your
owned directory, keep what is right, continue"), and relaunch in the shared
tree on the same owned paths, at most a few times.
