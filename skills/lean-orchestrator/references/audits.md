# Audits

Every audit is independent and refute-first: the auditor did not write the
object, edits no sources, works on a pinned commit, and tries to break the
claim. Audits name their object exactly (declaration, module, commit) and end
with a fixed verdict line. Statement-level methods are in the
`lean-statement-audit` skill; this file says which audits a campaign runs and
when.

## Kinds

**Statement audits (before proving).** Draft statements against the pinned
text: every hypothesis, quantifier order and constant dependence,
normalizations, strictness, carriers. Checks that found real defects in one
campaign:

- For a hypothesis indexed by a stage or date, ask which data of other stages
  the proof reads. Two interface gaps of this kind were found hours apart
  (in one campaign).
- A predicate defined through integrals is satisfied by nonmeasurable or
  nonintegrable functions; conclusions that use one carry the measurability
  and integrability clauses. A draft existential with such a predicate alone
  was witnessed by a nonmeasurable function.
- Compose the drafts into the frozen theorem in a transient file, inputs as
  `sorry`, so that the pieces type-check together. A universe mismatch between
  the drafts and the frozen theorem passed every statement audit and was found
  only by the prover assembling the top theorem.

**Proof audits (after landing).** For each landed source theorem: the
statement checker
([`../scripts/stmt_check.py`](../scripts/stmt_check.py)) against the draft
elaborated in a built checkout of the trusted base revision (`--draft-root`,
required: compiling the draft runs the initializers, macros and elaborators of
every module it imports, and a candidate's initializer once forged a PASS by
rewriting the checker's result file; before anything runs in the checked tree,
its Lake configuration and dependency directories must be the base's); its
MATCH means equal
types up to proofs, built from the same definitions (every package constant
reachable from the statement compared by type and value, dependencies by
`.olean`), under the same dependencies; an independent comparison with the
printed statement; axioms exactly the standard three (the checker's own scan,
not `#print axioms` in a file that imports the checked modules); and a read of the proof files for conditional helpers
posing as source theorems, shadowed definitions, unused hypotheses that make a
result vacuous, `sorry`, option overrides, `native_decide`, junk values.
Audit the argument, not only the conclusion: one prover's conclusion was right
and its written argument wrong.

**Pre-audits of conditional assemblies.** Once the last conditional theorems
of the assembly layer exist and before sealing: hypotheses verbatim drafts,
stage indices, the same constant in two places, circularity (does a premise of
the induction presuppose its conclusion at the same stage?), and whether every
premise can be supplied. Nothing is credited by a pre-audit. Here two
pre-audits (in one campaign) confirmed one unsuppliable hypothesis and found that nothing showed
the standing assumptions satisfiable: add a non-vacuity theorem (an explicit
instance of all standing assumptions) to every campaign.

**Seal audits.** After a frozen theorem's body is replaced by `by exact
Provider.export x y z`: only the body and the manifest state changed, the
binders passed are exactly the explicit binders in order (the bundled
checker enforces it), the provider proves the frozen statement with nothing
smuggled, the closure was replayed by the kernel, axioms are standard.

**Audits of the checking tools.** A checking tool is audited like a proof,
with negative tests: pairs that must differ, inputs that must be refused. The
first statement checker masked generated names with a regular expression on
printed text and deleted 57 % of one statement; a prover noticed by comparing
lengths. The rewritten checker compares expressions inside Lean; its auditor
then found three more ways to obtain a wrong MATCH, and a later review two
more: equal names with different definitions, and a checked module that
overrode `#print axioms` to forge the answer. Both are refused now (the checker
compares definitions, and its driver loads the checked modules without running
their code and returns its result on a pipe, not in a file). A further review
found two more: with the draft elaborated in the candidate, a candidate
initializer rewrote the result; and a stale `.olean` gave MATCH for a source
that had changed. So the draft is elaborated only in the trusted base, and
`lake build --no-build` must pass first. A third review forged a PASS through
the Lake configuration of the checked tree: a `require` added to
`lakefile.toml`, a path dependency inside the tree under an unchanged
`lakefile.lean`, and a `lean-toolchain` naming a directory of the candidate's
own tools each ran candidate code when the checker called `lake` or `elan`
there, and that code patched the checker's driver. So no tool runs until the
checked tree's four Lake/elan files equal the trusted base's byte for byte and
every dependency directory is the base's (all others are listed and refused);
`lean` and `lake` are the base's, by absolute path; the driver lies outside
every checked tree and is checked by hash before each run. The same review
desynchronised the static guard's scanner with escaped names (`«a"»`, `«/-»`),
hid an attribute as `«command_elab»` and code in a `throwError "…{…}"`
string; the guard now refuses whatever its lexer could read differently from
Lean. A fourth review forged a PASS again: a FIFO in place of a dependency's
`lakefile.lean` was skipped by the comparison, and a process outside the
checker wrote a Lake configuration into it when Lake opened it; without a
FIFO the same process could swap a file between the comparison and Lake's
read. Now a FIFO, socket or device anywhere in the Lake files or the
dependency trees is refused, each Lake file is read once, and Lake runs in a
private staged copy holding the compared bytes and the base's own dependency
directories, so nothing written into the checked tree after the comparison is
run. The checkers still read the checked tree's sources and `.olean` files
while they run, so they require that nothing writes to the checked tree or its
dependencies during the check: check a quiescent checkout (a fresh checkout of
the packet's tip, or a worktree whose job has ended with every process gone),
never the shared prover tree, which running provers write. The same review ran code
during `lake build` through a `@[formatter]` declaration the guard accepted;
the guard now refuses, in `@[…]` and `attribute […]`, every attribute name
outside an allow-list of plain attributes, but it checks the arguments of an
allowed attribute only against a deny-list, so `to_additive (attr :=
missing_docs_handler …)` still ran code at build time in a fifth review. That
review also forged the build output from code run during the build: the
isolated scan passed a theorem proved by `sorry` (see the principle below).

The principle, written into the scripts: the static guard is a lint, not a
security boundary, so packet code may run during any build, the nightly clean
rebuild included. `stmt_check` and `axiom_check` are sound only on a quiescent
tree built by the trusted base's Lean with a trusted Lake configuration, and
they trust the `.olean` files they load. The kernel replay accepts `sorry`
(`sorryAx` is an axiom), so the axiom scan is the only gate against it. Credit
rests on the clean rebuild in a fresh clone with the base's toolchain, its
kernel replay and its axiom scan, the replay and the scan isolated from the
build: build in a sandbox (own user or container, no network), start the
replay only after every process of the build is gone, and run the replay and
the scan as another user with read-only access to the build output, the
checkers, toolchain and results not writable by the build's user. That
isolation protects the checkers and their answers, not the build output: the
replay and the scan read the `.olean` files that the build wrote, which code
run during the build can forge. So every credit claim says that it assumes no
packet code ran during the rebuild (the guard, a lint, cannot guarantee it).
The only stronger option is compiling each module in its own sandbox whose
output nothing else can write (per-module sandboxed compiles); this repository
does not provide it. Nothing else is evidence. Ship every
checker with its negative tests and rerun them after each change. Every
recorded hash needs a script that recomputes it, or nobody can check it.

## Fixed verdict lines

Prescribe the report format literally in the audit prompt, for example a table
row per object

```text
| `name` | module | source lines | MATCH or DIFF | axioms | PASS: PROVED or FAIL or PASS as helper |
```

and the last line `VERDICT: PASS` or `VERDICT: FAIL(<list>)`. Seal audits that
wrote their verdict in three formats would have been dropped by a strict
parser; a loose parser credited a helper. Credit from the last line and from
rows whose names are draft statement names, and test the parser on all
existing reports when it changes. Match an evidence file to a theorem by what
the file is about (its file name and title), never by a mention: a status
script credited a theorem from the seal audit of its companion, which named
it; reading the computed status before publishing caught it.

## Credit

A source node is credited only when a landed theorem with the exact statement
(checker MATCH) has passed an independent audit, its premises are proved, and
it is in a commit that passed the nightly clean rebuild in a fresh clone (or
the pre-seal replay) with its kernel replay and axiom scan, isolated from the
build as above, and always on the stated assumption that no packet code ran
during the rebuild; a landing alone is not evidence.
Conditional helpers are never credited as source nodes. A credited draft whose
text changes after its audit loses the credit until re-audited (pin the
audited text by hash).
