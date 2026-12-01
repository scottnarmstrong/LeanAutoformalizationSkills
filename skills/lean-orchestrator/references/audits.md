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
normalizations, strictness, carriers. Two checks that found real defects here:

- For a hypothesis indexed by a stage or date, ask which data of other stages
  the proof reads. Two interface gaps of this kind were found hours apart.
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
([`../scripts/stmt_check.py`](../scripts/stmt_check.py)) against the draft,
an independent comparison with the printed statement, `#print axioms` exactly
the standard three, and a read of the proof files for conditional helpers
posing as source theorems, shadowed definitions, unused hypotheses that make a
result vacuous, `sorry`, option overrides, `native_decide`, junk values.
Audit the argument, not only the conclusion: one prover's conclusion was right
and its written argument wrong.

**Pre-audits of conditional assemblies.** Once the last conditional theorems
of the assembly layer exist and before sealing: hypotheses verbatim drafts,
stage indices, the same constant in two places, circularity (does a premise of
the induction presuppose its conclusion at the same stage?), and whether every
premise can be supplied. Nothing is credited by a pre-audit. Here two
pre-audits confirmed one unsuppliable hypothesis and found that nothing showed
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
then found three more ways to obtain a wrong MATCH, now refused. Ship every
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
existing reports when it changes.

## Credit

A source node is credited only when a landed theorem with the exact statement
(checker MATCH) has passed an independent audit and its premises are proved.
Conditional helpers are never credited as source nodes. A credited draft whose
text changes after its audit loses the credit until re-audited (pin the
audited text by hash).
