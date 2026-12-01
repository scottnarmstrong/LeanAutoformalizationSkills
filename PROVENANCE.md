# Provenance and adaptation

This collection is a Lean-focused export of a private instruction collection.
Its original Git history and private project records are not distributed.

The export retains Lean workflows and their supporting scripts, tests, assets,
and references, plus the source-level proof dependency graph workflow. It
omits manuscript-writing and website skills. The project-specific workflow
router was renamed to `lean-workflow` and rewritten for general Mathlib/Lake
projects.

Personal references, private project names, workstation paths, internal
incident histories, and project-specific profiling numbers were removed.
Detailed transferable proof patterns were retained or rewritten into neutral
examples. Carrier choices, build policies, module-system adoption, agent
configuration, and registry requirements are conditional on the target project.
Source-to-statement audits, frozen declarations, draft quarantine, unique
characterization, provider sealing, axiom checks, and independent review remain
part of the formalization workflows.

The repository verifier was adapted to the standalone layout. The installer
and its tests were added for reproducible local setup. Existing graph,
frozen-anchor, module-layout, and line-counting helpers were retained with
portable metadata and descriptions.

Independent review also exposed two gaps in the frozen-anchor checker. The
export now enforces draft-provider quarantine and uses raw-byte hashes for
frozen files and definition closure, with dedicated regression tests for
provider bypasses and line-ending changes. Repository scrub patterns can be
supplied from an external file without embedding private names in the export.

The `lean-orchestrator` build-and-landing pipeline, packet, audit and
project-page references, and the scripts `stmt_check.py`,
`check_duplicate_names.py`, `scripts/pipeline/` and the seal-body rule of the
frozen-anchor checker come from a later campaign that landed about 450,000
lines of Lean (about 75,000 of them ported from an earlier development) in two
days with up to 22 provers. Its findings ledger was triaged into general
lessons; machine paths, accounts, quota tooling, project names and manuscript
content were removed. Unlike the earlier import, whose profiling numbers were
removed, this campaign's measured pipeline numbers are kept, dated, as one
campaign's worked example, without project identifiers. An independent review
of the first version led to the statement checker's comparison of definitions
and its separate driver process, the approval files of the landing queue, and
the shipped static guards and axiom scan. A second review led to the
required trusted base for drafts (`--draft-root`), the driver's result on a
pipe instead of a file, the stale-build check, word matching anywhere in the
static guards, and the refusal of symbolic links. A third review led to
the comparison of the Lake configuration and (with `--trusted-base`; with
`--trusted-rev` a dependency directory need only lie outside the checked tree)
the dependency directories with the trusted base before any tool runs in a
checked tree, the base's `lean` and `lake` by absolute path, the driver's hash
check, a guard lexer that refuses what it could read differently from Lean,
and the statement that the guard is a lint and credit rests on the clean
rebuild. A fourth review led to the refusal of FIFOs, sockets and devices in
the Lake files and dependency trees, Lake run in a private staged copy of the
compared files, the driver given to Lean on standard input, the quiescence
condition for checked trees, the isolation of the nightly's replay and axiom
scan from its build, replace refs ignored by every git call, and an allow-list
of plain attribute names in the static guards. A fifth review forged the build
output from code run during the build, and the isolated scan passed a theorem
proved by `sorry`; the texts now say that the replay and the scan read the
`.olean` files that the build wrote, so their isolation protects the checkers
and their answers but not the build output, and that credit always assumes
that no packet code ran during the rebuild. The only stronger option,
per-module sandboxed compiles whose output nothing else can write, is one this
repository does not provide. The same review showed that the arguments of an
allowed attribute are checked only against a deny-list, which the texts now
say, and led to a test for symbolic links in compared dependency trees. Each
script is configured by arguments or a JSON file and ships with tests that run
on toy Lake packages.

Public-source attributions are in [SOURCES.md](SOURCES.md). Adapted MIT
material is identified inline and in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
References to the Apache-2.0 Lean-team workflow collection remain attributed;
its license is included in [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt).
The original portions of this collection are licensed under CC BY 4.0 (see
[LICENSE](LICENSE)); third-party portions retain their own notices and license
terms.
