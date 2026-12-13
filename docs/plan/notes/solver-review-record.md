# Solver review record

Work in progress against [the full checklist](solver-review-checklist.md).
Baseline `74c93d269`, solver through `20c0cbec1`. The [C review](solver-review-c.md) adds fresh evidence through `592bc8ba5`
and kernel counts at `040cf91ff`. The inventory is a work queue.
The review now includes the [hardware routing diagnostic](solver-review-hardware-routing.md)
and a [frozen synthetic evaluation](../../../bench-results/solver-review-c/joint/generated-routing-holdout/README.md).
Neither comparison met its acceptance criterion for lazy routing.
Whole-system ranking and independently sourced held-out families remain open.

## Scope and coverage

Run `python3 scripts/solver-review-inventory.py > /tmp/solver-members.tsv`
at the root. The first column identifies the inventory. A candidate row also
gives line numbers in `auto.rs`. The script compares exact spellings and
multiplicity using current Rust formatting. Changes in syntax, macro expansion,
conditional compilation, nonliteral labels and wrappers require source review.
The independent section 11 snippet also returned 27 crates and 2,351 baseline files and 2,353 after adding both diagnostics. The two C examples bring the inventory to 2,355. A adds `tests/finite_review.rs` for 2,356. The current inventory
reconciles 2,358 Rust paths and 17 session command variants. The
checker also validates this table’s named denominators and bounds
the reviewed numerators by those counts.

| Inventory | Names matched | Fully reviewed |
|---|---:|---:|
| DispatchRoute | 12/12 | 0/12 |
| route | 45/45 | 0/45 |
| Construct | 11/11 | 0/11 |
| CheckResult | 3/3 | 0/3 |
| UnknownKind | 7/7 | 0/7 |
| BitLoweringMode | 3/3 | 3/3 |
| ModelPreference | 3/3 | 3/3 |
| RouteOutcome | 3/3 | 3/3 |
| DeclineReason | 6/6 | 0/6 |
| Budget | 10/10 | 0/10 |
| VerifierRejected | 11/11 | 0/11 |
| UnsupportedDetail | 5/5 | 0/5 |
| command | 32/32 | 0/32 |
| ScriptCommand | 17/17 | 0/17 |
| Sort | 10/10 | 0/10 |
| TermNode | 8/8 | 0/8 |
| Op | 82/82 | 0/82 |
| TrustId | 15/15 | 0/15 |
| ProofFragment | 65/65 | 0/65 |
| Evidence | 72/72 | 0/72 |
| EvidenceCheck | 3/3 | 0/3 |
| NoCheckReason | 4/4 | 0/4 |
| PortableArtifact | 2/2 | 0/2 |
| population | 37/37 | 0/37 |
| crate | 27/27 | 0/27 |
| file | 2358/2358 | 0/2358 |

The 12 DispatchRoute members are included in the 45 wire labels. The remaining
33 come from declare_routes!. Another 36 string literals appear directly in
recording calls in auto.rs. This lower bound on extra names misses, for example,
`aufbv-online-cdclt` exercised by the route_trace integration test.
Dropping everything outside Route::ALL would discard real decisions.

All 37 parity lists have 200 distinct paths each. Across lists there are
7,383 distinct paths in 7,400 rows. The 17 repeats are shared by FP and
FP-fullspan. Keep separate per-list results and group duplicates together
before any data split. Content hashes, generator families
and declarations require a separate check. No benchmark input was read for this count.

The [presolve release archive](../../../bench-results/solver-review-c/joint/small-array-source-replay/presolve-final-release-pairs.jsonl.gz)
contains 221 input blocks. Re-running the strict route and outcome
readers observes 30 of the 45 registered route labels and 20 additional
labels outside the two registries. The attributed trials exercise all
three result kinds and all three route outcomes, two of seven unknown
kinds, four of six decline reasons, two of ten budget reasons, three
of five unsupported details, and zero of eleven verifier rejections.
These are observed categories in this archive. The completion criteria
for their producers, consumers and evidence paths remain open.

The release command matrix checks 96 observations over 32 keywords.
Its historical capture remains pinned. Two expected deltas reflect
the command-point get-option implementation in ADR-8502. The current
wheel reproduces every remaining observation and both accepted deltas.
Negative controls reject an obsolete get-option response, a stale
session-command denominator, a missing evidence row and a reviewed
count above the file inventory.

### SMT-LIB catalog and input coverage

The [scoped string retry controls](../../../bench-results/solver-review-c/joint/small-array-source-replay/scoped-source-retry-controls.json.gz)
compare the release base with an [experimental scheduling patch](../../../bench-results/solver-review-c/joint/small-array-source-replay/scoped-source-retry-candidate.patch).
All four SAT controls returned SAT and passed packed source replay in
both runs per build. All three UNSAT controls retained their decision.
The selected controls cover verdict retention. The patch's entry trace
can precede the expired-deadline check, and that ordering needs correction
before a broader candidate run.

The [221-input packed-source replay release sweep](../../../bench-results/solver-review-c/joint/small-array-source-replay/packed-source-replay-release-221.jsonl.gz)
records four blocks per input at `8dbe0764e`, with source-word and packed-source
checks enabled. All four blocks agreed on the outcome category for each input.
There were 72 inputs with flat SAT replay, seven with source-word SAT replay,
110 with unchecked UNSAT, 17 unknown and 15 front-door refusals. Packed replay
passed in every block on 13 SAT inputs, all of which also passed flat replay.
The 15 refusals comprise three scripts with multiple checks and 12 parser
refusals. No packed replay rejection was recorded. This measures coverage at this
revision and provides no training approval.

The [first recovered QF_BV decision](../../../bench-results/solver-review-c/joint/small-array-source-replay/historical-qfbv-sage2-10451.json)
compares the September and December release binaries on identical
`Sage2/bench_10451.smt2` input bytes. September returned unknown in
24.88 seconds and December returned SAT in 7.54 seconds. A separate
December evidence run replayed the model against a fresh source parse.
The trace repeat emitted the same 2,431,260 CNF variables and 9,253,921
clauses in both arms. SAT search used 19.11 seconds before the September
timeout and 2.24 seconds for the December solution. This localizes the
measured difference to search timing on this input. A clean before/after comparison of the phase-snapshot fix `60e23fa39`
and its immediate parent returned watchdog-triggered unknown twice before
the fix and SAT twice after it. The fixed runs spent 2.23 and 2.29 seconds
in SAT search. This isolates the change for this input. The completed 200-file QF_BV sweep recovered one decision, moving from
186 to 187 decisions. The strict caller-wall PAR-2 fell from 4.0311 to
3.5843 seconds. All 186 joint decisions agreed, and the median wall ratio
on those decisions was 0.9731. There were 14 and 13 overruns respectively,
with no late decisions. The [paired output](../../../bench-results/solver-review-c/joint/small-array-source-replay/historical-qfbv-september-december.jsonl.gz)
and [verifier output](../../../bench-results/solver-review-c/joint/small-array-source-replay/historical-qfbv-summary.txt)
record the complete result.

The completed 200-file QF_SLIA sweep returned 193 decisions in September
and 194 in December, with no opposing verdicts. Both arms returned
three decisions after the 24-second wall budget. Strict PAR-2 fell
from 2.7796 to 2.5368 seconds, while joint-decision median wall time
rose 1.94%. Median peak RSS rose from 19,822 to 21,680 KiB and the
maximum fell from 856,540 to 799,900 KiB. The [paired output](../../../bench-results/solver-review-c/joint/small-array-source-replay/historical-qfslia-september-december.jsonl.gz)
and [summary](../../../bench-results/solver-review-c/joint/small-array-source-replay/historical-qfslia-summary.txt)
retain both arms. The only changed verdict is an [uncertified UNSAT](../../../bench-results/solver-review-c/joint/small-array-source-replay/historical-qfslia-uncertified-recovery.json)
through the string gate on `str_replace_all62.smt2`. The input declares
unknown and the source evidence run reports an unfaithful subject.
A separate [source length check](../../../scripts/solver-review-qfslia-length-conflict.py)
verifies the pinned input directly. The activated concatenations force
the sink to contain a literal of length at least 51, while the source
requires its length plus another nonnegative length to be less than 40.
The source contradiction supports the verdict. The generic evidence
route still lacks a certificate bound to the source.

The [complete QF_LIA capture](../../../bench-results/solver-review-c/joint/small-array-source-replay/historical-qflia-september-december.jsonl.gz)
and [verifier summary](../../../bench-results/solver-review-c/joint/small-array-source-replay/historical-qflia-summary.txt)
cover 200 inputs per arm. Both builds decided 118 inputs, with 117 agreeing
joint decisions, one SAT gain and one SAT loss. Strict caller-wall PAR-2
fell from 20.6308 to 20.5827 seconds and overruns fell from 70 to 38.
Total CPU fell from 2,025.54
to 1,894.62 seconds, while median peak RSS rose from 12,886 to 15,290 KiB
and maximum peak RSS rose from 1,920,324 to 3,837,056 KiB. The median
December-to-September wall ratio for joint decisions was 1.0367. The
new SAT slot on `prp-0-47.smt2` has the historical verdict evidence only.

The [early QF_LIA timing repeat](../../../bench-results/solver-review-c/joint/small-array-source-replay/historical-qflia-slow-pair-repeat.json)
retested a pair that initially took 11.95 seconds in September and
14.08 seconds in December. Four alternating, CPU-pinned trace runs
all used the LIA simplex route and returned SAT in 16.71–16.97
seconds across both builds. The controlled repeat did not reproduce
the original timing difference.

A [QF_LIA scheduling deadline control](../../../bench-results/solver-review-c/joint/small-array-source-replay/historical-qflia-deadline-sensitivity.json)
started from a September SAT and December unknown pair at 24 seconds.
Two uncontended-by-the-diagnostic repeats per build returned unknown.
Both builds returned SAT with a 48-second budget. Those extended
wall times are diagnostic because part of the September run overlapped
another probe on the pinned CPU. December's short trace identifies
integer model reconstruction at deadline exhaustion. The historical
pair remains a scored loss, with a deadline-sensitive repeat.

To verify the archived QF_BV receipt, extract the [corpus manifest](../../../bench-results/solver-review-c/joint/small-array-source-replay/historical-parity-corpus.json.gz)
as `corpus-provenance.json` and the paired output as `outcomes.jsonl` in a
fresh directory. Save `c1d6db6fe:bench-results/parity-lists/QF_BV.txt`
as `list`, then run `python3 scripts/solver-review-historical-parity.py QF_BV RUN_DIRECTORY`
with the recorded corpus paths mounted. Verification rehashes the
source bytes and reproduces the archived summary.

A [late QF_SLIA SAT pair](../../../bench-results/solver-review-c/joint/small-array-source-replay/historical-qfslia-late-source-probe.json)
exceeded the 24-second caller budget in both releases. The December
trace repeat took 24.32 seconds. The source-string probe used 24.1185
seconds and returned no verdict, and the integer blast ladder then
returned SAT in 25.6 milliseconds. This identifies where the measured
time went. The probe's deadline behavior and an earlier route to the
integer query remain open.

A [seven-input diagnostic](../../../bench-results/solver-review-c/joint/small-array-source-replay/historical-qfslia-string-budget-diagnostic.json)
gave the first source-string attempt 100 milliseconds and supplied
the remaining request time to the packed solver. All paired verdicts
agreed. The three late SAT controls fell from 24.13–24.32 seconds
to 0.18–0.30 seconds. The remaining watchdog-triggered unknown
did not enter the source-string probe in either arm. The partial
traces attribute about 16 seconds to two long LIA DPLL attempts
and 7.24–7.36 seconds to integer blast. Both show two parse stages.
The trace gives timing and order but lacks the lowered query identities
needed to establish whether those attempts repeat equivalent work.
Evidence repeats for the four SAT results that moved before the wall
deadline in the larger sweep carried models and reported an unfaithful
subject. The generic checker withholds replay when the string query
has only a packed view and no source-length certificate. A diagnostic
decoded both declared words in all four packed models and passed
them to the general source evaluator. The models for indices 84
and 86 passed. A diagnostic exposing the existing evaluator's
tri-state outcome returned unsupported for indices 83 and 85.
No evaluated source assertion was reported false. The bounded
source replay API declined all four. The two unverified
SAT witnesses require triage before a routing change. A scratch diagnostic with a depth cap of
1,024 and a 32 MiB process stack replayed all four decoded models
against the original assertions. The shipped evaluator still stops
at depth 256. The result isolates depth as the limitation of this
diagnostic path and supplies no rationale to raise the production
stack budget. A second scratch evaluator used an explicit stack
and reused the same operator evaluation. It replayed all four models
with the recursive cap still at 256, rejected a missing binding, and
returned false when an impossible source assertion was added. Its
scope excludes regular-expression membership. All 121 existing parser-library tests passed on the scratch patch. The result supports a
bounded-stack replay design and leaves the shipped checker unchanged. A subsequent scratch run
bounded pending nodes, intermediate word length and string work. It
reused the existing bounded regex matcher and checked matching,
nonmatching and oversized witnesses. All four source models still
replayed, and the missing-binding and false-assertion controls held.

The [paired CLI smoke](../../../bench-results/solver-review-c/joint/small-array-source-replay/packed-source-replay-route-pairs-smoke.json)
uses `route_pairs --source-packed FILE TIMEOUT_MS`. It records the
original-source result and replay cost separately from flat model replay.
All four source checks passed. The default invocation retained its
previous JSONL schema. A rejected source replay fails the opt-in
validator and cannot qualify as feedback evidence. The cap was tested on this selected cohort
and remains outside the shipped policy.

The [full 200-input intervention](../../../bench-results/solver-review-c/joint/small-array-source-replay/qfslia-full-string-budget-pairs.jsonl.gz)
improved strict PAR-2 from 2.8853 to 2.3738 seconds. Four SAT decisions
moved inside the wall budget, but two in-budget UNSAT decisions became
unknown. There were no opposite decisions. The [summary](../../../bench-results/solver-review-c/joint/small-array-source-replay/qfslia-full-string-budget-summary.json)
captures the losses and the recovered timing slots. The candidate fails
decision retention. Keep the shipped source-probe policy.

A [follow-up retry diagnostic](../../../bench-results/solver-review-c/joint/small-array-source-replay/qfslia-source-string-retry-diagnostic.json)
tries the source route briefly, offers the packed solver the remaining
request time, then retries the source route if the packed result remains
unknown and time is left. All ten focused verdict pairs agree. The
three previously lost UNSAT controls return in budget, though each
takes longer than baseline. The four late SAT controls still move
inside the budget. The [completed 200-input repeat](../../../bench-results/solver-review-c/joint/small-array-source-replay/qfslia-full-string-retry-pairs.jsonl.gz)
retains all decisions and reproduces the four deadline recoveries.
Its [summary](../../../bench-results/solver-review-c/joint/small-array-source-replay/qfslia-full-string-retry-summary.json)
reports strict PAR-2 of 2.8831 versus 1.9449 seconds. The median
wall ratio on jointly timely decisions is 0.9980. The [50-input
parser-selected repeat](../../../bench-results/solver-review-c/joint/small-array-source-replay/qfslia-source-route-retry-pairs.jsonl.gz)
also retains all decisions and lowers strict PAR-2 from 11.3502 to
10.6390 seconds. The [registered verifier](../../../bench-results/solver-review-c/joint/small-array-source-replay/qfslia-source-route-retry-summary.json)
still declines to accept the run because 11 watchdog trails in each
arm lack a completed source-string event. Those binaries predate the
new route-entry marker.

The [instrumented 50-input repeat](../../../bench-results/solver-review-c/joint/small-array-source-replay/qfslia-source-route-entry-retry-pairs.jsonl.gz)
uses one published base and the rebased retry patch. Both arms log source
entry on every input, including all 22 watchdog traces. The [verification
summary](../../../bench-results/solver-review-c/joint/small-array-source-replay/qfslia-source-route-entry-retry-summary.json)
passes the registered decision-retention and coverage checks, with strict
PAR-2 of 11.2910 versus 10.6334 seconds. The result qualifies this patch for
review on the measured workload. The trace watchdogs and source replay
admission limits remain relevant to any default routing decision.

A [221-input mixed-theory CLI repeat](../../../bench-results/solver-review-c/joint/small-array-source-replay/qfslia-retry-mixed-release-summary.json)
used the same two instrumented binaries and a three-second solver budget.
All paired verdicts matched: 110 UNSAT, 79 SAT and 32 unknown. Neither
arm gained or lost an in-budget decision. Strict PAR-2 was 0.9282 versus
0.9294 seconds. The [pair capture](../../../bench-results/solver-review-c/joint/small-array-source-replay/qfslia-retry-mixed-release-pairs.jsonl.gz)
contains CLI verdicts and wall timing without model or proof replay.

The [24-input Woorpje holdout](../../../bench-results/solver-review-c/joint/small-array-source-replay/qfslia-woorpje-budget-holdout.json)
returned 23 matching SAT decisions and one matching unknown. The
[paired output](../../../bench-results/solver-review-c/joint/small-array-source-replay/qfslia-woorpje-budget-pairs.jsonl.gz)
passes the [registered score check](../../../bench-results/solver-review-c/joint/small-array-source-replay/qfslia-woorpje-budget-summary.json)
with strict PAR-2 of 2.2664 versus 2.2628 seconds. No trace entered
the source-string route. This checks behavior outside the target
path and supplies no evidence about applying the cap on the path
it changes.

The [50-input parser-selected evaluation](../../../bench-results/solver-review-c/joint/small-array-source-replay/qfslia-source-route-evaluation-summary.json)
also rejects the cap. The [paired traces](../../../bench-results/solver-review-c/joint/small-array-source-replay/qfslia-source-route-evaluation-pairs.jsonl.gz)
show one baseline UNSAT becoming unknown and a strict PAR-2 increase
from 11.3036 to 11.5823 seconds. Eleven baseline watchdog trails omit
the source attempt's terminal marker. Parser admission alone cannot
establish an observed route entry in those executions. A [debug-build watchdog repeat](../../../bench-results/solver-review-c/joint/small-array-source-replay/qfslia-source-route-entry-watchdog-panel.jsonl.gz)
with the explicit entry marker used a three-second solver budget on
those same eleven subjects. Every repeat hit the watchdog and retained
the source-string entry event. The repeat verifies the marker on the
interrupted path.

The [catalog census](../../../bench-results/solver-review-c/joint/small-array-source-replay/smtlib-catalog-census.json)
records the published table of 25 logic definitions and the separate
index of nine theories. The language page lists SMT-LIB 2.7 releases.
The logic index describes its list as incomplete. It also names
higher-order syntax through the HO-Core theory, which needs its own
support review. [Logic index](https://smt-lib.org/logics.shtml),
[logic definitions](https://smt-lib.org/logics-all.shtml),
[theory index](https://smt-lib.org/theories.shtml),
[language releases](https://smt-lib.org/language.shtml).

A lexical census of the 1,702 tracked SMT-LIB files skips comments,
strings and quoted symbols when it looks for ordinary top-level
`set-logic` declarations. One tracked file has no such declaration.
Seven of the 25 catalog names have no tracked declaration, and seven
have no pinned population under the same name. Those are different
sets. The release Python wheel accepts all 25 logic names in a
session with an empty check. This tests name recognition. Theory
semantics, nonempty decisions, replay and proof coverage remain open
for each fragment that did not already have its own controls.

The 37 pinned lists name 20 of 56 archived QF_BV top-level family
labels directly. Six of those also appear under other logic labels,
and eight more QF_BV families have exact names that occur only under
another logic label. This is only a path-based exposure screen. It
does not establish independence for the remaining families or check
semantic duplicates. Related generators and representations still
need grouping before any held-out policy trial.

### Nonempty controls for catalog gaps

The [control receipt](../../../bench-results/solver-review-c/joint/small-array-source-replay/smtlib-logic-gap-controls.json)
covers the union of the two catalog gap lists. Each of the 11 logics gets
one SAT and one UNSAT query with a nonempty assertion set and an explicit
source justification. Replay the receipt with
`python3 scripts/solver-review-logic-controls.py` using the release wheel.
The checker rejects changed source digests, missing cases, changed
solver results, failed model replay and changed proof availability.

The Python session entry point matched all 22 recorded single-result
outcomes and typed reasons on the same release wheel. The verifier
requires exactly one check response for each accepted script. Session
model replay and proof export are separate checks.

The wheel decides 19 controls as expected, and all nine SAT models
replay. Three of ten UNSAT results export Alethe. The two QF_EIA cases
reach an unsupported operator error for standard binary integer
exponentiation, even though the logic name is accepted. The SAT UFLRA
case gives an incomplete result because the instantiations cannot
establish the universal function interpretation. Its contradiction
is decided. These controls leave full-logic coverage open.
[SMT-LIB Ints declaration](https://smt-lib.org/theories-Ints.shtml)

## Dependency map

Derived from `cargo metadata --format-version 1 --no-deps`. Each row points
to internal normal dependencies. Names omit the axeyum prefix. A question
mark denotes an optional edge. Build and development edges remain open.

| Caller | Dependencies |
|---|---|
| aig | — |
| arith | — |
| bench | cnf, ir, query, rewrite, scenarios, smtlib, solver |
| bv | aig, ir |
| cas | arith, ir |
| cnf | aig |
| egraph | — |
| evm | ir, property, solver |
| fp | arith, ir |
| ir | arith |
| lean-import | lean-kernel |
| lean-kernel | — |
| machine | — |
| machine-evidence | ir, machine, solver |
| property | ir, property-macros, solver |
| property-macros | — |
| py | aig, bv, cas, cnf, egraph, fp, ir, lean-import, lean-kernel, machine, query, smtlib, solver |
| query | ir |
| rewrite | ir |
| scenarios | ir, query |
| search | cas, cnf |
| smtlib | fp, ir, strings |
| solver | aig, arith, bv, cas?, cnf, egraph?, fp?, ir, lean-kernel?, query, rewrite, smtlib?, strings? |
| strings | ir |
| verify | ir, property, smtlib, solver, verify-macros |
| verify-macros | — |
| wasm | arith, cas, cnf, fp, ir, lean-import, query, smtlib, solver |

## Runtime map and evidence boundaries

The following paths are in axeyum-solver/src unless qualified. The source
map covers one full-feature native path. Other entrances and exits remain open.

```text
axeyum-bench/examples/smtcomp_cli.rs main → read_to_string → worker
  → smtlib.rs solve_smtlib → solve_smtlib_with_model
      → solve_smtlib_at_string_bound → typed dispatch or source recovery
      → apply_string_bound_ladder → apply_model_preference → project outcome
  → verdict text, optional give-up detail, route_attribution_report_lines
typed QF dispatch → auto.rs check_auto(&mut TermArena, &[TermId], &SolverConfig)
  → RSS guard → watchdog → outermost attribution enabled?
      yes → check_auto_explained_parts → check_auto_explained_into
          → absorb trace into thread-local attribution even on error
      no  → plain dispatch and fallback
direct check_auto_explained → RSS guard → watchdog → explained parts
  → return (result, trace) on success, error alone on failure
shared check_auto_with_recorder
  → quantifier scan → feature scan → probe → wide integer refusal?
  → term identity refutation? → CAS and other downstream routes
```

The CLI projects parse errors, solver errors and Unknown to the same stdout
verdict. Trace mode can supply additional distinctions. Retain the original
typed result, process exit, input hash, limits and feature set. Capture the
arena, assertions and model where available through solve_smtlib_with_model
for check_model before assigning SAT credit. A decided trace by itself
establishes neither replay nor proof.

## Implementation records

| Mode | Contract, mechanism and cost | Evidence, risk and disposition |
|---|---|---|
| Direct check_auto_explained, full | Mutable arena, borrowed assertion IDs. On Linux compare process VmRSS against the limit before routing. Then install the 20 ms sampling watchdog. No limit skips both reads. The watchdog is cooperative and process-wide. | On the baseline with 1 MiB, plain declined but explained returned UNSAT for an 8-bit x with `not (= x x)`. The latter skipped admission. `ed728b291` restores MemoryLimit with a single dispatch-early-exit decline. Keep direct_explanation_respects_entry_memory_limit. Concurrent distinct budgets and targets without procfs remain open. |
| Attributed check_auto, full | Same guard before delegation, private parts avoid a second entry check. Nested calls stay plain. Errors append dispatch-error and preserve the partial history through absorption. | Separate guard-off and guard-on controls in route_attribution. An early RSS refusal occurs before absorption. An absent route cannot establish that no resource limit fired. |
| Probe, full | Two deadline-aware scans precede record_probe. When recording, assemble tags into a vector and join into text. BV is suppressed with Int, array, function or uninterpreted sort. Empty tags become bool. | Fragment tags lose mixed features. A scan timeout can precede the probe. Avoid inferring theory absence or eligibility from missing tags. Compare against typed features and check feature provenance on nested calls. |
| Term identity refuter, full | After wide admission and before CAS. Only a top-level binary conjunction leaf of shape `not (= lhs rhs)` can refute. Match reflexivity or identical normal forms after constant-condition or equal-branch ITE reduction. No match continues dispatch. No model, no internal deadline poll. | `term_identity.rs` returns the first matching original conjunct and both sides. `evidence.rs::check_term_identity_evidence` runs the same matcher and compares the complete certificate. `reconstruct/direct.rs::reconstruct_term_identity_to_lean_module` assumes equality and disequality via fresh_axiom and checks False. Large terms can become opaque. Credit same-code replay separately from independent verification and axiom-free proof. |
| RouteTrace serialization | decided_by selects the last decision. bound_by selects the longest closed segment with later ties. The open segment of a partial reading is separate. Live publication clones and absorbs the recorded prefix, potentially quadratic copying over many attempts. | Never use the largest completed segment alone for timeout attribution. Since `9cd1b4803`, `DeclineReason::from_unknown` preserves each of five resource kinds in a distinct Budget variant. Incomplete and Other keep their UnknownReason. Missing, partial, rejected, invalid and unverified examples need distinct statuses. No human preference labels were collected. |

### Shared conjunction experiment

Before `32d782873`, the refuter materialized every leaf before looking for a
witness. Repeated `and(t,t)` at depth d yields 2^d leaves even though the ITE
normalizer already memoizes terms. The new stack expands each binary AND
once across roots and visits left before right. Membership tests never set
iteration order. Expected traversal cost is linear in roots plus reachable
AND edges, plus memoized normalization. Space grows with distinct expanded
nodes and the pending stack. The general term_walk collector still preserves
multiplicity for consumers that need it.

Run `cargo test -p axeyum-solver --features full --lib term_identity`.
For the paired baseline apply only the new test to `ed728b291`. Run each
debug test executable with filter `shared_conjunction_preserves` in five
alternating pairs. Depth 20 exercises both no match and a first match before
a second witness. Wall milliseconds from Python perf_counter include process
startup. A separate five pairs used GNU time %M for peak RSS in KiB.

| Pair | Old ms | New ms | Old KiB | New KiB |
|---|---:|---:|---:|---:|
| 1 | 78.93 | 4.38 | 17676 | 13868 |
| 2 | 82.31 | 4.33 | 17800 | 14060 |
| 3 | 84.16 | 3.84 | 17844 | 14212 |
| 4 | 82.91 | 4.46 | 18076 | 14232 |
| 5 | 85.74 | 4.69 | 18288 | 14076 |

Other tests ran concurrently. Fixed order, startup and debug code limit the
comparison. Six focused tests passed. Check release cost on unshared trees
where hashing adds work, end-to-end dispatch and certificate mutation before
generalizing. Reject a change in first witness or false refutation.

### Trace controls

Default `--lib route_trace` selected zero tests. With `--features full` the
same filter ran 25. The integration suite initially failed because an old
Unknown control now refutes x² + y² = 3 over integers. Squares modulo four
are 0 or 1, so UNSAT is correct. Its diagnostic even named a different
equation. At `6133c4625`, `cargo test -p axeyum-solver --features full
--test route_trace` passed 14/14 including a separate wide-literal refusal,
the unrestricted refutation and a zero-timeout budget decline. The previous
1 ms test allowed a non-budget decline through an empty conditional check.

## Quantified dispatch and attribution

### Reproduction before the finder correction

Native debug, one process per experiment. With the 3 s budget in
`route_attribution`, the 221-file regression test saw
`uflia_induction/guarded_linear_closed_form.smt2` go from Unknown to UNSAT
with attribution on at the memory fix. A second run through `6133c4625`
saw SAT to Unknown on `cvc5/qf_lia/cvc5__cli__regress1__arith__problem__003.smt2`.
Neither is a SAT/UNSAT contradiction. Both fail the current invariance gate.
Load varied during these runs.

The induction script gives f(0) = 0 and f(k+1) = f(k)+2 for nonnegative k,
then negates the guarded closed form f(n) = 2n. Base and step suffice.
Direct solve_smtlib calls in off/on/on/off order gave these milliseconds.
U means UNSAT and ? denotes ResourceLimit after MBQI and finite model finding.

| Limit ms | Off | On | On | Off |
|---:|---:|---:|---:|---:|
| 3000 | 2739 U | 3799 ? | 3174 ? | 2484 U |
| 6000 | 4077 U | 3071 U | 2946 U | 2968 U |
| 3000 | 2572 U | 2993 U | 2365 U | 2566 U |

The two timed-out traces spent 2884 and 1962 ms in full MBQI and
never reached induction. Four traced decisions spent 1710–2060 ms there
and 5.7–6.0 ms on induction. The order reversal and between-block variability
preclude attributing the difference to recorder overhead alone. The 799 ms
overrun and starvation are separate issues from a wrong logical result.

| Mode | Runtime and evidence | Assessment |
|---|---|---|
| q:uf-fmf-probe | finish_quantified_solve after finite refusal. uf_fmf_probe_budget and UF_FMF_PROBE_SOLVE_ASSERTIONS limit pre-refutation search. | On skip, emit no attempt. Recheck SAT with check_model against original terms. A refusal must leave later MBQI available. |
| q:uf-fmf-full | After an MBQI Unknown with time remaining. Same checked_uf_finder with UF_FMF_FULL_SOLVE_ASSERTIONS. MBQI cost is taken before the finder and reported separately. | At baseline even an expired deadline produced a phantom finder decline with the preceding MBQI message. `74e193ff8` records the actual finder reason, preserving replay failures and Unsupported separately. The Int regression rejects any inherited MBQI budget attribution. |
| Shared find_uf_finite_model | analyze_pure_uf now precedes the private arena clone. Deepen per-sort domains, back off by cost contribution, skip repeated bound vectors, cap expansions and check the deadline. Predicate tables and nested quantifier products drive growth. SatBvBackend handles ground expansions with check_auto fallback. | Bounded UNSAT only advances the search. Require certified_source_model and original replay. A refused expansion can reflect more than a numeric cap. Detailed breakdown inside build_expansion, clone cost and certificate rejection frequencies remain open. |
| q:nat-induction | finish_quantified_solve_or_induct uses original assertions before Skolemization. recognise requires a negated guarded Int universal. Instantiate universal hypotheses at zero for base and at fresh k and k+1 for step. Require both QF obligations UNSAT. | Dropping hypotheses weakens each obligation safely for refutation. No induction SAT result. Inspect recursive contains_quantifier on shared terms, reused subquery timeout, swallowed errors and separate proof reconstruction. Budget exhaustion before this stage cannot count as an induction failure. |

Seven finder unit tests, five adversarial induction tests, six quantified
trace tests and fourteen route trace tests passed with the finder change.
The 2,015-test full-feature solver library pass at `6133c4625` predates it.
The independent generated test samples 150 seeds with a 750 ms budget each.
Its enumerator covers carrier sizes one through three. It found 116 minimum
size one, 22 size two, zero size three and 12 without a small model.
The absence of a small counterexample cannot certify unbounded UNSAT.

### Paired diagnostic

Build with `cargo build -p axeyum-bench --example route_pairs`. For each
single-check script run `target/debug/examples/route_pairs FILE 3000 6000`.
Each block reports four trials in off/on/on/off order with input SHA-256,
elapsed solve and replay times in ns, verdict, reason and the timed trail
when enabled. An error, failed or unavailable SAT replay, absent or partial
enabled trace or changed verdict tag fails the process. An all-Unknown block
can agree. This is a consistency check. It does not certify UNSAT, enforce
a hard process deadline, validate per-check session behavior or establish
a human preference. Keep raw reason text private when inputs are sensitive.

On the same two files after the finder change, both blocks agreed in each
case. All eight arithmetic SAT models replayed. All eight induction answers
were UNSAT with proof status unchecked. The traced induction rows each
reported both pure-UF finder stages as not applicable.

| Script | Limit ms | Off ms | On ms | On ms | Off ms |
|---|---:|---:|---:|---:|---:|
| guarded_linear_closed_form | 3000 | 2429 | 2501 | 2498 | 2505 |
| guarded_linear_closed_form | 6000 | 2768 | 2781 | 2790 | 2786 |
| problem__003 | 3000 | 2036 | 2047 | 2245 | 1965 |
| problem__003 | 6000 | 1939 | 1929 | 1956 | 1956 |

The two diagnostic passes cannot establish timing invariance. The corpus
gate with one test thread at `330a5fbb5` recorded zero mismatches over 221
files. A separate pass found 156 with a deciding route and 52 distinct labels.
This predates the quantified model repair below.

## Quantified UF replay across consumers

At `330a5fbb5` the generated test let 102 of 136 SAT models pass without
independent interpretation. It had required all generated declarations
even when unused. Restricting the test to the formula signature recovered
12. All 90 remaining cases lacked a carrier size. Calling the solver's own
`check_model` on the original assertions exposed **83 failures**.
A failed replay does not establish a wrong satisfiability decision.

| Mode | Scope, control and cost | Evidence and remaining limits |
|---|---|---|
| q:skolem-qf eager | solve_inner replaces existentials by witnesses. The reduced model can satisfy p(f(w)) while lacking a certificate for ∃x. p(f(x)). At `9f6e6581d` a SAT handoff with uninterpreted sorts goes through lift_ground_model. | Seed 0 also asserts p(c). Replay the exact original existential. Replacing p with constant false fails both certificate checking and the independent evaluator. |
| q:skolem-qf lazy | With lazy_bv enabled and no residual quantifier, solve_lazy_bv_abstraction used to return before lifting. Now use the same lifting and terminal attribution. | The eager fix alone left the lazy positive control failing. Both pass after routing through the shared check. Other lazy fragments remain unverified. |
| q:valid-universal-qf | Validity elimination can erase the only occurrence of a symbol. Complete missing values for admitted pure UF and certify the original. | Generated tautological universals exercise elimination. Per-seed attribution across all bypasses remains open. |
| q:vacuous-universal-qf | The binder-independent residual does not retain its original quantifier. Apply the same SAT lifting before recording the terminal verdict. | A successful source check is required for the repaired fragment. Dedicated vacuity attribution and mixed theories remain open. |
| Shared lifting | analyze_pure_uf gates the repair. For an already valid model return it unchanged. Otherwise compute per-sort canonical prefix lengths from constants, table defaults, keys and outputs using checked arithmetic. Traverse shared conjunctions once for disequality hints. Supply source certificates and replay on original terms. | Cost includes scanning the model and finite binder products under checker limits. Timeout or unsuccessful admitted lift yields Unknown. Nonadmitted shapes keep their prior handling, including the source DAG size cutoff. Audit whether failed lifts can leave a prior QF decision in the trace. |
| SMT-LIB | pair_replay_state previously required even bound variables to have assignments. For certified UF only, occurs_free follows all paths except subtrees binding the tested symbol. The visited set is local to one symbol and assertion. | Worst case one DAG walk per missing symbol. Shared bound/free negative control and regression sweep pass. The paired seed-0 script went from four unavailable replays to four successes only after the binding fix. |
| Python | replay_state keeps the original arena and certified UF model. The alternate reparse and relift path still declines quantified inputs. Missing replay raises ReplayUnavailable. | `python/tests/test_smt.py` passed 62 tests with the local debug extension and debug smtcomp_cli, including 28 CLI comparisons. Stub regeneration counted 645 items in 27 modules. Other binding APIs remain open. |

Reproduce the differential with `cargo test -p axeyum-solver --features full
--test quantified_uf_fmf_differential_fuzz -- --nocapture`. Seeds 0–149
returned **136 SAT, 9 UNSAT, 5 Unknown, 0 errors** both before and after.
All 136 now pass original check_model. The independent test evaluator
replayed 129 directly and found seven finite completions without changing
bindings. Those seven quantify over Bool and omit an explicit UF carrier.
The test now rejects a missing interpretation, an operational error, an
invalid replay and zero coverage of either decision. This is a differential
over solve, not a claim that every seed reached the finite model finder.

At `9f6e6581d` default and full solver libraries passed 103 and 2,015 tests.
The 400 generated trace controls produced 318 SAT and 82 UNSAT with zero
mismatches. Route attribution returned zero differences over 221 files,
155 with a deciding route in the separate coverage run. The earlier
deadline-dependent failures remain relevant. Quantified traces (6), SAT
certificates (13), Skolem routing (1) and finite quantifier evidence (8)
passed. After the binding edit the three solve_smtlib_with_model tests and
both corpus regression tests passed. The flat corpus gate skips scoped
scripts and parser failures and merges errors with timeout. Use the separate
incremental gate for scoped checks.

Single-thread progress_frontier passed 12/12 on the debug build with other
processes active. BV reduction reached 36 against floor 30, LIA cuts 35
against 26, NIA UNSAT and NRA degree both 40 against 40, string bound 40
against 8. The tracked baseline artifacts remain unchanged. Host was a
24-logical-CPU i9-12900K with rustc 1.97.0-nightly f53b654a8.

## Tracked source census

`git ls-files 'corpus/*.smt2' | target/debug/examples/input_inventory`
read all 1,235 tracked scripts at the binding fix. The census groups files
by the set-logic command in read_all, including names outside the admitted
fragment. Each file had one declaration. There were 39 distinct names and
1,117 distinct SHA-256 digests. Duplicate paths by content would overweight
118 observations. Cluster identical digests across splits before sampling.

The 1,112 typed scripts and six word-only scripts had no mismatch between
the count of check-sat plus check-sat-assuming commands and parser_checks.
All fourteen incremental scripts parsed with 45 checks in total. Source
counts include commands after exit. They do not establish execution.
117 typed parse attempts failed. Inspect the input before calling any a
solver defect. For example, simple0-from-carsten uses the unary function
a24 as an array value. The reader recognizes 18 distinct command keywords
in this population, leaving 14 checklist keywords outside it.

| Declared logic | Files | Typed | Word only | Parse failures |
|---|---:|---:|---:|---:|
| ALL | 32 | 10 | 0 | 22 |
| BV | 59 | 59 | 0 | 0 |
| LIA | 13 | 13 | 0 | 0 |
| QF_ABV | 217 | 216 | 0 | 1 |
| QF_ALIA | 6 | 6 | 0 | 0 |
| QF_AUFBV | 53 | 52 | 0 | 1 |
| QF_AUFLIA | 8 | 8 | 0 | 0 |
| QF_AX | 8 | 8 | 0 | 0 |
| QF_BV | 152 | 142 | 0 | 10 |
| QF_BVFP | 8 | 8 | 0 | 0 |
| QF_DT | 5 | 5 | 0 | 0 |
| QF_FF | 30 | 24 | 0 | 6 |
| QF_FP | 23 | 23 | 0 | 0 |
| QF_LIA | 40 | 40 | 0 | 0 |
| QF_LRA | 22 | 22 | 0 | 0 |
| QF_NIA | 77 | 77 | 0 | 0 |
| QF_NRA | 73 | 73 | 0 | 0 |
| QF_S | 79 | 68 | 2 | 9 |
| QF_SEQ | 6 | 6 | 0 | 0 |
| QF_SLIA | 183 | 137 | 4 | 42 |
| QF_UF | 31 | 30 | 0 | 1 |
| QF_UFBV | 10 | 10 | 0 | 0 |
| QF_UFBVFS | 1 | 1 | 0 | 0 |
| QF_UFBVLIA | 6 | 6 | 0 | 0 |
| QF_UFC | 3 | 0 | 0 | 3 |
| QF_UFDTLIA | 1 | 0 | 0 | 1 |
| QF_UFFF | 8 | 8 | 0 | 0 |
| QF_UFLIA | 19 | 19 | 0 | 0 |
| QF_UFLIAFS | 13 | 7 | 0 | 6 |
| QF_UFLIRAFS | 2 | 2 | 0 | 0 |
| QF_UFLRAFS | 1 | 1 | 0 | 0 |
| QF_UFNIA | 5 | 5 | 0 | 0 |
| QF_UFNIRA | 1 | 1 | 0 | 0 |
| QF_UFNRA | 4 | 4 | 0 | 0 |
| QF_UFNRAT | 10 | 0 | 0 | 10 |
| QF_UFSLIA | 9 | 5 | 0 | 4 |
| UF | 6 | 5 | 0 | 1 |
| UFLIA | 9 | 9 | 0 | 0 |
| UFNIA | 2 | 2 | 0 | 0 |

The pinned path census found all 7,383 distinct files accessible, totaling
1,864,065,543 bytes. For isolated typed ingestion build the release
input_inventory example and run `python3 scripts/solver-review-inputs.py all`.
The runner records parser outcomes, subprocess failures and timeouts separately.
A reader retry supplies metadata only. Inputs outside the tracked and pinned
sets, family-level leakage and official logic coverage remain open.
No frozen proof holdout was materialized.

A further 23 tracked Rust files sit outside the root crate paths. These include
the CAS capability harness, render sources, producers and tests, generated
squarefree names and stale-claim fixtures. They remain separate from the
2,353-file denominator and need their own dispositions.

## Pinned and tracked admission at a58e693d8

The [aggregate](../../../bench-results/solver-review-20261212/inputs.json)
contains the per-list results, declared logic × lexical command counts,
duplicate groups and every worker timeout. Generate it with
`python3 scripts/solver-review-inputs.py all --summarize scan.jsonl` after
saving the release runner's stdout to scan.jsonl. Both commands report
failure if a worker timed out. The summary requires one run identity, every
expected path exactly once, exact memberships and matched check counts on
admitted scripts. It trusts the recorded digests. Three unit tests exercise
the join, including corrupted rows and the reader retry.

| Distinct paths | Typed | Word only | Unsupported | Term error | Syntax | Resource limit | Worker timeout |
|---|---:|---:|---:|---:|---:|---:|---:|
| Tracked 1,235 | 1,112 | 6 | 115 | 1 | 1 | 0 | 0 |
| Pinned 7,383 | 7,244 | 81 | 5 | 17 | 0 | 6 | 30 |
| Union 8,618 | 8,356 | 87 | 120 | 18 | 1 | 6 | 30 |

All 7,383 pinned digests are distinct. Two also appear under public-curated
(pipeline-invalid and smtlib.1116374), leaving 8,498 distinct union digests.
Join duplicate groups before assigning train, development and evaluation
roles. Distinct hashes still permit near duplicates and common generators.
The 37 lists have 36 declared logic names, with FP-fullspan declaring FP.
All declarations match after this alias. The union has 56 names and 18
command keywords. Counts in the command table are occurrences, including
reader retries on deadlines, with each path counted once across lists.

Every pinned term error concerned symbolic fp.rem at format (3,5).
The 81 word fallbacks came from QF_S (65) and QF_SLIA (16). Resource guards
fired on QF_NIA (1) and UFNIA (5). No refusal or fallback establishes a
verdict. The exploratory debug scan used an earlier diagnostic that combined
parser errors. All 7,383 input hashes matched across runs. Of 95 debug
timeouts, 65 parsed as typed in release and 30 hit both limits. All 7,288
other paths agreed on typed, word only or combined error. Both scans used
five processes with 12 seconds per file, 3 GiB address space and 128 MiB
stack, under concurrent load. Do not derive a speed ratio from those counts.

## Crediting quantified source decisions

The new rejected_ground_witness_cannot_label_the_source_sat test exercises
a two-element lower bound and 18 existential binders alternating between
the two constants. At a58e693d8 the residual euf-online SAT survived in
decided_by and the JSON decisions after q:skolem-qf declined source replay.
The final answer was Unknown. That would reward a strategy for producing
a witness the source checker could not certify. The control failed before
the fix. A closing Unknown now demotes residual decisions inside that
handoff to diagnostic probes, preserving route, candidate and interval.
This applies to the Skolem and valid and vacuous universal QF handoffs.
The completed trace is the unit of assessment. Discard partial readings
for outcome supervision. The paired runner checks attributed verdicts
against returned tags independently of its SAT replay check. Quantified
route tests passed 7/7 and route trace tests 14/14 with full enabled.

## Lexical scope, repeated calls and parse budgets

Revisions 3380ecf4b, dc59142ce and c9665a176 change the iterative term
converter in axeyum-smtlib/src/parse.rs. Both parse_script and the session
reader reach parse_command and parse_term. The solver regression
macro_global_is_independent_of_call_site_on_both_doors checks the single
query and session answers. The parser test
define_fun_preserves_globals_across_callers_and_nested_expansion evaluates
six assertions at both possible values of the global. These checks are
specific to ordinary typed conversion. Source shortcuts and other dialects
still require independent controls.

### Two wrong decisions from one capture

```smt2
(set-logic QF_UF)
(declare-const a Bool)
(define-fun f ((z Bool)) Bool (and z a))
(assert (not a))
(assert (let ((a true)) (f true)))
(check-sat)
```

The last assertion denotes global a. With a false the conjunction is
contradictory. At a58e693d8 the solver returned SAT and replay passed on
the wrongly captured term. Replacing the first assertion by a and the
local value by false gives an explicit witness a = true. That case
returned UNSAT. At c9665a176 both release route_pairs blocks at 3000 ms
gave the expected answer on all four calls each, with successful replay
on all four SAT results. The truth table supplies the independent control.
No UNSAT proof was checked. A replay tag alone is insufficient to approve
a source-level training label. Quarantine historical macro cases with
caller shadowing until reparsed and independently checked.

### Binding and work invariants

Actual arguments enter queue_macro_expansion as caller terms. The frame
machine swaps out all caller locals, installs formal bindings, checks the
result sort, then restores the caller. Assignment to a name records the
previous term in a LIFO undo log. Simultaneous let right-hand sides finish
before the names become visible. Shadowed variables, match variables and
quantifier triggers use the same index. Re-entering an active definition
produces Unsupported. Repeated sibling calls and f(f(x)) remain legal.
Definition-time validation of unused bodies, forward references, declaration
scopes and duplicate named annotations remain open.

The earlier lookup scanned every enclosing map on a miss. At depth d,
one global miss per nested binding costs Θ(d²) probes. The new index
uses expected constant-time lookups, linear undo storage and no output
ordering from hashes. [Raw measurements](../../../bench-results/solver-review-20261212/scopes.jsonl)
come from scripts/solver-review-scope-pairs.py with release input_inventory
executables at a58e693d8 and 3380ecf4b. Each depth used three blocks of
before, after, after, before. All 48 child processes admitted one check.
Reported values are median process milliseconds with observed min–max,
including startup, reading, hashing and output under concurrent load.

| Depth | Before | Indexed |
|---:|---:|---:|
| 1,000 | 11.5 (7.1–13.8) | 4.1 (3.0–4.8) |
| 2,000 | 25.6 (20.2–39.6) | 5.2 (3.5–5.7) |
| 4,000 | 80.1 (71.7–80.8) | 6.3 (5.8–8.5) |
| 8,000 | 321.5 (279.7–434.9) | 17.4 (9.6–36.2) |

A separate source of repeated work is a macro referring twice to the same
lower definition. MacroMemo reuses successful scalar results within one
converted term by callee and actual term IDs. It stops inserting at 65,536
units counting one per entry plus one per actual. This bounds retained key
elements, with additional table overhead. Effects inside any child invalidate
its enclosing expansions for insertion. Named registration clears all
previous hits. The tests cover fresh quantified binders through an indirect
call, named replacement, both Boolean arguments, different callees and a
32-level doubling chain. Novel argument combinations can still grow
exponentially. Timed parsing now checks every 1,024 converter frames.
deadline_applies_inside_one_term bypasses the command loop and distinguishes
an expired deadline from an unlimited parse. A single expensive frame,
preprocessing or an API passing no deadline can still overrun a caller's
budget.

### Matched admission results

[Three runs](../../../bench-results/solver-review-20261212/admission.json)
use the release input_inventory binary at each revision, five workers,
12 seconds per process and the address and stack limits above. Compare
the three saved stdout streams in order with
`python3 scripts/solver-review-compare-inputs.py before.jsonl indexed.jsonl memo.jsonl`.
The comparison exited 1 for two unresolved paths. Its four companion
census tests passed. Identical path sets, source hashes, sizes, lexical
commands and logic declarations are required, as are matching check counts,
logic and declared status wherever both runs admitted a script.

| Revision | Change under test | Typed | Worker timeout |
|---|---|---:|---:|
| a58e693d8 | Baseline | 8,356 | 30 |
| 3380ecf4b | Lexical scopes | 8,374 | 12 |
| c9665a176 | Ingest polling and repeated call reuse | 8,384 | 2 |

Across 8,618 paths all 87 word-only, 120 unsupported, 18 term errors,
six resource refusals and one syntax failure stayed in their categories.
All 28 newly typed paths were previously censored. Host load and run order
were uncontrolled. Compare per-file costs with randomized repeats before
inferring a population speedup. No verdict was requested by this benchmark.
The two persistent cases belong to the same QF_UFLIA Certora family.

At c9665a176 the SMT-LIB crate passed 399 tests including one doctest.
Full solver tests passed both corpus checks, four quantified UF differential
tests, 13 replay pairing tests and four solve_smtlib_with_model unit tests.
Workspace Clippy with all features and all targets passed. This covers the
host build. These tests cannot validate every source transformation.

Both [60-second retries](../../../bench-results/solver-review-20261212/retries.jsonl)
admitted one typed check each. With two inputs in a three-worker pool,
3106 took 13.711 seconds and 93493 took 18.050 seconds. Binary and input
hashes matched the final run. Keep these as separate observations at a
different budget, retaining both 12-second timeouts in the denominator.

## Ordered command review

At 3f8c149c3 the [single-command matrix](../../../bench-results/solver-review-20261212/commands.tsv)
covers 32/32 parser keywords. Run scripts/solver-review-commands.py from
the root with the checkout's Python extension on PYTHONPATH. The checker
matches the inventory before comparing each script's ordered command tags,
session responses and incremental verdicts. All 96 observations matched.
Removing the assert row and substituting unsupported for the get-model error
each failed the checker. A dash means the API returned no entries. The
matrix is a behavior baseline, including limitations. It does not test
every legal mode or certify conformance.

* The parser records no positional entry for the five declaration commands,
  three definition commands, set-info, exit or either objective. Terms can
  still enter the arena and objectives vector. A check returning SAT cannot
  alone establish optimality. Full reset is refused at parse time.
* At startup get-model, get-proof, get-unsat-core and get-value each drew
  an error. Get-assertions returned a snapshot. Get-assignment, get-info,
  get-objectives, get-option and get-unsat-assumptions each drew an explicit
  unsupported reply. The get-assignment, get-info and get-option direct
  helpers are separate consumers and need their own mode checks.
* solve_smtlib_incremental runs the session walk with VerdictsOnly, which
  suppresses outputs and ignores options. Full sessions apply a timeout
  capped per query by the caller. The session parse still passes None as its
  deadline. A session timeout cannot be treated as an end-to-end script cap.
  Each check clones the active stack and result for the last query, even in
  verdict-only mode. Assumptions extend a temporary stack. They do not persist.
* Measured gaps remain. An exit followed by assert false and check-sat gave
  UNSAT in both session and incremental mode. A Boolean declared inside a
  pushed scope remained usable after pop. Setting print-success true followed
  by assert, push, pop and reset-assertions gave just one acknowledgement.
  A check followed by assert false and get-model gave SAT then an error.
  Compare the [session decision](../../research/09-decisions/adr-0541-the-smt-lib-front-door-answers-commands-or-says-unsupported.md)
  and [transaction proposal](../../research/09-decisions/adr-0342-preregister-ordered-smtlib-session.md)
  before changing the compatibility contract.

### Bulk push, pop and replay

Previously smtlib_single_query, solve_smtlib_get_assertions, run_session
and Python re-lift each expanded a push count into that many depth entries.
Pop underflow silently removed every available scope. After asserting not a
within one scope, checking SAT and trying pop 2, get-value became illegal
and check-sat-assuming (a) gave SAT. The control failed at c9665a176.
With the change the full session emits an error for pop, returns a = false,
answers UNSAT under the assumption and SAT after a valid pop. Helpers with
no response stream return a parse error. A state error cannot safely become
a verdict-only training example.

AssertionScopes now keeps a count and depth per nonempty push command.
A u128 total covers u32 counts across all addressable commands. Underflow
is checked before mutation. A successful pop traverses only removed runs
plus at most one partial run. The cost across a session is linear in the
number of commands plus dropped assertions and labels, independent of
numeric scope depth. This does not address repeated stack copies on checks.
Python now obtains the re-lift assertion vector from smtlib_query_assertions,
sharing the solver's single-query selection and refusal of source-only views.

[Release measurements](../../../bench-results/solver-review-20261212/levels.jsonl)
used route_pairs at 3000 ms, GNU time peak RSS and a 512 MiB address-space
limit. The QF_UF script asserts true, pushes one million levels, asserts
false, pops those levels and checks once. Three before/after/after/before
blocks compared c9665a176 and the 3f8c149c3 scope code. Across six processes
per arm, median peak RSS changed from 16,672 to 9,824 KiB. Across 24 calls
per arm, median solve_ns changed from 2.938 to 0.291 ms. These are correlated
within process. All SAT replays passed. One new-code-only process also
passed at 4,294,967,295 levels. Test coverage includes a 10,000-step
expanded-stack comparison with seed 13, two maximum pushes, 37 full
session tests and 63 Python SMT tests with the local CLI. The Python error
versus unsupported test now checks both emitted command-kind pairs.

### Typed command × sort × operator × logic matrix

At 3cf8b76da, build the release input_inventory example then run
`python3 scripts/solver-review-inputs.py all --coverage --timeout 60`.
Pass its JSONL to scripts/solver-review-matrix.py on stdin for the
[observed cells](../../../bench-results/solver-review-20261212/typed.tsv).
The release executable had SHA-256
`1666d1b2be3fbd90d4e1ac09431089a491611cd1fafc1a7a437c0aff10d482df`.
The five-worker run matched all 8,618 baseline input hashes and completed
with zero worker failures. It admitted 8,386 typed inputs with nonempty
term coverage. Keep the 87 word-only, 120 unsupported, 18 IR refusals,
six resource limits and one syntax failure separate. QF_UFC, QF_UFNRAT
and QF_UFDTLIA contributed no typed cells.

The traversal starts at parsed assertions, assumptions, get-value terms
and objectives. It deduplicates a shared term by ID within each command
kind per script. It records the result sort and operator of each application,
or its leaf variant. Per-cell path and distinct digest counts are separate.
The checker rejects empty aggregate, unknown categories, duplicate cells,
nonpositive counts and mismatched coverage modes. The example test checks
a shared Boolean across three root kinds and rejects coverage on a parse
failure. Five Python census tests passed.

The 1,312 observed cells contain 78,588,595 nodes across 53 declared
logics. Assertions cover 1,311 cells and check-sat-assuming contributes
one QF_LIA cell with two Bool symbols. These scripts exercise 76/82 IR
operators, all seven leaf variants and 9/10 result sorts. Missing are
RealIsInt, RealToInt, SeqConcat, SeqEmpty, SeqLen, SeqUnit and result
sort Seq. The parser can translate a source sequence into a packed bit
vector. Absence from this table cannot identify an unreachable solver.
Likewise the counts include popped assertions, exclude unused definitions
and do not enumerate the active set at each check. Operand sorts, width
histograms and end-to-end decision and evidence coverage remain open.

### Logic names, modes and assurance at 34847d327

The [SMT-LIB 2.7 language](https://smt-lib.org/language.shtml) is the
reference. The [logic index](https://smt-lib.org/logics.shtml) expressly
allows gaps. The [25 declarations](https://smt-lib.org/logics-all.shtml)
overlap 22 of the 56 names seen in the 8,618 inputs. QF_EIA, QF_UFIDL
and UFLRA have zero local observations. The [theory index](https://smt-lib.org/theories.shtml)
lists ArraysEx, Core, FixedSizeBitVectors, FloatingPoint, HO-Core, Ints,
Reals, Reals_Ints and Strings. No local input omitted its logic.
[Counts and session controls](../../../bench-results/solver-review-20261212/logics.tsv)
use scripts/solver-review-logics.py with the hash-pinned declarations HTML
as argument and the 3cf8b76da typed JSONL on stdin. Run with the local
extension on PYTHONPATH. All 59 names and the absent control now yield
just UNSAT for an assertion of false. QF_UFEIA first emits unsupported.
Previously QF_EIA did too. The exception recognizes the [declared name](https://smt-lib.org/logics-all.shtml#QF_EIA)
without claiming exponentiation support. Symbol coverage and enforcement
of declared logic boundaries remain open.

At 602b2dc8c, locked workspace checks passed on Rust 1.88.0 and stable
1.97.1. Solver library tests passed 103 each in default and no-default
modes. The bench-internals build check passed. Stable wasm32-unknown-unknown
debug with wasm-bindgen 0.2.123 targeting nodejs passed 30,383 checks in
scripts/check-wasm-runtime.cjs on Linux x64 Node 24.22.1. One QF_BV latency
iteration exercised the timing harness. Browser and portable latency claims
need separate measurements.

At 34847d327 the capability route scan found 43 named routes in 105 rows
with no missing definitions. These are textual links. The assurance script
omitted the argument-only tier from both summaries, leaving a total of 104.
It now reports 39 external, 63 self, two differential and one argument-only.
All 30 controls passed including losing one self-checked row and declaring
an unknown checker. This measures declarations. Require actual artifact
acceptance before promoting a result as independently checked.

### Bounded-string decision integrity at 34847d327

The support matrix optimization probe failed on the previous checkout.
For a length-40 string s with n = str.to_int(s) > 1000000000, maximizing n
gave Infeasible. Thirty zeroes followed by 1000000001 satisfy the constraints.
Both box and lex dispatched directly to optimizers over packed variables.
The shared constant-time preflight now returns Unknown(Incomplete) for
Int/BV objectives when the script uses bounded strings or sequences. This
also excludes valid exact optima in that fragment, even with a redundant
declaration. Restoring them needs proof that truncation preserves the
optimum. Box retains each result, lex stops before pinning an unknown.
Unsupported objective sorts still raise an error. All 21 probe tests passed.

The single-query solver already returned Unknown but credited inner
decisions to the original. Each active string gate now marks earlier
decisions since that parse probe as residual and records the confirmed
result. This walks that segment only when attribution is enabled. Route
and timing remain available. The same script with and without maximize
passed all eight release route_pairs observations at 5,000 ms. Both plain
and traced runs returned Unknown and credited no decision. Session and
direct backend trace equivalence remain open.

The release diagnostic also ran over all 221 corpus/regression SMT2 files
with four workers, 3,000 ms per call and a 60 s process limit. Each block
ran off/on/on/off. No file changed tags or disagreed with its credited
verdict. Of 221 files, 88 returned UNSAT without proof inspection, 14
Unknown, 55 errors including unsupported operators and multi-check inputs,
and 64 SAT. Of these, 56 passed original replay, seven string cases lacked
flat evidence and uflia_induction/unguarded_int_nonneg.smt2 failed replay.
Only 158 files passed the diagnostic. Keep the other 63 separate from
successful labels. The full workspace all-target all-feature Clippy run
passed with warnings denied. These checks do not establish completeness.

### Integer counterexamples, checked replay and observed routes

At fe71e9f5d the same 221 release blocks produced the same four verdict
classes per path. The formerly rejected SAT now passes. The source
assertion negates the claim that every integer is nonnegative. The fresh
Skolem symbol held -1 while the original binder held 0. The solver now
retains the positional witness from eliminate_top_existentials across the
eager and lazy handoffs. It releases the temporary witness lists before
search. For one assertion with a single direct Int existential or negated
universal and no nested quantifier, the binder cannot also occur free.
Other assertions could share the symbol, so that copying rule does not
extend to conjunctions of assertions. The independent check_model path
re-evaluates the original body against a typed witness at the correct
polarity when enumeration declines an infinite domain. This adds one
body traversal with DAG deduplication and evaluation on replay. A witness
never certifies a positive universal. No kernel derivation was produced.

The two forms passed on both eager and lazy configurations. Missing,
wrong-sort and zero witnesses all fail the negative-body control. A Python
positive universal still raises ReplayUnavailable. The local extension
and CLI passed 68 SMT and property tests. The stub generator reported
645 items in 27 modules. The quantifier and induction suites ran 75 tests
and the front-door model suite ran five. Workspace Clippy passed on the
host across all targets and features with warnings denied.

The [raw blocks](../../../bench-results/solver-review-20261212/regression.jsonl.gz)
contain 884 calls on 220 unique input digests. Build the release route_pairs
example at fe71e9f5d and run scripts/solver-review-pairs.py. Its exit was
one, as intended for seven unavailable flat string replays and 55 errors
(52 parse errors and three unsupported by the single-result API). There
were 57 flat SAT replays, 88 unchecked UNSAT results and 14 Unknowns.
Four mutation tests cover incomplete blocks, corrupt fields, replay status
and a stale decision hidden behind an empty summary. To validate the archive
and regenerate the tables run scripts/solver-review-route-coverage.py with
the archive and its containing directory as arguments.

* [Route coverage](../../../bench-results/solver-review-20261212/routes.tsv)
  includes all 45 registry names, 32 observed. Twenty more labels occurred.
  Fourteen of those extra labels received 62 of 304 final decisions in
  the two traced trials per path, including 36 successful flat SAT checks.
  The 306 decided attempts include nested work. SAT, UNSAT and passed
  count only the last credited decision. The ns column sums recorded
  segments, including work in declined routes. It cannot isolate CPU cost.
* [Observed transitions](../../../bench-results/solver-review-20261212/transitions.tsv)
  count 120 distinct ordered pairs between consecutive records with
  synthetic start and outcome nodes. Deferred records and retries mean
  adjacency alone cannot prove call order or a useful routing change.
* The [warm repeat](../../../bench-results/solver-review-20261212/warm.jsonl.gz)
  ran route_pairs FILE 3000 3000 in four workers with a 120 s process
  limit. Each ns vector contains two successive off/on/on/off blocks
  from a fresh process. Per path subtract mean off from mean on, then
  take the median within class. For 57 replayed SAT paths the apparent
  first-block saving of 158,205 ns became a 552 ns cost in block two.
  For 88 unchecked UNSAT paths the corresponding values were -126,002
  and +3,552. These are order-sensitive diagnostics. One string input,
  bug615.smt2, changed verdict or replay within a block. The repeat
  retained the failure flag only. In isolation eight 3 s and eight 6 s
  trials all returned SAT without flat evidence. Exclude that input from
  comparisons until the variation can be reproduced and explained.
* Never convert these timings into human preferences. Split on source
  digest and related formula family before tuning. Keep solver decisions,
  trusted replay, certificate acceptance and human assessments separate.
  Score speed only between equivalent evidence classes on matched tasks.
  Unsupported inputs and unavailable evidence carry no correctness reward.
  This regression set has been inspected and is unsuitable as a holdout.

The largest aggregate segment was q:egraph at 23.67 s across 22 declines.
On guarded_product_factorial_bound, guarded_sum_gauss and
unguarded_recurrence_nonneg, the first trace emitted two q:timeout entries
and replaced e-matching with an unvisited MBQI/finder stage. All twelve
runs exceeded 3 s. At 187afe5f0 inner ladder deadline exits carry Timeout
instead of ResourceLimit and the outer induction boundary publishes the
cause once. A deterministic expired-deadline test checks normalization,
one record and no decision. This fixes reporting. It does not bound
deadline-blind work within a matching round.

The [post-fix run](../../../bench-results/solver-review-20261212/deadlines.jsonl.gz)
at 36c60bbab matched all 221 path, digest and evidence category triples.
Both traces per affected input credited e-matching once at the deadline,
and the returned kind was Timeout. Those 12 calls still took 3.081 to
4.428 s at a cooperative 3 s limit. Profile the interleaved ground check
separately from matching before changing any round heuristic.

## Ground checks under quantified deadlines

A temporary explained-dispatch probe inside the e-graph ground check on
`d8efeb7f3` localized the factorial overrun. Batch admission took under
1 ms. Round two reached a 14-assertion ground check with about 1.45 s
left. The trace included about 797 ms in lazy UF, 1,092 ms in the
overbound path and 760 ms in eager UF arithmetic. These are elapsed
segments on a shared machine. The probe was removed.

* `39464860b` clamps the UF routes to the caller's remaining budget,
  preserving any shorter ownership limit. The original config could
  still be used after previous attempts. In the
  [first comparison](../../../bench-results/solver-review-20261212/uf-budget.jsonl)
  the capped factorial calls still took 4,001–4,534 ms. Sharing a
  deadline requires downstream code to poll it.
* `8d4abeb10` bounds the nonlinear witness probe. Traverse reachable
  terms, aggregate repeated conjuncts with checked weights, index terms
  by variable and rescore only affected constraints. Unaffected scores
  are a constant across candidates. The full original formula must still
  replay for SAT. A depth-28 DAG test checks multiplicity without expanding
  the tree. The [second comparison](../../../bench-results/solver-review-20261212/uf-nra.jsonl)
  used the working version on `a8cc7f86b` before lint and test cleanup.

Both comparisons used release `route_pairs FILE 3000` against the
`d8efeb7f3` baseline, one off/on/on/off block per process. Each file
retains binary and input SHA-256, arm order and all outcomes. Segments
retain only attempts over 1 ms and q:timeout. The sum case runs the new
binary first. Times below are min–max solve milliseconds in comparison
two, rounded outwards.

| Input | Baseline | Shared deadline and local scoring |
|---|---:|---:|
| guarded_product_factorial_bound | 4248–4474 | 3001–3002 |
| guarded_sum_gauss | 3378–3612 | 3001–3003 |
| unguarded_recurrence_nonneg | 2928–3153 | 3001–3004 |

All 48 outcomes across the two files were Unknown. No decision gain,
hard latency guarantee or preference label follows. Recurrence had a
faster baseline minimum. In another loaded sweep at `a8cc7f86b`,
bug615.smt2 returned Unknown, SAT, Unknown, Unknown in one block.
Keep it quarantined. Report the instability even when a repeat passes.

Two failing route tests reproduced on the baseline. The UF overflow
test now selects the refusing All policy explicitly under ADR-1801
and checks both refusal counters and zero leaves. The previous quartic
is solved before FBBT. Keep its model replay and add a quadratic that
actually reaches interval tightening. The six FBBT and 33 online UFLIA
tests passed separately. Disabling FBBT failed the coverage control.

## Browser and runtime boundary

At `a8cc7f86b` the shared cases include pop underflow, QF_EIA and
optimization. Native locked Wasm library tests passed 352 cases.
Built stable Rust wasm32-unknown-unknown locked in debug and release,
then wasm-bindgen 0.2.123 for nodejs and web. Node 24.22.1 and Chromium
Headless 153.0.8010.12 each passed 30,392 runtime checks per profile.
The playground passed 430 checks per profile in Chromium. Used localhost
and fresh temporary bundles. No deployed site was tested.

| Profile | SHA-256 of axeyum_wasm_bg.wasm for both targets |
|---|---|
| Debug | `3b7ae98ee169a37b578d30b7017bd34fb09943c84e854e903083ded11112c289` |
| Release | `fec66321bfe06693c9ccd6d2ba7294caeb662eb99a57d82fca06d7f4839cabf0` |

The compound, array extensional and admitted array IR targets also
passed all 28 tests in both profiles on `d8efeb7f3`.

## Six mismatched proofs at the public evidence boundary

In the full Rust solver at `8d4abeb10`, a valid self-contained
refutation could make `Evidence::check` return true for a satisfiable
input. Added negative tests before changing each affected path. The
tests failed at the mismatched query, after the valid control passed.
These are false verifications. They do not establish that the original
search returned an incorrect verdict.

At `c4a0cdbf6`, `Evidence::check_outcome` in
`crates/axeyum-solver/src/evidence.rs` enters the following checks.
All six accept the original proof and reject a satisfiable alternative
and empty premises. Run the library tests matching `source_binding_`
and the `dpll_t` and `lia_dpll` integration tests matching
`certified_unsat_yields` and `unsat_certificate_verifies` respectively.

| Producer and subject | What replay verifies | Negative control |
|---|---|---|
| QF_BV plain proof export | proof.rs re-lowers roots and compares deterministic DIMACS before DRAT/LRAT replay | negate the original 8-bit x = x + 1 |
| LRA and difference-logic Farkas | lra.rs recollects dense variables, atoms and origins. dl_online.rs supports a subset in cycle order using original strictness. Both require the exact multiplier check | replace x < 0 with x ≤ 0 alongside x ≥ 0, or swap origins |
| Real DPLL | dpll_t.rs rebuilds propositions and checks every signed source atom before theory and propositional replay | relax x ≤ 0 to x ≤ 1 without changing skeleton |
| Mixed arithmetic DPLL | dpll_lia.rs also checks the theory of each lemma literal | change x = 3 to x ≤ 3 alongside x = 2 or x = 4 |
| Quadratic SOS | nra_real_root.rs verifies the factors, sign and indexed polynomial of a strict conjunct, visiting shared conjunctions once | x² ≤ 0, x² > 0 or x < 0 |
| Integer Diophantine | lia_gcd.rs re-normalizes the ordered equations before checking the multiplier vector | change 2x = 1 to 2x = 2 |

The DL zero vertex is a fresh internal symbol omitted from the exact
coefficients. Comparing its allocation ID across scans rejected genuine
evidence in an intermediate test. All actual variable columns must match.
The DL and DPLL replays clone the arena. The clausal replay allocates
another encoding. Include these costs in checker budgets. For SOS and
Diophantine the stored optional Lean text must also equal a successful
fresh reconstruction. During this change the release SOS, NRA SOS and
Diophantine evidence suites passed 18 tests. This does not measure the
axiom footprint of a library declaration.

Keep standalone certificate validity separate from original-query
verification in training data. Reject every mismatch and retain the input
digest, active scopes, certificate format, transformation provenance,
checker version and exact outcome. An unsupported replay carries no
positive label. Audit Alethe assumptions and the deliberately self-contained
string certificates separately before admitting those outcomes. Never
infer human preference from solver agreement or check success alone.

### Reduced proof controls and current limits

`c4a0cdbf6` alone rejected genuine proofs with Apply and DtTest roots.
The new positive cases failed with Unsupported before `a6790224b`.
Clausal replay now reproduces array elimination followed by Ackermann
reduction or datatype simplification when direct encoding declines. The
proof must match the reduced CNF and pass its checker. The reductions
are still trusted and scratch space is proportional to the cloned arena
plus the reduced problem. The combined array/function proof fails after
dropping the index equality. The datatype proof fails on a true tester.
All nine proof_export tests passed both with defaults and with
AXEYUM_INT_BLAST_ADDITIVE_NO_OVERFLOW=0. ADR-1937's default guard
makes the previous additive example inconclusive. The test now requires
that refusal and exports a separate unguarded integer equality conflict.

The 221-path diagnostic at `fbf5689fe` retained 57 SAT flat replays,
88 unchecked UNSAT and 55 errors. Only bug615 changed class relative to
deadlines.jsonl.gz, leaving six SAT without a flat model and 15 unknown.
The diagnostic still exits nonzero. No training eligibility follows.

Comparison-only run of nra_differential_fuzz with full,z3 during the
`8d4abeb10` scoring change passed eight tests. In the main 2,000-seed
tally Axeyum verified 1,155 SAT replays, returned 63 other unknowns
and timed out 82 times. All 1,855 joint decisions agreed with Z3.
Agreement is neither an UNSAT certificate nor a preference source.
The loaded progress_frontier run before that change reached all five
floors but failed one calibrated NRA timing check at 35.4 ms versus
23 ms. Three isolated timings were 11.8, 8.9 and 10.1 ms. Keep the
loaded failure visible. The broad debug library run also flagged the
memory encoding calibration. Fresh process readings at widths 192 and
256 were 256.84 and 266.24 B/clause against the 384 B charge and the
isolated parent passed. No limit was raised.

## Gaussian and Alethe source replay

The pure Gaussian path in sat_bv_backend.rs also produces
`Evidence::Unsat(Some(...))`. Its DRAT base consists of the clauses for
the conflict subset. The full-CNF comparison rejected a five-variable
parity chain. At `ab56a6f54` proof.rs first tests the full encoding. Only
a DRAT-only core may fall back to clause inclusion with unchanged variable
count and literal polarity. Hash the normalized core clauses and remove
matches while scanning the source. The table never drives output order.
This costs storage linear in the supplied core and a sort per visited
clause. No Gaussian search is repeated. Independent DRAT validation is
still mandatory. The chain now verifies and dropping the final equation
fails. All five xor_cdcl_fallback tests passed. Separate exact-encoding
callers of recheck_for_bool_terms retain their original contract.

At `709d017d9` the generic and arithmetic Alethe checks accepted a
satisfiable prefix of a strict BV cycle, a lone bound on f(0), a
congruence conflict without the argument equality and the negation of an
impossible four-bit bv2nat bound. These four controls failed before the
fix. At `d7a5beb56` the full solver's Evidence path adds these checks
before validating the supplied proof steps.

| Mode | Binding and remaining costs |
|---|---|
| Direct BV | Rebuild the typed bit-blast and Tseitin prefix, stopping before either SAT call. Match commands in order and allow only resolution and constant pins afterwards. The same variable names at another width fail. |
| Reduced BV | Replay function congruence, array read consistency or datatype projection and tester definitions around the lowered prefix on a scratch arena. This repeats lowering and uses space proportional to the materialized prefix. |
| Equality and direct array | Rebuild the canonical read-over-write or congruence explanation with its orientation and selected core. This repeats equality reasoning and can reject other valid proofs of the same formula. |
| Integer and real arithmetic | Require the matching rule and sort. Compare ordered units. Decline numeral-shaped variable names that would be parsed as constants. A refutation of 0 > 1 previously verified for a free integer named 0 compared to 1. |
| Opaque and congruence UF arithmetic | Rebuild the application substitution or the Ackermann definitions and compare premises, preserving signed literals. No repeated arithmetic search to derive the premises. |
| BV-to-integer bounds | Rebuild the range abstraction and division elimination before comparing integer premises. The range reduction retains its trust step. |

These checks target internally generated envelopes. Standalone proof
parsers and step checkers still do not authenticate a source. The
canonical format may decline reordered external proofs. The replay shares
rendering and lowering code with the producer. Test further symbol and
operator collisions, independent external proofs, adversarial resource
use and cross-language consumers before promoting any evidence class
to automatic training admission. A successful step check alone remains
insufficient. The string paths in ADR-0061 still need separate treatment.

The progress_frontier repeat at `c4a0cdbf6` passed all 12 tests with
reaches 40/35/40/40/40 for BV reduction, LIA cuts, NIA UNSAT, NRA degree
and string bound. The calibrated NRA sum was 12.2 ms. BV timing was
advisory under load. No frontier baselines were changed. The broader
memory test failure above was ENOENT at child launch during a concurrent
rebuild. No byte measurement failed. An isolated copy avoids replacement
of the test executable. Other concurrent runs picked up two freshly built
Alethe negatives before the fixes, so exclude that combined run from
pass counts.

## Real Boolean abstraction under stack pressure

At `48aa064e4` the full debug binary run outside Cargo aborted with a
stack overflow on the depth-2,000 shared conjunction in
`dpll_t::tests::the_real_sort_scan_does_not_re_traverse_the_subtree_per_node`.
An isolated copy with the workspace's RUST_MIN_STACK=16777216 passed
1,708 library tests excluding reconstruct::. A locked run of eleven
integration targets including evidence and proof_export passed 353 tests.

At `590e037d4` the real DPLL solver and verifier both reach the same
Abstractor in dpll_t.rs. Visit children left first on an explicit worklist,
memoize per term and rebuild Boolean parents once. A Real equality schedules
both directions of the inequality before rebuilding the conjunction.
Subtrees free of reals pass through unchanged. Unsupported shapes still
decline. Each 256 worklist operations sample a configured deadline, including
the sort scan. A partial memo never licenses a result. Expected work is
linear in visited nodes and edges with hash lookup, with heap storage for
the working frontier and memo tables. No call stack proportional to depth
in these two walks. Other IR, lowering and checker walks remain separate.

The 17 abstraction tests passed on a 2 MiB host stack, including an explicit
256 KiB thread on a 20,000-level shared DAG and a control for atom and
skeleton ordering through ITE and equality. The 15 dpll_t and 20 lra
integration tests passed. [Debug process timings](../../../bench-results/solver-review-20261212/stack.json)
are eight before/after/after/before blocks per CPU setting, the same depth
2,000 test with --exact, 16 MiB stack and Python perf_counter_ns around
subprocess.run, including process startup. Medians on i9-12900K CPU 8
were 10.81 to 8.75 ms, CPU 18 19.24 to 16.24 ms and unrestricted 17.15
to 17.81 ms. No general speed claim or release performance inference.

## Repeatability and feedback controls

`4b3ed3f51` makes solver-review-pairs.py request the locked Cargo release
artifact, check the build and corpus worktree state, and retain executable
hash, lock hash, rustc and platform. This records local provenance without
attesting the build environment. Validate typed decline payloads, all
decider signs, reasons, timings, block order and replay state. The script
still returns nonzero for an incomplete sweep or missing SAT replay.
`5583cd2d2` adds the digest audit. Reproduce from the repository root.

```bash
d=bench-results/solver-review-20261212
python3 -m unittest scripts/tests/test_solver_review_pairs.py
python3 scripts/solver-review-feedback.py "$d"/{regression,deadlines,loaded,checked}.jsonl.gz
```

Ten controls passed. Repeating an identical archive failed as intended.
The [report](../../../bench-results/solver-review-20261212/feedback.json)
groups 3,536 calls into 220 exact source digests across four 221-path
runs. Each run must independently match the tracked population, ancestry,
trial schema and original bytes. The three older archives lack some build
metadata. The audit flags changing evidence, route, reason, duplicates,
nested decisions and verifier rejection. Contradictions and failed model
checks fail the process. A successful audit can still describe missing
proofs, errors and unstable performance. It never approves training.

The [latest run](../../../bench-results/solver-review-20261212/checked.jsonl.gz)
retained 57 files with SAT replay. Across repeats these amount to 56
distinct always-replayed inputs. Two escchar paths are byte-identical,
issue8106_2 changes between abv-online-cdclt and array-fast-path, and
unguarded_int_nonneg has nested decisions. That leaves 53 unflagged
replay diagnostics. In the [loaded run](../../../bench-results/solver-review-20261212/loaded.jsonl.gz)
bug615 was Unknown. Across runs three quantified cases change unknown
kind. Exact SHA-256 cannot isolate semantically related families. No
holdout, human preferences, independent proof corpus or causal routing
improvement is established here.

## Lazy bit-vectors, local search and benchmark failures

Reviewed changes from `dd1eb45b6` through `5d06c2eac` and `00fb4e49b`
with the solver's full feature. See the [three release runs](../../../bench-results/solver-review-20261212/lazy.json).
The fixture and executable digests belong to the local build. Obtain a new
block with the following command and repeat the release executable twice.

```sh
cargo test -p axeyum-solver --features full --release --test lazy_bv_dispatch --test lazy_bv_curated_measure --test pbls -- --include-ignored --nocapture --test-threads=1
```

| Entrance | Execution and evidence | Decision and regression control |
|---|---|---|
| `auto::solve_inner` with lazy enabled | After quantifier processing the QF residual enters `lazy_bv::solve_until` with the outer deadline. The eager calls clear the flag. Quantified handoff retains its lifting obligation. | Preserve opt-in dispatch. The inner route alone does not establish the source verdict. |
| Mutable `solve_lazy_bv_abstraction` and result-only wrapper | Abstract BV multiply, signed and unsigned divide and remainder, signed mod and optional BV ITE. One fresh variable per distinct operation. A relaxed UNSAT implies UNSAT, with no independent proof here. SAT requires original evaluation. | The old ordinal collided across widths on arena reuse. A user named `!lazy_op_0` lost its assignment after successful internal replay. Both failed independently on the parent. Require the mixed-width, prefix and hidden-operand controls in `lazy_bv_dispatch`. |
| Read-only entry and `LazyBvBackend` | A disposable arena clone preserves input IDs. The timeout includes clone cost. Remove exactly the fresh IDs disjoint from the input DAG in place, preserving other model components. Record operation counts, rounds, input count and elapsed check time. | Reject non-Boolean input and clear prior statistics. The zero-budget test confirms a timeout before search. The clone and individual evaluation calls remain non-preemptible. |
| `pbls::solve_local_search` | Seeded assignment search on supported Boolean, small BV and integer terms. Up to 25 tries of 200 + 40 × (variables + assertions) flips. SAT requires all assertions true. No refutations. Unsupported evaluation or exhausted flips yield incomplete. | Clock expiration now reports timeout. The ignored 150-case width-four comparison against Axeyum eager search ran with seed `0x7AB1_C0DE_2468_1357` and checked local SAT models. |
| `PblsBackend` | Discards the preceding stats before a check, records input count, duration, flips and restarts. | Probe backend regression checks timeout followed by invalid input. No inference about progress from stale counters. |
| Bench incremental batch and raw profiling | Both construct a cold incremental solver. Batch preprocesses the assertion set. Raw disables preprocessing and asserts in order. | `incremental_stats_are_scoped_to_one_check` checks rejection following a successful solve on both adapters. |
| Bench `CheckAutoBackend` | Isolates unwind on a disposable clone. A caught panic becomes a backend error counted as solver-error. Ordinary declines stay unsupported. Process aborts still require external isolation. | Controlled unwind and unsupported controls passed. All 49 bench binary tests passed after replacing an obsolete adapter-seed expectation with the native CDCL identity, deterministic policy and Luby default from ADR-1703. |

For H heavy nodes, the loop has at most H+1 eager calls. Refinement adds
at least one definition on every spurious round or reports a solver error.
Exact definitions and the substitution memo now survive across rounds within
one check. A single reusable assertion vector retains traversal order.
Scanning the operations still costs O(H) per round and eager search repeats.
In the shared rewriter, a 20,000-level doubled DAG aborted the previous
recursive substitution on a 256 KiB stack. The iterative traversal keeps one
frame per active ancestor and one buffer for pending arguments. Each distinct
visited node is memoized for the fixed substitution. Expected traversal cost
is linear in visited nodes and edges plus builder costs. Swapped replacements
remain simultaneous. All 214 rewrite tests including doctests passed.

| Input | Eager ms, three runs | Lazy ms, three runs | Observed evidence |
|---|---|---|---|
| mulhs08 | 4030 / 4020 / 4019 | 3956 / 4024 / 4010 | Eager timed out three times. Lazy returned unchecked UNSAT once and timed out twice after refining five operations. |
| calypto problem 9 | 384 / 866 / 395 | 13 / 26 / 14 | All six SAT models replayed. Two refinements. |
| stp 22930 | 4009 / 4071 / 4014 | 4029 / 4030 / 4019 | Six timeouts. |
| Composition | 7 / 10 / 7 | 6 / 6 / 6 | Six SAT replays. No heavy operations. |
| MobileDevice | 148 / 152 / 153 | 150 / 154 / 152 | Six SAT replays. No heavy operations. |

Fixed eager-first order, concurrent compilation and a four-second cooperative
limit make these diagnostics unsuitable for rewards. Across the five files
there were 18 replayed SAT observations, one unchecked UNSAT and 11 timeouts.
The synthetic independent contradiction also required zero refinements in
all three runs. The previous harness printed a historical eager label and
could pass with missing fixtures. A missing file or failed parse now fails
the requested measurement. Retain both strategies pending a counterbalanced
comparison with resource and proof checks. Reopen on any replay rejection,
conflicting verdict or repeated timeout amplification.

At `00fb4e49b`, the locked release solver library with `full` passed
2,030 tests including reconstruction (five test threads). The local Wasm
procedure above passed 30,392 runtime checks each in Node and Chromium
and 430 browser UI checks for each build. Node and browser glue referenced
identical Wasm bytes within each mode. SHA-256 for the bound Wasm was
`be109ed2f0416188ce50c78765056466dc0b1f93f0fe57bdf6d37b924736ff95`
in debug and
`6c2a1959a01833dfa0fea123158fe5f459846e361ed964d1e2e051ce07cd99db`
in release. This does not verify a deployed bundle or native parity.

## Array fallback and preprocessing at 069bfeae4

The read-over-write (ROW) adapter exposed two independent root causes.
First, a feasibility probe built the full abstraction and dropped it before
the delegated route ran the same reduction. Second, a catch-all retry
concealed reconstruction errors. Restricting the retry exposed an actual
missing symbol in `wide_index_store_select_is_sat_via_lazy_row`. Its reduced
roots no longer mentioned a scalar needed to reconstruct an eliminated
definition. An empty local model was enough for the reduced assertion set.

| Entrance in axeyum-solver | Control and evidence | Change and limit |
|---|---|---|
| `abv::check_with_array_elimination` | Read-over-write and eager Ackermann pairs, scalar check, projection and original evaluation. Pair count can grow quadratically. | Borrow eliminated assertions directly. Charge elimination against backend time. |
| `check_qf_abv_lazy` | Abstract reads, retain index and result identities, group by evaluated index and add violated congruence pairs. UNSAT transfers from relaxation. SAT requires original replay. | Start the deadline before abstraction. Reuse the accepted abstraction and projection in the ROW delegate. The single-read test measured two completed reductions before and one after. |
| `check_qf_abv_lazy_row` and warm variant | Same admission. If refused, inline definitions or use extensionality. Cold rebuilds each scalar query. Warm appends the new suffix where supported. | Carry the initial deadline through delegation. No change to warm selection. ROW timeout previously used the resource-limit kind. |
| `abv/lazy_ext.rs` | Diff witnesses and candidate replay. A replayed last candidate can still decide after the deadline. | Zero duration previously yielded incomplete. Require timeout with round, lemma and witness counts preserved. Round exhaustion stays incomplete. |
| ALIA, AUFLIA and declared-sort adapters | Arithmetic DPLL, online UF plus arithmetic, and e-graph EUF respectively use scratch arenas. Non-budget UF declines can retry eager. The AUFLIA wrapper withholds unproved refutations. | Charge clone time, drop online scratch before the eager clone and forward remaining time. Individual copies remain uninterrupted. |
| `preprocess::check_with_preprocessing` | Canonicalization and up to eight reduction rounds, backend, reverse definitions and replay. | An expired request previously reached a backend ignoring the clock. The zero-duration canned control now returns timeout. |
| `abv::check_scalar_abstraction` | Cold preprocessing includes a bounded PBLS probe. Its model only covers reachable variables. | Complete missing Bool, Int and 1–128 bit BV values before reverse definitions, then check original roots. Only unsupported reduction may retry. A deliberately false SAT on constant false must fail on the first call. |

The scalar completion scans arena symbols once per successful local probe.
It does not invent UF interpretations. Expensive individual reductions and
final replay can still overshoot. Recheck before changing any default.
The seven integration targets `abv_lazy_row`, `abv_lazy_ext`, `arrays`,
`aufbv`, `array_scenarios`, `array_valued_uf_online` and `preprocess`
passed 52 tests. The inventory rerun still found 27 crates, 2,353 files,
45 registered routes and 36 extra literal candidates. All ten paired
observation validator tests passed. This is a reachability and failure
audit for the listed modes. Exclusive costs and completeness remain open.

## Text evidence, checked scope and worker isolation

[Inputs, CLI lines and worker observations](../../../bench-results/solver-review-20261212/subjects.json)
cover `11462083a` and `c263c6cbb`. The pre-fix evidence probe used
`069bfeae4` solver code. A single Boolean declaration and assertion of
`p` sufficed. All three wrong results also rechecked as verified against
the same incorrect flat view. The raw script intentionally records all
assertions, including inactive ones.

| Suffix after asserting p | Previous evidence | Active query | Current CLI and evidence |
|---|---|---|---|
| `(check-sat)(assert (not p))` | UNSAT term-level | p | SAT |
| `(push 1)(assert (not p))(pop 1)(check-sat)` | UNSAT term-level | p | SAT |
| `(check-sat-assuming ((not p)))` | SAT model | p and its negation | UNSAT |
| `(reset-assertions)(assert (not p))(check-sat)` | Additional positive control | negation of p | SAT |

| Implementation | Invariant and decision | Cost and control |
|---|---|---|
| `produce_evidence_smtlib_with_script` | Non-string evidence follows `smtlib_query_assertions`. Capture the checked prefix or final active set if no check exists. Decline invalid pop and multiple checks. | One pass over recorded commands plus name lookup, scope runs and a snapshot of active terms. Check producer, wrapper and fresh parse. |
| `EvidenceWithScript::check_outcome` | Validate against the active query in the retained script. A string SAT model still has no faithful flat replay. A valid unrelated string refutation is a failed check. | Three valid refutations previously survived transfer onto the satisfiable assertion x = "a". The new test requires three original successes, three failed transfers and rejection after artifact tampering. |
| `Evidence::check_smtlib_outcome` | Reparse a supplied single query, then use the same subject checks. This is the CLI's `arena` field. Standalone ADR-0061 checking still verifies a self-contained theorem against its own premises. | A fresh parse can be expensive. No wall-time guarantee on replay. Check caller-supplied source before assigning credit. |
| Regex emptiness | Match all positive and negative regexes and both length endpoints of one retained membership. Reconstruct and compare Lean text. | Linear scan of candidates plus structural equality and checked reconstruction. A refuted subset suffices. |
| Word clash | Rebuild canonical commands, sort and cited core from the retained word equations on a cloned arena, compare and recheck the proof. | Pays one arena copy and another bounded refuter call. Noncanonical valid external proofs can fail the source comparison. |
| String length | Preserve the command tree only for the length certificate. Compare exact source forms. Skip assertions following the check. A supplied Lean module must equal the checked reconstruction. | Additional storage proportional to source size for that variant. Future-assertion control transforms a known refutable source into an earlier check. |
| Dominance and portability audits | Use active assertions for arena evidence and Lean input. String evidence receives a fresh text check in both audits. Portability tests use the text producer throughout. | Two portability tests, 14 string and scope integration tests, 10 audit and 21 CLI tests passed. These counts do not measure all 65 proof fragments. |
| Bench reader | Select before computing shape, rewriting, slicing or solving. Plain files retain the flat fast path. Scoped non-string checks project assertions and names together. Scoped strings decline. | 48 binary tests passed. The previous 49-test suite had four separate under-parse tests. Their cases are now covered by two table tests plus one new worker test. |
| Isolated BV worker | Verify the file digest and use the same query selector as the parent. Self-rechecking the wrong input previously certified both satisfiable suffixes above. A multi-check request now fails the worker protocol. | One fresh parse under the process guard. Direct worker probes supply hypothetical primary UNSAT, so a SAT result is correctly a contradiction alarm. |
| In-process BV proof | Keep proof replay at backend scope distinct from end-to-end certification. A bounded encoding cannot certify a source string refutation. | Both modes returned three SAT, two UNSAT, one end-to-end certified and one uncovered on five inputs. The string row still shows checked encoding replay with explicit subject. |

For replication build the bench binary and `smtcomp_cli` example with
`CARGO_PROFILE_DEV_DEBUG=0`. Use each of the seven distinct CLI inputs
with `--timeout-ms 60000` both with and without `--evidence`. Both modes
agreed on all seven. The raw worker probe uses the prefix above plus the
listed suffix and 15,000 ms. Use the first five distinct CLI inputs in
file order with `--jobs 1 --backend sat-bv --rewrite off --query-plan full
--prove-unsat --certify-end-to-end-unsat --end-to-end-deadline-ms 5000`
and repeat with `--end-to-end-process-timeout-ms 10000`. The debug timings
are diagnostics only. Quarantine historical results produced from inactive
assertions, unbound string artifacts, or bounded proof labels until replayed.

At `11462083a`, 2,031 full release solver library tests passed. The local
browser and Node procedure again passed 30,392 checks per runtime per mode
and 430 UI checks per mode. The bound debug and release Wasm digests were
`2dfba5249114cfaf6d1c2dc3d55ca92bdf5c60b22fca36772cc225e43c15bb29`
and `744ea3f6f96be1072924fb6e61b48a0ad521388ad4016b2927133728bedd20cd`.

The [six-sweep audit](../../../bench-results/solver-review-20261212/feedback-six.json)
adds [array](../../../bench-results/solver-review-20261212/array.jsonl.gz)
and [subject](../../../bench-results/solver-review-20261212/subject.jsonl.gz)
runs at `1a925a7e3` and `c263c6cbb`. Append `array,subject` inside the
brace expansion above. The 5,304 observations still contain 53 unflagged
SAT replay diagnostics among 220 distinct digests. Both added sweeps
exited nonzero for 55 errors and seven unavailable flat SAT replays.
All 221 blocks in each are structurally valid. The 88 UNSAT results per
sweep remain unchecked in this diagnostic. A certificate tested in a
separate CLI run does not retrospectively change these labels.

## Portfolio, cancellation and feedback consumers

| Mode and entry | Control flow, budget and evidence | Finding and decision |
|---|---|---|
| Rust solve_with_strategy, Python core.rs | Python resolves term IDs and strategy names before detaching. Eager delegates to auto::solve. Lazy abstracts and refines on the caller's arena. Auto chooses lazy at the first heavy BV arithmetic application, otherwise eager with preprocessing. The optional oracle calls Z3 and replays a returned SAT model in the comparison lane. | At 164aabe9e selection built the complete heavy-term list and visited set only to discard both. Charge selection to the caller, stop the probe early, retain the full order and visited set for actual abstraction. Poll every 256 visits, symbols and roots. Root validation, individual rewrites and replay can still overshoot. This run measured Rust, without Python or oracle timing. |
| Rust solve_with_portfolio and Python wrapper | Mutable arena shared in declared order. Return first decision, preserve the latest Unknown or all-Unsupported error. Empty is Incomplete. No consensus, independent UNSAT check or proof production. | At 164aabe9e any error including a replay alarm could be replaced by a later decision. Each attempt got a fresh timeout. At 4f8be1e1d only Unsupported and Unknown allow retries, and wall time is shared. Conflict limits remain per attempt. Keep strategy::portfolio_tests and tests/strategy.rs. |
| Integer ladder, default one worker | No fused group. After div/mod elimination try Diophantine, simplex, then DPLL subject to UF admission. Source replay projects internal symbols and guards zero-divisor congruence. | a69e7167e passes remaining time to the range probe and DPLL, and the dispatch deadline to simplex. The private single-worker FusedGroup uses cumulative weighted slices and skips expired arms. The default path bypasses this reservation. |
| Integer ladder, two workers | Cloned arenas, scoped threads, divided encoding memory, shared group wall budget, cooperative stop after decision, join all workers. Declared order breaks ties among completed decisions. Disagreement is a hard error. Worker creation failure is ResourceLimit. | Injected panic plus decisive sibling and a zero-duration group both yielded a winner before a69e7167e. A missing outcome now fails the group. Charge setup and skip expired arms. Replay each SAT arm once. Race-dependent stop requests and steps outside polls limit timing determinism. A winner on the eliminated formula can still decline on projection. |
| Thread-local controls | StopScope, RouteAttributionGuard and IntLinearPortfolioWorkersGuard restore state on Drop. Token handles can be shared. | Moving the three guards to a thread that dropped them left both stop_requested and attribution_collecting true on the installer. At 6cb28de15 three compile-fail doctests pass and the reproducer fails with E0277. This restricts callers moving guards between threads. Other thread-local instrumentation and non-LIFO drops remain open. |
| Integer relaxation and core extraction | Collect a conjunctive integer system, relax over reals, use only an infeasible relaxation as a refutation. Poll the stop token even without a deadline. | Surfacing a raced panic exposed lra.rs ignoring partial collection. With a requested stop and a false assertion, 6cb28de15 panicked in debug and reported Feasible internally in release. No external wrong SAT established. At 645fc1d7d interrupted probes return Unknown and cores decline. Fragment membership inspects the whole atom. Keep cancelled_relaxation_never_uses_an_incomplete_collection. |

The [setup probe](../../../bench-results/solver-review-20261212/portfolio.json)
contains the exact temporary test, invocations and five samples per cell.
For 12,000 multiplier goals and eight Auto entries with a 2 ms timeout,
release elapsed fell from 74.54–77.09 ms to 2.00–2.03 ms, debug from
492.61–545.58 ms to 2.02–2.09 ms. Every result was Timeout. Selection
alone benefits from a heavy first assertion. Runs were sequential, unpinned,
on a shared host. These are setup controls with no throughput or solved-count
claim. Recheck before applying the same scheduling choices to other workloads.

At ddf6f1955 the registered SMT receipt parser rejects nine previously
accepted malformed transcripts, including a conflicting earlier verdict.
All seven CLI evidence transcripts still parse. The builder separately
requires the registered UNSAT label, certification, fresh arena check and
expected text-check status. The optional trust list receives syntax and count
checks. Its contents remain outside the historical receipt hash. Do not
infer an empty trusted base from these receipts.

At 164aabe9e the six-run report rejects repeated trials even if metadata
changes, duplicate JSON keys, partial toolchain fields, unexpected trial
fields and invalid decline names. Only three named historical revisions
lack toolchain metadata. Sixteen parser and feedback tests passed together.
Nine digests vary in ordered attempt outcomes or reason codes, including
one changing final decider. Free text and timing are excluded from that
comparison. All 53 previously unflagged replay diagnostics remain unflagged.
Timings are forgeable, repeated runs share code and inputs, and no independent
preference or training eligibility follows.

The locked release workspace library run started on 1a925a7e3 excluding
axeyum-solver passed 7,155 tests across 25 targets with 16 ignored. At
80895801f the 34 full-feature release solver integration targets selected
for evidence, incremental, scoped and SMT-LIB behavior passed 374 tests
with three ignored. Explicitly requesting those three at 4f8be1e1d passed
the negated-existential case. The conjunctive case generated 84,135,781
bytes against a 67,108,864 byte cap after 256 s. The psyco-107-bv scanner
chose a conjunctive proof instead of the expected query-wide instance set.
Keep both failures visible until replay succeeds under the shipped cap.

## BitLoweringMode at 6e7da3b1d

Three selectors reviewed. Operator semantics, the whole BV file, automatic route
coverage and the SAT engines remain separate open inventories. These selectors
are configuration within a route. Neither dispatch registry distinguishes them.
In `axeyum-solver/src/backend.rs` the last mode setter wins. No Cargo feature
is required. In `axeyum-bench/src/main.rs` the two slicing flags are mutually
exclusive, restricted to SatBv and included with the policy in configuration
identity. Do not infer the effective lowerer from a route label or requested flag.

For one-shot calls follow `sat_bv_backend.rs::check_with_replay_internal`.
The backend clears prior statistics, takes the deadline, checks Boolean roots,
DAG support, nodes and projected memory/encoding costs, and may split shared
guards before the mode match. Conservative preflight can refuse a query even
if a slice would fit. The lowerers in `axeyum-bv/src/lib.rs` expect well-typed
IDs from one arena. Direct roots can also be values. They preserve every root
bit in LSB order for supported Boolean and fixed-width operations, including
the backend's admitted FP representations (exponent plus significand bits,
canonical NaNs) and three-bit rounding codes. FP and rounding modes require
full demand. Arrays, uninterpreted applications, binders and general arithmetic
require prior reduction or rejection. A valid integer equality panicked in
release through all five entries below. At `14a0c4355` the traversal rejects
the integer leaf with a typed sort mismatch. The regression
`direct_lowering_rejects_an_integer_leaf_without_losing_incremental_state`
also lowers a valid term afterwards. Treat a refusal as missing capability.

| Entry | Work, sharing and lifetime | Decision and regression control |
|---|---|---|
| Eager, default `lower_terms` | Iterative operand worklist, ordered term memo, complete vectors and structurally hashed AIG. Pay for each reachable width, memo lookups, edge copies and emitted gates even under a narrow extract. Fresh tables per query. | Retain as baseline for dense arithmetic. `production_lowering_skips_structural_demand_profile` protects the zero-analysis path. |
| Eager with `profile_bit_demand`, `lower_terms_profiled` | Adds the dense backward walk below and emits the same full circuit. Sparse selections supersede profiling. | Keep opt-in. Repeated expansion at a shared barrier formerly dominated gate construction. `structural_demand_exposes_full_child_lowering_for_narrow_extract` distinguishes observed from emitted bits. |
| DemandSliced, `lower_terms_demanded` | Reachability then a per-bit stack with visited masks per term and symbol. Union requests across consumers. Transfer local bitwise, extract, rotate, extension, concat and ITE dependencies via `is_demand_local_op`. Full operand demand at other operations. Emit in term order. Arena-sized indices and optional slots across active widths can still dominate a small cone. | Keep opt-in for narrow structural reads. `demanded_structural_ops_match_evaluator_exhaustively` and `demanded_lowering_unions_disjoint_shared_slices_and_completes_model_bits` cover local transfer and lift. |
| RangeSliced, `lower_terms_range_demanded` | `DemandAdmissionScreen` indexes arena terms, counts uses and estimates savings from the envelope of exclusively sliced extract sources. Defaults require 256 available bits, 128 avoided and 50% at estimate and exact checks. Reverse topological unions hold four inline ranges before conservative full promotion. Exact work budget 50,000. | Only `Applied` emits sparse bits. `NoCandidate`, `InsufficientEstimate`, `AnalysisBudgetExceeded`, `InsufficientExactSavings` resume eager under the same deadline. Keep opt-in. `estimated_and_exact_savings_floors_have_distinct_fallbacks` pins 56 vs 57 bits and lift maps. Budget, fragmentation and expired deadline controls in the same module pass. |
| IncrementalLowering::lower | Persistent eager memo and growing bit ranges in one arena. Terms outlive assertion pops. No repeated admission or sparse selection here. | Preserve full maps across future consumers. `incremental_term_bit_ranges_grow_with_the_arena` guards reuse. Exclude from one-shot timings. |

All three modes feed AIG to CNF, then SAT search. Deadline expiry can stop
analysis or solving and is distinct from deterministic range fallback.
Sparse maps permit `complete_omitted_symbol_bits` to zero-fill irrelevant bits.
Lift through CNF inputs and any plan, then `replay_model` checks original
assertions. Evaluation failure yields unknown and a false assertion raises a
backend error. Checked inline DRAT covers the encoded CNF. Translation and
kernel reconstruction require separate checks. In solver test
`all_lowering_modes_preserve_replay_and_inline_proof_on_shared_arithmetic`,
each mode replays SAT and checks the contradictory encoding on shared
512-bit arithmetic and a high slice of a 4096-bit symbol, with range applied.

[Release probe and observations](../../../bench-results/solver-review-20261212/demand.json)
include source, compiler and raw nanoseconds. Use clean per-revision targets
and save the embedded source as `/tmp/axe-demand42.rs` before running.
Five rotating rounds per width (64, 128, 512, 2048) leave one extra first
position. Each of 720 calls agreed with ground evaluation on four small
assignments, including carry. These 2,880 paired checks share inputs and
exercise little high-bit diversity. No independent solver labels were produced.

| 2048-bit median µs | Eager | Profiled | Dense | Range |
|---|---:|---:|---:|---:|
| Full sum, 7ececf464 | 1390 | 23087 | 23055 | 1383 |
| Full sum, 14a0c4355 | 1371 | 1429 | 1456 | 1410 |
| Low byte of sum, latter | 1376 | 1438 | 1419 | 1356 |
| Low byte of symbol, latter | 121 | 127 | 5.12 | 4.16 |

At `d64785e36` the first demanded output of each arithmetic barrier marks
its full operand expansion in recycled reachability storage. This cuts a
width-w binary sum's demand requests from w + 2w² to 3w (8,390,656 to
6,144). `dense_demand_expands_each_arithmetic_barrier_once` guards that
bound. Emitted term and symbol counts and range decisions matched in all
paired rows. Version both request counters when learning costs. Comparing
raw requests across this change confounds implementation with input size.
These short shared-host timings support eliminating repeated analysis.
They do not estimate end-to-end speedup, peak allocation or the population
frequency of profitable slices.

## Quantified proof routing and export

The [trace, reproduction commands and hashes](../../../bench-results/solver-review-20261212/export.json)
follow up the two earlier release failures. At `40b60457b`,
`scan_proof_fragment` gives the positive universal instance-set search
priority when there are multiple eligible assertions, including a conjunction,
and the free Boolean count fits its search. The old single-conjunction
selection missed a sibling needed by psyco-107-bv. The regression checks
fragment choice without requesting the expensive proof.

In the conjunctive case, global name scans repeated across shared definitions.
The printer caches reserved local share names per module and skips empty
sets. The kernel now generates the shorter private gate prefix `axG.`.
A byte comparison of both complete exports equals exactly 912,896 prefix
substitutions. Both processed 15,705 commands. A local collision control
exercises a binder and a declaration together. From `4f8be1e1d` to
`7ececf464`, the module fell from 84,135,781 to 61,313,381 bytes.
The interval from kernel closure through spooling fell from 213.08 to
1.64 seconds. Total elapsed went from 355.83 seconds (size refusal) to
117.22 seconds (pass). These single observations on a shared host include
changes to both naming and printing. The earlier 256-second failure shows
the variability. This says little about ordinary proof costs.

At `eca90acab`, three quantified BV spool writers enforce the same 64 MiB
limit during writes, before reading the module into a string. The final
guard remains. This bounds file bytes, not kernel memory, traversal after
write errors or other in-memory exporters. The three explicitly requested
release tests passed in 122.85 s (conjunctive), 32.46 s (instance set) and
2.94 s (negated existential). Those checks cover the Rust kernel.
Independent Lean 4.34.0-rc1 and 4.32.1 each timed out after 600 seconds on
the smaller conjunctive file. Neither initial run completed.
A longer run with pinned Lean exposed a deterministic isDefEq limit at
line 54. The first 55 lines failed at 200,000 heartbeats and passed at
two million and twenty million. The original 61,313,381-byte module
subsequently passed pinned Lean at twenty million, four threads and
a 65,536 KiB thread stack. It took 1,271.48 seconds and 14,325,744 KiB
peak RSS. The exit status was zero with one definition-style warning.
The printed axiom footprint contains the two BV values, the source
hypothesis and excluded middle. This is a conditional refutation.
See the external follow-up in the linked export JSON for exact names,
hashes and limits. No default limit changed.
Keep export success, kernel checking and external acceptance separate.

## Revision and test interference controls

At `14a0c4355` release `bug330_honors_config_timeout` encountered an
internal Boolean symbol reused as an integer by unconstrained elimination.
Restarted counters in `InverterCtx::fresh` also silently interned two
requested fresh Booleans as the same TermId(0). No wrong verdict was
demonstrated from that alias. At `6e7da3b1d` start a pass at the arena
node count and skip occupied internal names, including when a caller
supplies a restarted counter. Preserve the separate user namespace.
`restarted_inverter_counters_do_not_alias_internal_symbols` failed before
the fix. All 215 rewrite checks including doctests passed after it.
The release deadline suite and five additional bug330 runs passed.
Debug and release Wasm each passed 30,392 Node checks, the same number
in Chromium and 430 playground checks.

That revision also exposed intermittent missing Handelman certificates
in the release library suite. Fifteen isolated runs of the failing case
and 30 runs of its module passed. With five threads, run the full-feature
solver library test binary with filters `watchdog_tests nra_handelman_cert
memory_limit_tests each_producer_reports_its_own_reason`. At `6e7da3b1d`
26 of 40 invocations failed with 123 failed tests, including six misses of
the original disjunct. Locking the simulated memory-pressure writers left
ordinary proof readers exposed. At `4d50aacd0` the eight writers run in
exact-filter subprocesses with a positive test-count assertion. Read live
RSS before its high-water mark so new allocations between reads cannot
spuriously violate the unchanged tolerance. All 40 debug and 40 release
repetitions passed (36 tests each). Real concurrent callers still share
the process watchdog. Do not turn a resource-induced certificate absence
into a mathematical negative or a preference against a theory engine.

## ModelPreference at 8c61e42d5

This reviews the three `backend.rs` policies, separate from route quality
and proof coverage. They modify model selection within an existing route,
without a separate dispatch or attribution label. `SolverConfig` exposes
all three without native features. The full solver supplies the text,
session and incremental entrances below. `AXEYUM_MODEL_PREFERENCE` and
`AXEYUM_MODEL_PREFERENCE_PHASE` use process-wide cached settings. Invalid
text values panic on consultation. Builders can override the default.
In sessions `:model-preference` overrides the config for subsequent checks.
An unrecognized option value returns an error. The phase setting is off
by default and consulted only for non-Any preferences. There is no random
seed drawn for selection.

| Policy and entry | Execution, cost and evidence | Decision and control |
|---|---|---|
| Any (default) | Neither a forced decision polarity nor a finishing pass. Preserve the solver model and its assurance as returned. | Retain for baseline costs. `model_preference_2140` compares default and explicit Any. |
| PreferZero or LeastUnsigned, phase enabled | `sat_bv_backend.rs::primary_sat_search` passes false to native CDCL via the phase-aware DRAT entry. Incremental construction and reconfiguration set the CNF phase. Decisions include gates, so a false decision need not clear an input. Direct backend calls stop after ordinary lift/replay. | Keep phase forcing optional. Search order can change timeouts and work under limits. `the_forced_phase_reaches_the_one_shot_backend_when_on` and `prefer_zero_reaches_the_warm_engine` exercise both paths. |
| PreferZero, text and session | `solve_smtlib_with_model` calls `apply_model_preference` after string retries. Clone the flat SAT model when assertions exist. `session_model_preference` takes ownership after the word route and includes temporary assumptions. Try false or clear set bits high to low in declaration order on Bool and BV widths 1–128, excluding declared packed strings. Revert on replay error or false. | Greedy single pass. Earlier rejected bits need not remain necessary after later edits. Keep as a witness presentation option. The identity and moved-model controls require actual replay. |
| LeastUnsigned, text, session and `solve_smtlib_least_witness` | First try signed magnitude bounds 1, 16, 256, 4096 on eligible BVs. Skip width one, tautological rungs and unsupported widths. The direct subset API filters by supplied names and avoids recursive ladders. Clone the assertion vector and append two signed bounds per active symbol to the same arena. Solve under PreferZero with at least 250 ms remaining when bounded. On SAT check the extended query, shrink inside it and recheck the original. Retry on missing/invalid candidates, UNSAT, unknown or error. Fall back to shrinking the original SAT witness while time remains. | The returned bound concerns signed magnitude. Neither global unsigned optimality nor infeasibility at a skipped rung follows. Treat failed rungs as missing optimization evidence. `least_witness_finds_the_magnitude_one_wrap`, subset, fallback, assumption and session controls guard semantics. |
| PreferZero and LeastUnsigned, warm incremental | After initial replay `incremental.rs` uses the same greedy strategy for both, with sorted model entries excluding internal symbols and replay against active assertions and assumptions. No magnitude ladder here. The engine retains solver state across checks. | Keep this distinction in training data. Never infer a signed bound from the policy name or a model from a different scope. |

The shrink limit is 4,096 evaluations and a time allowance equal to elapsed
solve time with a 100 ms floor, capped by the query deadline. Each may
replay all assertions. Existing entries use binary search in a sorted
vector. Model copies scale with the complete witness. Ladder attempts can
add four solver calls and retain generated terms. At `6e7da3b1d` session
finishing restarted the timeout and changed an already expired witness
from 127 to 0. At `8c61e42d5` the clock starts with the deciding check,
construction reduces rung time and finishing polls cancellation.
`session_finishing_keeps_the_witness_after_timeout_or_stop` covers both
modes without sleeps. A replay already underway may overrun. Finishing
does not promote an undecided query or certify UNSAT. Other backends
need their own evidence. The 17-test release preference suite passed.

[Raw preference probe](../../../bench-results/solver-review-20261212/preference.json)
uses the same 53 flat QF_BV selections from regression/qf_bv,
regression/cvc5/qf_bv and micro. Six orders per process cover every
permutation. Processes ran phase off then on. Of 1,908 calls, 360 hit
parse gaps, 324 replayed SAT against nonempty assertions and 1,224
returned UNSAT without a separate proof audit in this probe. All six
settings agreed on the same 43 parsed files. Within each setting the six
outcomes and declaration-value digests matched per file.

| Phase and policy | SAT digests changed vs Any of 9 | Sum of per-file median SAT ms | Same for 34 UNSAT |
|---|---:|---:|---:|
| off, Any | 0 | 1.015 | 6.254 |
| off, PreferZero | 1 | 1.068 | 6.256 |
| off, LeastUnsigned | 3 | 2.851 | 6.266 |
| on, Any | 0 | 1.001 | 6.213 |
| on, PreferZero | 1 | 1.072 | 7.689 |
| on, LeastUnsigned | 3 | 2.811 | 7.684 |

The times include parsing and finishing, excluding the probe's independent
replay. Small totals and fixed process order preclude general speed claims.
These are changes in witness values, with no human preference signal.
At `eb25251fb` benchmark v40 records and hashes normalized solver defaults
including effective phase, warm trail and canonical cache. The previous
fingerprint omitted these inherited settings. Separate processes distinguish
six settings and collapse equivalent spellings. The regular gate rejects
policy drift. The memo reader rejects missing defaults and mixed versions.
Historical v39 rows cannot establish equality of unrecorded policy settings.

The locked full-feature solver release library passed all 2,039 tests at
`4d50aacd0`. At `eb25251fb` the benchmark binary's 48 debug tests,
two integration tests and 13 Python gate/reader tests passed. These runs
do not establish workspace-wide coverage or the reliability of a learned
policy.

## RouteOutcome and resource attribution

Production path at `23ccdb3b2`, default Rust surface, measured with
`--features full`. Follow `solve_smtlib_with_model` through
`solve_smtlib_at_string_bound`, `solve`, `check_auto`, the string gate
and the optional retries into `last_route_attribution`. Explained dispatch
can also own a RouteTrace directly. In `axeyum-solver/src/route_trace.rs`
the outcome and elapsed vectors grow together in execution order. Appending
is amortized constant plus owned detail bytes. Absorb clones the incoming
entries, preserves the outer feature scan and resets the segment clock.
It now propagates the first partial boundary. Ordinary schema 3 JSON and
equality ignore clocks. Timed JSON adds elapsed nanoseconds. Neither
representation establishes proof validity.

| Variant and mode | Control flow, interpretation and decision |
|---|---|
| Probe, direct | Parse start and feature scan mark work without a verdict. A source retry that had input but found no verdict now records a probe. A missing input produces no attempt. Keep in cost accounting and exclude from decision rates. |
| Probe, residual | When bounded retries or quantified handoffs withdraw a result, keep the elapsed segment and demote the intermediate decision. An inconclusive string gate demotes its own subqueries even on unknown input. Retain the history for diagnosis. |
| Decided, direct | A local SAT or UNSAT appends its polarity. The last surviving decision supplies the reported decider. A result from a subquery does not discharge the source obligation. Compare the terminal result and re-evaluate original assertions before crediting SAT. Keep proof status separate for UNSAT. |
| Decided, deferred | When an earlier candidate wins after more attempts, reattach its measured segment once. The last entry can win without being the most expensive. Keep the deferred-verdict and total-preservation controls. |
| Declined, route | A typed refusal, budget, inapplicability, incomplete search or candidate rejection permits fallback. A later success can coexist with all of these. Preserve the tag and diagnostic, never label an intermediate decline as a wrong answer. |
| Declined, front door | Ingest budget exhaustion now closes the parse segment with the actual typed reason. Gate withdrawal records its own reason. Passing an earlier unknown through eight inactive string fallbacks used to multiply it by eight additional observations. Reject attribution to those stages on the guarded non-string regression. |

`RouteTrace::bound_by` scans recorded segments and takes the last maximum
on ties. On partial input the open segment can dominate. The Python reader
now suppresses attribution on mixed timing or when the open segment reaches
the maximum, and the sweep report withholds incomplete shares. It rejects
duplicate fields and invalid timing, partial markers and verdicts. A later
explicit unavailable reading supersedes an older decision. Treat elapsed
time as the interval between recorded events. It includes intervening work,
can omit a tail, and cannot identify every internal solver call.

At `5c43770c6`, nested TLS collections own separate trace and dispatch
depth frames. Dropping a child restores its parent. A live instruments
guard stays on its installing thread. Out-of-order drop removes only its
slot and the latest remaining installation wins. Publication assigns
sequence under the board mutex. Arc snapshots allow cloning and destruction
of instrument values outside the lock. These changes address observed
cross-query credit, lost snapshots and lost partial status. Four regression
controls failed before the fixes. Tests cover both guard orders, two
compile-fail examples and the route/live library paths. Repeated progress
snapshots still clone the accumulated trail. For n entries this can copy
quadratic total data. Profile long installed-board traces before introducing
incremental snapshots, which would require a consistent read boundary.

[Raw ABBA samples and probe](../../../bench-results/solver-review-20261212/board.json)
compare `8c61e42d5` with `5c43770c6` in release. Each column uses 16
samples of 500 calls to one small QF_BV query, 48,000 SAT replays in total.
Median ns/call changed from 61,781 to 63,374 uninstrumented, 62,182 to
64,874 with TLS and 64,808 to 67,534 with TLS and a board. The baseline
also moved. The separate u64 publish/sample loop at 100,000 calls/sample
rose from 45.16 to 72.20 ns/call. Retain snapshot ownership for correctness.
These observations give no workload-wide speedup or overhead guarantee.

### Decline producers still under review

ADR-8441 at `9cd1b4803` distinguishes Timeout, ResourceLimit, MemoryLimit,
NodeBudget and EncodingBudget in Budget. This grows the public Rust enum.
Exhaustive clients need five arms and strict schema 3 readers need the new
names. Historical Other text cannot recover the original cause. The equal
detail control exercises all five tags across timed and untimed, ordinary
and deferred serialization. Local expansion bounds still use Other.
A 1 ms nonlinear query exposed a clock recorded as ResourceLimit. DPLL(T),
NRA, optimization, integer-width, finite UF and ingest paths now preserve
more of the original stop cause. A cooperative stop must remain distinct
from a measured timeout.

| File in axeyum-solver/src | Producer and remaining validation |
|---|---|
| nia_linearize.rs | NiaRelaxationSliceExpired tests the remaining slice before a round. The old zero-timeout test observed Other upstream. It now tests general timeout only. NiaRefinementRoundCapReached follows failed replay at the cap. NiaRelaxationReplayFailed applies with refinement disabled. NiaRefinementNoNewLemma means refinement added nothing. Drive each branch independently. |
| nia_square.rs | SquareCoefficientGuardExceeded protects intermediate arithmetic and has an oversized-coefficient control. SquareWitnessReplayFailed needs an invalid witness control. |
| auto.rs, integer and real | IntBoxEnumerationCapExceeded limits enumeration. CoercionRelaxCouplingFailed and int_real_relax.rs RealRelaxationSatDoesNotTransfer concern witness transfer. Check each against source replay. |
| auto.rs, quantified | MbqiCandidateUnchecked and MbqiQuickReplayFailed distinguish a missing check from failed replay. QuantOwnershipDecline and QuantOwnershipInconsistency are admission diagnostics. Test each guard independently. |
| auto.rs, CAS | CasNormalFormDisagreement, CasDivisibilityCertificateFailed and CasIdealCombinationFailed need independent faults at the three certificate boundaries. |
| auto.rs, backend | UnsupportedDetail Backend includes datatype refusals. OwnershipInconsistency records a dispatch mismatch. VerifierRejected Backend joins UF finite-model replay failure and pre-LIA backend error. Split or inspect producer identity before assigning a negative label. |
| smtlib.rs | IngestRefusal includes parser refusals. The malformed-script control establishes this path. Resource exhaustion has a separate typed exit. |

### Nine diagnostic sweeps

Add the [board](../../../bench-results/solver-review-20261212/board.jsonl.gz),
[limits](../../../bench-results/solver-review-20261212/limits.jsonl.gz) and
[stage](../../../bench-results/solver-review-20261212/stages.jsonl.gz)
archives to the six earlier ABBA runs. The last two deliberately set
`AXEYUM_MODEL_PREFERENCE=invalid` in the parent to test the worker's
versioned AXEYUM environment reset. Do not infer clean worker settings
for older archives. Each of the three runs exited 1 for incomplete evidence.
Each had 57 flat SAT passes, seven SAT without a flat pair, 88 unchecked
UNSAT, 14 unknown and 55 errors in 221 paths. No category changed between
limits and stages. Their 56 unknown calls split 41/15 and 44/12 between
Incomplete and Timeout. Of 70 timeout declines in limits, 64 came from
eight inactive string stages per affected trace. Stages records four
timeout declines and six resource-limit declines. The controlled test
isolates the duplication. Variable timeout counts preclude attributing the
full difference to the fix. Median sum of elapsed segments divided by
solve time was 95.16%, 95.00% and 94.92% respectively. No sum exceeded
its solve interval. Stages exercised 28/45 registered names and 20 others.

The [digest audit](../../../bench-results/solver-review-20261212/feedback-nine.json)
covers 7,956 calls and 3,978 complete nonempty timed traces. The independent
reader found 18,290 declines, 10,676 probes and 2,752 decisions and matched
every recorded final polarity. Among 220 input digests, 56 always passed
flat SAT replay and 52 had no flags. There were 25 attempt-sequence changes,
including changes to instrumentation itself. Retain the raw versions and
group duplicate inputs before splitting. A stable replay is a diagnostic
of this inspected population. There are zero human preferences or approved
training rows.

At `23ccdb3b2` seven locked full-feature release suites passed 154 tests
including `route_attribution`, `route_trace`, `quantified_route_trace`,
`decline_detail_typed`, `deadline_honored`, `smtlib` and `quantifiers`.
The two new attribution controls failed before the fix. The reader's 19
controls and 64 Python tests across outcome ledger, pairs and inputs passed.
This closes the three outcome representations only. Their producers and
all route-specific contracts have separate review obligations.
The locked full-feature release solver library passed all 2,045 tests
in 74.63 seconds on the same revision.

## Literal and witness checks at `20c0cbec1`

In `axeyum-smtlib/src/parse.rs`, `decode_string_code_points` feeds the
bounded encoder, word and membership routes, regex and source evaluator.
`string_literal_code_points` also feeds the solver's string length
certificate path. A signed hexadecimal prefix accepted by Rust turned
both `\u+041` and `\u{+41}` into A. In the release `route_pairs` example
with 3,000 ms on `23ccdb3b2`, substituting either spelling for L in
`(set-logic QF_S)(assert (= "L" "A"))(check-sat)` produced SAT.
Each now gives UNSAT by literal inequality. The valid controls
`\u0041` and `\u{41}` still give SAT. These are direct literal checks
without an independent UNSAT proof. This change is correctness-critical
even if the tracked corpus has no such script.

The decoder now checks ASCII hex syntax, looks ahead at most six bytes
after the opening brace, and advances through UTF-8 without collecting
a separate character array. Invalid escape syntax retains the backslash.
A direct U+30000 is now refused like its escaped form. The certificate
API also refuses an unpaired interior quote. The separate witness checker
`SourceStringSatProblem::replays` formerly accepted out-of-alphabet
characters on unused bindings. Validate every submitted code point before
evaluating, including on a trivially true assertion. Three controls failed
on the prior implementation. Keep valid upper boundary, doubled quotes
and malformed escape cases alongside them.

[Decoder harness and samples](../../../bench-results/solver-review-20261212/literal.json)
measure nine optimized calls per case in fixed order. Each repeated
unterminated `\u{` used to scan the suffix, giving quadratic total work.
At 8,192 repetitions median time fell from 21,086,760 to 39,773 ns.
The same count of `abc` took 40,904 then 23,043 ns and valid
`\u{41}` took 165,448 then 36,883 ns. These are isolated warm
measurements with equality checked for those three families. No
whole-query throughput inference follows. Locked debug SMT-LIB tests
passed 403 checks including docs. The solver's two debug suites passed
82 fixed-splice and 104 text-door tests before the final public helper
quote check.

At `20c0cbec1` the eight full-feature release suites passed 237 tests,
including both string targets. The [tenth sweep](../../../bench-results/solver-review-20261212/literals.jsonl.gz)
again exited 1 with the same 221 categories, 55 errors and seven
unavailable pairs. [All ten sweeps](../../../bench-results/solver-review-20261212/feedback-ten.json)
cover 8,840 calls with unchanged counts of 56 always-replayed and 52
unflagged SAT digests. No training rows were approved.

## Combined evidence through 592bc8ba5

The [evidence lane](solver-review-c.md) measured 73/88 checked UNSAT
reports with a 3 s solver parameter and two further checks in offline mode.
The 19 exports and 33 direct clausal proofs overlap those sources. Four
induction claims have checked subgoals only. Of 59 emitted modules, 45 were
structural and 14 theory-bearing. Neither category adds a library fact here.

[Finite review](solver-review-a.md) through `c1c1deb4a` and
[session review](solver-review-b.md) through `971c13dcc` are included.
The 221-path comparison has three unstable runs on bug615 and one complete
three-lane run losing its SAT answer to Unknown. No opposite decisions
were found. Do not rank policy changes on this comparison. All 18 quantified
labels occurred after adding eight targeted controls, five of which exposed
and then verified a source replay fix. The full implementation review stays
open. Outside the tracked corpus another 443 tracked SMT-LIB inputs have
431 distinct hashes and six parser refusals. File reconciliation now checks
the visible folder totals as well as the path lists.

## C outcome and decline coverage

Run `python3 scripts/solver-review-outcomes.py bench-results/solver-review-c/joint/stack-3.jsonl.gz`
to reproduce [the 45 rows](../../../bench-results/solver-review-c/joint/outcomes.tsv)
at `c5b683572`. This joins schema 3 fields to the current checklist and
strict reader vocabulary after validating the archive. Each event belongs
to one of two traced calls per path. A path contributes once per variant
even after a retry. Errors account for 110 of 442 calls outside CheckResult.
For the other 332, the top-level counts were 126 SAT, 176 UNSAT and 30
unknown. Of the unknowns, 22 were incomplete and eight timed out.
Never infer the top-level kind from a nested refusal.

The 3,226 attempts split into 304 decisions, 1,304 probes and 1,618 declines.
Multiple decisions can occur on the same path. The 22 budget declines
included 14 resource limits and eight timeouts on eight distinct paths.
All 346 unsupported declines had a name, including 216 backend, 100 ingest
refusal and 30 quantified ownership decline events. The other 1,250 declines
split into 884 inapplicable and 366 incomplete attempts. The runs exercised
3/3 result, 2/7 unknown, 3/3 outcome, 4/6 decline, 2/10 budget, 0/11 verifier
rejection and 3/5 unsupported detail variants. Zero means unseen here.

`route_trace.rs::render_json` distinguishes the two unsupported forms by
the name and detail fields. Both UnsupportedDetail and VerifierRejected can
be named `backend`. Group by reason before counting names. The strict ABBA
reader checks the tagged field set and allowed names. The historical reader
permits missing names. Use the strict reader for these counts.
`python3 scripts/tests/test_solver_review_outcomes.py` compares the Rust
renderer arms with all 26 strict payload names, checks each valid shape,
then rejects an altered name, a dropped name and an injected verdict for
each. A repeated-attempt fixture checks both meanings of `backend`. These
synthetic checks exercise the consumer. They provide no evidence that the
solver reached a particular refusal or correctly rejected a candidate.

## Integrated A, B and C release at a9534e8ed

The tested merge on `main` contains A at `59dcc7761`, B at
`ea83e42f5` and C at `d1a6f7ae6`. The integrated push passed its
repository gate and the 36 Python review-tool tests passed.
The [fresh release archive](../../../bench-results/solver-review-c/joint/stack-abc.jsonl.gz)
contains all 221 paths, with four trace-off/on/on/off trials per path,
a 3 s solver parameter and a 60 s worker watchdog. Run
`python3 scripts/solver-review-pairs.py` to reproduce. All 221 blocks
passed strict structural validation. The driver returned exit 1 for
the 55 error-class inputs, consistent with its worker policy.

The archive contains 57 flat SAT replays, seven source-word SAT
replays, 88 UNSAT without checks in this driver, 14 unknown and 55
errors. Compare with the previous complete archive using the
[feedback report](../../../bench-results/solver-review-c/joint/stack-abc-feedback.json).
No opposite verdict or replay failure appeared. The only decision
gain is the previously unstable `bug615`, from unknown to a source-word
replayed SAT. Four matched trials establish the behavior in this
run. The earlier unstable runs preclude attributing the gain to a
specific change. The [outcome table](../../../bench-results/solver-review-c/joint/stack-abc-outcomes.tsv)
reports route and reason coverage for the integrated execution.

Trace-off PAR-2 averaged 1,955.2 ms on the previous archive and
1,908.4 ms on the integrated run, including unchecked decisions.
The corresponding observed p95 solve times were 993.2 and 600.9 ms.
These observations came from distinct runs on shared hardware.
They justify another paired comparison, with no speed attribution to a
particular lane or launch policy. The inputs were used for development
and contain zero human preferences.

The [family table](../../../bench-results/solver-review-c/joint/stack-abc.tsv)
combines the paired solve measurements with
[a separate RSS repeat](../../../bench-results/solver-review-c/joint/stack-abc-rss.jsonl.gz)
of the identical executable. All 221 repeat categories matched.
Maximum worker RSS was 81,796 KiB on the array/BV case
`issue8106_2`. Traced p95 solve time was 643.7 ms. Mean traced minus
untraced solve time was −0.67 ms, so the run does not resolve the
cost of instrumentation. RSS measures a whole worker and cannot
identify the stage with the highest allocation.

The [same-revision proof sweep](../../../bench-results/solver-review-c/joint/stack-abc-evidence/families.tsv)
verified 73 of the 88 source-bound reports. All 88 paths and digests
match the integrated release archive and the previous proof sweep.
Every report kind, fresh verification status and export presence agrees
with the prior proof sweep. Eight sources still lack faithful lowering.
Seven return UNSAT without a report certificate. The 19 exports and the
33 passed direct clausal controls overlap the 73 source-bound reports.
All changed-source and damaged-proof controls required by the driver
passed. The two slowest report workers took 28.88 and 28.52 s on the
linear real fixtures despite the 3 s solver parameter. That parameter
does not cover all report generation, reconstruction and checking work.

### Linear real proof-classification cost

The two 28 s report outliers spent 28.75 and 28.40 s in the diagnostic
classification span. Evidence production took 0.42 and 1.14 ms.
Classification trial-builds a Lean proof to choose a reconstruction
route. It is an additional operation after report production.

The [probe](../../../bench-results/solver-review-c/joint/stack-abc-evidence/lra-scan.rs)
times a direct reconstruction in both input orders. Its
[results](../../../bench-results/solver-review-c/joint/stack-abc-evidence/lra-scan.tsv)
use the same full-feature release solver library at `a9534e8ed`.
Compile with `rustc --edition 2024 -O -L dependency=target/release/deps
--extern axeyum_solver=<full-feature release rlib> lra-scan.rs`.
Each order starts a new process. The rlib SHA-256 was
`bab13f03ef078288cb542e6615a314314052c581ba85a0e723d0b96090a6f2e8`.

The first constructed-real context took about 32.1–32.3 s in both
orders. The second took 164–176 ms. Reconstruction took 0.48–1.62 ms,
and the final kernel type check succeeded for all four terms.
Classification after warming the prelude took 200–597 ms and still
selected LRA. Cold and warm classification therefore need separate
telemetry. The direct phase timings do not add up to the independent
classifier call and support no change to its acceptance checks.

Across all 88 integrated report workers, measured wall time summed to
100.51 s. The classifier accounted for 73.87 s, production for 24.33 s,
and retained checking for 0.70 s. The remaining 1.61 s includes both
source checks and process overhead. Twelve workers exceeded the 3 s
solver setting. Seven classifier spans and five production spans
exceeded it. This budget therefore cannot be used as a wall-time cap
for evidence collection, even if the classifier is removed from the
measurement. The prior sweep had the same coverage and 13 overruns.

### Evidence-production budget sweep

The five report-production overruns were rerun in fresh processes at
250, 1,000 and 3,000 ms. Alternate the starting mode by source ordinal.
The [30 measurements](../../../bench-results/solver-review-c/joint/stack-abc-evidence/evidence-budget.tsv)
bind every trial to its source digest. Compile
[the Rust probe](../../../bench-results/solver-review-c/joint/stack-abc-evidence/evidence-budget.rs)
against the same full-feature release rlib used in the classification
probe. Invoke [the driver](../../../bench-results/solver-review-c/joint/stack-abc-evidence/evidence-budget.py)
with the archived `unsat.jsonl` and the probe path. Each trial has a 20 s
watchdog, an 8 GiB address-space limit and a 128 MiB stack limit.

The two Diophantine and two string-length inputs all solved in under
18 ms. Report production took 3.12–3.68 s across the three settings.
Both report routes attempt optional Lean reconstruction after obtaining
a source-bound certificate. The budget sweep excludes fragment
classification and replay, so these times are independent of the
constructed-real classification cost above. No individual reconstruction
span was measured here.

The induction input returned unknown in both modes at 250 ms. At
1,000 and 3,000 ms, decision took 0.70 and 0.60 s. The corresponding
report took 1.71 and 3.60 s and returned uncertified UNSAT. The evidence
fallback can repeat quantified search with the original timeout.
These measurements make decision and report production separate
resource targets. They contain no new proof coverage or preference labels.

The quantified retry now uses the time remaining on the original
evidence deadline. A release comparison on `guarded_parity_range`
tested baseline `a9534e8ed` and candidate `a54700c1a` in baseline,
candidate, candidate, baseline order at each setting. All four runs at
250 ms returned unknown in about 252–253 ms. At 1,000 ms the reports
fell from about 1.707 s to 1.001 s. At 3,000 ms they fell from about
3.605 s to 3.001 s. All eight decided reports still returned
uncertified UNSAT. This comparison concerns the quantified retry on
one input. The separate Lean reconstruction costs remain.
See the [raw pairs](../../../bench-results/solver-review-c/joint/stack-abc-evidence/induction-budget-abis.tsv).

The [88-report repeat at `09796a472`](../../../bench-results/solver-review-c/joint/stack-abc-evidence/retry-unsat.jsonl)
preserved every report kind, fresh verification status, changed
source rejection status and proof export status. The validation
summary still reports 73 verified, eight unfaithful and seven bare
UNSAT results, with 19 exports. The 33 clausal controls in that
summary are the previous exact-subject run.

## Cargo build surfaces at 8fc6e5f4e

The [reproducible Cargo census](../../../bench-results/solver-review-c/joint/build-surfaces.json.gz)
lists 27 workspace crates and 923 targets. These include 603 tests,
260 examples, 18 benches, 16 binaries and 26 library or procedural
macro targets. The target records carry source paths and required
features. Rebuild with `python3 scripts/solver-review-build-surfaces.py`
from the repository root. The file inventory still reconciles 2,356
Rust paths. Targets and source files are distinct populations.

The five standalone manifests are the CAS capability harness, the
renderer and three MIR fixtures. The CAS harness links the workspace
solver with `full`. The renderer is a separate package. The MIR
contract fixture links `axeyum-verify`. The other MIR fixtures supply
compiler-lowering inputs. Root workspace build results cannot be
applied to any of these five as standalone package results.

| Locked dependency graph | Normal and build packages |
|---|---:|
| Native solver default | 18 |
| Native solver with only `full` | 44 |
| Native solver all features | 161 |
| Python binding package default | 56 |
| Wasm binding package default on wasm32 | 55 |

Z3 0.20.0, z3-sys 0.11.0 and cc 1.2.63 occur in the all-features graph.
They are absent from the other four graphs above. The census records
Cargo resolution for these exact feature and target selections. It
does not measure compile cost, activate required features for every
target, or establish runtime coverage.

### Solver integration gate coverage

The prior suite census counted whole-word mentions in the push hook.
It reported 57 of 358 solver integration suites. Eight suites were
matched only in comments, including the explicit exclusion of
`route_attribution`. Another was matched in text outside a solver
test invocation. The corrected census recognizes the hook's direct
solver test commands, its wrapper and static suite loops. It reports
48 suites from the prior hook. This is invocation coverage, including
conditional gates, so it is not a count of executions on every push.

Added `smtlib_session` to the nonempty full-feature dispatch gate.
That brings the census to 49 named targets, with 309 excuses and 308
unreviewed entries. The seven newly uncovered suites without excuses
are tracked as unreviewed. Two already had entries. Controls reject
comments, echo statements, commands for other crates, and argument
filters passed after `--`. They accept the actual static loops and
wrapped commands used by the hook.

Five previously uncovered native suites ran with `full`. The SMT-LIB
suite initially found three reset fixtures that assumed declarations
would persist in local mode. The fixtures now request global mode
explicitly so they still test assertion clearing. The repaired suite
passed all 107 tests in 20.59 s. Distinct passed three tests, records
passed four and strings passed 29. Added all four suites to the hook.

The attribution suite ran 221 corpus inputs and retained its three
independent checks for unchanged verdicts, useful trace coverage and
consistent decision credit. Those checks now share one trace-off and
one trace-on solve per input. Corpus solve calls fell from 1,326 to
442. The new run found zero verdict mismatches, 149 paths with a
deciding route and 48 distinct route labels. Full suite wall times
were 102.55 s and 100.10 s under different scheduling. The reduction
in duplicate work did not establish a wall-time gain.

The hook runs the eight focused attribution tests and names the three
corpus exclusions explicitly. The focused suite took 0.53 s.
The census now reports 54 of 358 named suite targets, including this
partial target. The native tests have no external oracle dependencies.
The two remaining newly identified suites, `differential` and `z3`,
require a separate oracle comparison profile. See the
[execution log](../../../bench-results/solver-review-c/joint/suite-gate-audit.log.gz).

The incremental and proof boundary audit ran six formerly ungated suites
on `cfc4f4f99`. Each of the `full` and all-features runs passed all 33
tests. Incremental, incremental BV, incremental stats and incremental
trait accounted for 22 tests. Proof export and proof step grading
accounted for 11, including rejection of a missing final proof step.
The six suites are now in the full-feature hook, bringing the census
to 60 of 358 named targets, including the focused attribution subset.
There are 298 excuses and 297 unreviewed entries. See the
[full-feature execution log](../../../bench-results/solver-review-c/joint/cross-lane-gate-audit.log.gz).

The next full-feature pass reached 32 tests across automatic dispatch,
finite quantified UF, regex emptiness, string front-door evidence and
string length evidence. The original front-door run reproduced a reset
fixture that referenced a retired local declaration. Its corrected
fixture redeclares the name and verifies both the produced evidence and
fresh source replay. All 32 tests passed after that repair. The hook now
runs four complete suites and the focused string length control for future
constraints leaking into the active query. The gate census counts 65 of
358 named suites, including the focused subsets, with 292 unreviewed
entries. Six progress-frontier controls also passed. The six measurement
tests were filtered while other jobs shared the host. See the
[dispatch and evidence log](../../../bench-results/solver-review-c/joint/dispatch-evidence-gate-audit.log.gz).

### Progress frontier deadline and worker integrity

The `progress_frontier` sweep is an oracle-free correctness and performance
control across ground BV and arithmetic, text strings, NIA and NRA. It
runs independently generated instances with known verdicts. Review on
`d1e23ba9d` found two problems in the measurement harness itself.

- Typed, string and arithmetic worker receivers previously mapped both
  disconnection and elapsed receive deadlines to a timeout. The shared
  receiver now propagates a worker panic to the test. An injected panic
  confirms the behavior without depending on a solver crash.
- The worker previously received the calibrated budget plus one second of
  grace, and any correct verdict in that interval earned frontier credit.
  In the baseline BV sweep the configured budget was 3,959 ms. N=35
  through N=39 finished in 4,226–4,837 ms and were counted. The largest
  on-budget solution in that trace was N=34, against a floor of 30.
  The corrected harness preserves `late_sat` and `late_unsat` in curve
  telemetry without frontier or pinned timing credit. Wrong observed
  answers still fail, including during the grace interval. The boundary
  control covers elapsed time equal to and greater than the budget.

The unpinned corrected sweep reached the existing five frontier floors.
NRA timing exceeded the 23.0 ms calibrated ceiling at 27.3 ms, producing
13 passes and one failure. Five subsequent unpinned NRA-only runs were
retained to show the spread. A controlled comparison rebuilt both
binaries, checked their executable hashes and alternated baseline and
corrected variants in two ABBA blocks pinned to CPU 10 (a performance
core). All eight isolated runs passed. The baseline was 6.4–6.8 ms and
the corrected harness 6.2–7.5 ms. These results do not isolate the
cause of the unpinned failures or establish a solver speed change.

The complete corrected sweep pinned to CPU 10 passed all 14 tests in
222.94 s, with all five timing gates enforced. Frontiers were BV 34,
LIA 35, NIA 40, NRA 40 and string 40. No baseline was updated. The worker
receive timeout still bounds observation rather than terminating a
noncooperative solver thread. A hard overrun can therefore affect subsequent
measurements. The retries remain per-instance measurements rather than
single-attempt latency or throughput evidence. Preserve both limitations
when using the curves as diagnostic feedback. The sweep contains no human
preference signals. See the
[raw runs, curves and controls](../../../bench-results/solver-review-c/joint/progress-frontier-deadlines.json.gz).

### Quantified certificate controls in the solver gate

The native full-feature audit executed 74 tests across 13 formerly
ungated evidence suites. All passed, with three release-only Lean
reconstruction stress tests ignored. The push hook now executes 65
tests in twelve native suites covering arithmetic witnesses, affine
growth, BV instance certificates, vacuous and negated existentials,
nested XOR, equality partitions, residues and UFLIA. The suite census
reports 77 of 358 named targets with 280 unreviewed entries. The nine
paired-existential tests ran separately in 28.95 s. Their corpus-scale
reconstruction stays outside the push hook. These are certificate and
tamper controls for known inputs, with no independent held-out policy
evaluation or human preferences. See the
[native test log](../../../bench-results/solver-review-c/joint/quantified-evidence-gate-audit.log.gz).

The same three ignored tests passed when invoked explicitly in release
with `full` on `55eb24a3d` plus the frontier lint correction. The
negated-existential control reconstructed modules for NUM878, ari-syqi
and ari118 in 2.74 s. The public conjunctive BV instance and positive
BV instance set reconstruction tests took 109.59 s and 15.94 s.
These timings include the tests' source and reconstruction checks.
The tests exercise typed reconstruction and inspect generated module
text. They did not run an external Lean executable on the emitted
modules. The results support keeping the stress tests outside the
general push hook and recording them separately. See the
[release stress log](../../../bench-results/solver-review-c/joint/quantified-lean-release-stress.log.gz).

### Frontier hard deadline isolation

The review of `33a93dea3` moved all five oracle-free frontier families
and the BV reduction lever control to worker processes. The parent still
self-checks the deterministic fixtures independently. The child builds the
same typed query or SMT-LIB text from the family and point, sends a ready
message, and waits for the parent to release it. The parent arms the hard
wall-clock guard before release. The child records only the solver call,
while the parent owns startup, the calibrated budget plus one-second
reporting grace, termination and reaping. The solver's cooperative budget
and the existing maximum of three attempts at timing edges are preserved.

A result counts only after the worker exits successfully. A crash or
broken worker protocol fails the test, while an elapsed hard watchdog
produces a timeout and reaps the process before a retry or different point
starts. An injected nonterminating worker followed by a real BV solve
tests the recovery. The Linux system-call trace shows `SIGKILL` followed
by a successful `wait4` for that child, then a clean exit for the next
worker. The worker-panic control independently exercises the failure path.

The final full-feature sweep pinned to CPU 10 passed all 15 runnable tests
in 223.47 s. The single ignored entry is the subprocess entry point reached
through the parent. All five timing ceilings were enforced and passed.
Frontiers were BV 34, LIA 35, NIA 40, NRA 40 and string 40, matching the
previous pinned run with the in-process harness. That earlier run took
222.94 s, a single observation per configuration without a measured
throughput change. The calibration profiles and timing windows are
retained alongside the process trace. The push gate runs the two focused
worker controls, bringing named suite coverage to 78 of 358 with 279
unreviewed. The full measurements still run in the dedicated frontier gate.
See the
[frontier curves and process trace](../../../bench-results/solver-review-c/joint/progress-frontier-worker-isolation.json.gz).

The generic and text sweeps still differ in frontier accounting after a
miss. The generic sweep can credit a later decision while the text sweeps
stop crediting at the first miss. Their stop counters also accumulate
misses even after a subsequent decision. The recorded runs do not exercise
that discrepancy in the three text families, which reached N=40.

### Frontier accounting across typed and text inputs

The typed and SMT-LIB families now share the curve accounting loop. For
both front doors, the frontier is the largest on-budget correct decision
observed. Each decision resets the consecutive miss count. The sweep
observes the first miss plus three more consecutive misses, subject to
the existing maximum point. Only the typed families retain their existing
clock-edge retry policy.

The regression feeds a synthetic curve starting at N=2. It has separate
runs of misses, correct late verdicts, a hard timeout and later in-budget
decisions. The expected frontier is N=8 and the last measured point is
N=12. A curve with no decisions keeps the frontier at zero and ends after
four points. These controls also run in pre-push with the worker and
deadline controls.

At `77a3c27e3` plus the harness change, the full-feature run pinned to
CPU 10 passed 16 tests with the internal child entry ignored. All five
timing ceilings were enforced and passed. BV reached 34, and LIA, NIA,
NRA and string reached 40. On the same LIA observations, replaying the
former counter stops at N=37, reporting a frontier of 35. The fixed rule
continues to N=40 and retains SAT decisions at N=38 and N=40. The increase
reflects the sampling rule. This series does not estimate a solver speed
change or supply preference labels. No baselines were changed. See the
[accounting controls and raw curves](../../../bench-results/solver-review-c/joint/progress-frontier-accounting.json.gz).

### External Lean validation of quantified corpus modules

The external audit used the repository's `lean-toolchain` pin. The
[official Lean 4.34.0-rc1 release](https://github.com/leanprover/lean4/releases/tag/v4.34.0-rc1)
archive was checked against its published SHA-256, and the executable
reported commit `3447a668783dbce1a8fdb97101dd067687b2b418`. The required
`lean_module_fixtures` gate passed three tests, including acceptance of
all 16 committed modules and rejection of one mutated fixture.

The release-optimized Axeyum exporter regenerated all five corpus modules
from unchanged SMT-LIB inputs. The three negated-existential rows used
their direct evidence-specific reconstruction entry point, and the
conjunctive and positive-instance rows used the public routing entry
point. The initial external launches failed while creating threads under
the 6 GiB address-space cap. The final validation used one pinned CPU per
case, trust level zero, one Lean worker, a 64 MiB Lean thread stack,
an 8 GiB Lean memory setting, a 12 GiB address-space cap and a 120-second
process deadline.

| Corpus module | Export bytes | Export seconds | External validation | Checker peak RSS |
|---|---:|---:|---|---:|
| ari-syqi | 187,204 | 0.06 | Accepted in 0.95 s | 181 MiB |
| NUM878 | 3,533,888 | 1.36 | 120 s deadline | 594 MiB |
| ari118-bv-2occ-x | 7,018,351 | 1.33 | 120 s deadline | 755 MiB |
| cond-var-elim-binary | 61,313,381 | 109.88 | 120 s deadline | 4.96 GiB |
| psyco-107-bv | 10,820,899 | 15.80 | 120 s deadline | 4.77 GiB |

For ari-syqi, Lean reported exactly one axiom, the declared input
hypothesis `axeyum.reconstruct.hyp._64`. A separate deliberate type
mismatch after the theorem made Lean fail. The four timed-out corpus rows
remain unverified by external Lean. Keep render success, native evidence
checking, external acceptance and axiom footprint distinct when consuming
these records. The runs supply no human preferences. The
[evidence archive](../../../bench-results/solver-review-c/joint/quantified-external-lean-audit.json.gz)
contains the accepted module, source and module hashes, replay commands,
exporter source, and raw diagnostics.

### Lean elaboration and declaration costs

The next audit reproduced the five modules from `69ea317fb`'s evidence
record on pinned Lean under the same resource settings. It tested
separate complete prefixes ending before the first source hypothesis,
before the final theorem, and before the axiom report. All five
preludes passed. ari-syqi passed both longer prefixes. The other four
declaration-only prefixes and theorem-without-report variants hit
45-second deadlines. Adding the first source hypothesis was enough to
hit a 20-second deadline in each unresolved case. For NUM878 and
ari118 the declaration contains one long source assumption. The
conjunctive and positive-instance modules also have substantial
generated declarations before the final theorem.

Two renderer experiments measured the trade-off. A temporary
computational-witness compact renderer shrank NUM878 from 3,533,888
to 2,577,014 bytes and ari118 from 7,018,351 to 3,942,381. NUM878
then reached a Lean `isDefEq` heartbeat failure at the source axiom
under the default 200,000-heartbeat limit. Ari118 still hit the
120-second deadline. Wrapping arbitrary whitespace broke Lean layout
in the ari-syqi control. Breaking the compact NUM878 output at
existing semicolons cut profiled parsing from 59.9 s to 0.66 s in
one run per variant, but that transformed compact module failed layout.
These experiments did not change the shipped renderer.

Breaking the original noncompact exports at existing semicolons preserved
the whitespace-delimited token sequence of each file. The ari-syqi
control retained its original axiom footprint. For both larger files,
the default heartbeat budget still failed in `isDefEq`. With the
one-million-heartbeat limit, Lean accepted the reformatted NUM878 and
ari118 modules in 65.25 s and 124.81 s, respectively. Lean reported the
single expected source axiom in each module. The unchanged original
bytes of those two modules still lack external acceptance. The
conjunctive and positive-instance modules remain open. One failed
experimental run printed an axiom-free line after an earlier error.
Axiom output earns credit only after successful tool exit and verification
of the expected theorem and its dependencies.

The required pinned-Lean run checked one module each for affine growth,
counterexample covers and Euclidean residue. The native rerun on the
restored renderer passed 14 tests across those three suites, including
source, mutation and near-miss controls. The fast push gate runs those
14 native tests and filters the three dedicated external tests. One
release-only public kernel reconstruction test retains its existing ignore.
The gate census reports 81 of 358 named suites and 276 unreviewed entries.
Use the measured acceptance conditions when consuming these outcomes as
diagnostic telemetry. No human preference labels were collected. See the
[Lean phase profiles, commands and gate logs](../../../bench-results/solver-review-c/joint/quantified-lean-phase-audit.json.gz).

### Self-contained export for computational BV witnesses

The negated-existential reconstruction route now emits the measured layout
and a finite one-million-heartbeat budget for computational witnesses.
The Lean writer records the byte offsets of actual let separators as it
prints them. On lines longer than 512 bytes it inserts breaks at those
offsets. The writer leaves short lines and delimiter-like text inside
literals alone. The change leaves formula admission, native replay,
witness construction and kernel proof inference on their existing paths.

For NUM878 and ari118-bv-2occ-x, removing only the heartbeat setting from
the new export yields the bytes of the previously accepted layout
experiment. The old and new exports have the same whitespace-delimited
proof tokens after removing that setting. The public router emits exactly
the same bytes as the evidence-specific entry point for both sources.
The logical ari-syqi export is byte-identical to its prior output.
The longest line fell from 1,772,560 to 1,908 bytes for NUM878 and from
4,771,436 to 2,820 bytes for ari118.

Pinned Lean checked the exact emitted modules with trust level zero and
the module's own heartbeat configuration. NUM878 passed in 61.28 s
with 1,062,856 KiB peak RSS. Ari118 passed in 140.52 s with 2,156,788 KiB
peak RSS. Profiled parsing took 1.70 s and 4.42 s, respectively.
Each theorem depended on exactly the expected input hypothesis. The
mutated NUM878 proof failed when its theorem referenced a missing
hypothesis. These are individual elapsed measurements under a 190-second
process limit and a 12 GiB address-space cap. They establish acceptance
within those limits and do not estimate a solver speedup.

The kernel printer suite passed 28 tests. The native negated-existential
suite passed seven regular tests and its explicit public corpus
reconstruction stress test. The positive-universal instance set and
conjunctive source-instance Lean checks remain open. There are no human
preference judgments in these records. See the
[exact export hashes, checks and controls](../../../bench-results/solver-review-c/joint/quantified-lean-export-layout.json.gz).

### External Lean memory comparison and representative assurance

At `01943d3f4`, pinned Lean accepted all 78 representative modules with
zero budget skips. A separate content inventory over those families
classified 38 representatives as theory reconstructions and 40 as
structural attestations. Across all 173 inventoried modules the split
was 102 theory and 71 structural. The external acceptance result covers
the representative slice of 78. Keep the content class when evaluating
these results as proof coverage or feedback.

The two remaining large corpus exports were checked as diagnostic
whitespace variants with a one-million-heartbeat budget and one
pinned worker each. Both ran out of memory with 12 GiB of address
space and an 8 GiB Lean memory setting. With 20 GiB of address space
and a 12 GiB Lean setting, psyco-107-bv passed in 109.95 s at
6,849,252 KiB peak RSS. Lean reported 30 dependencies, comprising
27 abstract proposition symbols, two source hypotheses and one
excluded-middle axiom for a proposition. Its original export
remains externally unverified. The larger conjunctive module
cond-var-elim-binary hit the 190-second process deadline at
11,884,772 KiB peak RSS and remains externally unverified.
The memory and wall profiles were changed together in this follow-up,
so they do not isolate a single cause for psyco's earlier failure.
See the
[representative coverage, dependency report and resource logs](../../../bench-results/solver-review-c/joint/quantified-lean-memory-audit.json.gz).

### Source admission and regression telemetry for bvite

The release ABBA diagnostic at `1030fdc4e` retained all 221 source
hashes and all four observations per file. Only the ten `bvite`
rows changed, from parser errors to UNSAT. The other 211 retained
their categories. The diagnostic exited 1 with 45 errors, 14 unknown,
57 flat SAT replays, seven source-word SAT replays and 98 UNSAT
verdicts. The ABBA runner labels its UNSAT results unchecked. The
separate finite runner rechecked the ten source-bound DRAT proofs;
join only by the matching source hash. Neither run supplied human
preferences. No latency or memory improvement is attributed to the
source spelling. See the
[paired telemetry](../../../bench-results/solver-review-c/joint/bvite-native/regression-pairs.jsonl.gz)
and the [finite proof comparison](solver-review-a.md#native-bit-vector-conditional-follow-up).

### Sequence constructor admission and checked evidence

The release ABBA diagnostic at `94ab608e3` changed exactly two categories
across 221 matching source hashes. `seq-eval-bug` and
`seq-eval-contains` moved from operator rejection to UNSAT. The
other 219 categories held: the diagnostic now records 43 errors,
14 unknown, 57 flat SAT replays, seven source-word SAT replays and
100 UNSAT results. The runner exited 1 for the 43 remaining errors.
These are result categories and convey no latency or human preference gain.

Both new refutations evaluated to false in the typed source assertion
tests. The evidence report independently verified each original query
against retained and freshly parsed subjects. Replacing either query
with a satisfiable assertion made verification fail. The direct
clausal path for `seq-eval-bug` passed DRAT and LRAT replay, rejected the
empty query and rejected damaged traces. The direct clausal path for
`seq-eval-contains` declined an Int term. Its separate Boolean
simplification certificate verified. Join the evidence reports to the
diagnostics by hash. See the
[raw paired diagnostics](../../../bench-results/solver-review-c/joint/explicit-seq-native/regression-pairs.jsonl.gz)
and [independent replay results](../../../bench-results/solver-review-c/joint/explicit-seq-native/source-replay.json.gz).

### Literal sequence containment and clausal replay

At `4bd4859cd` the explicit containment path emits a Boolean constant
when both operands consist entirely of scalar literals. It compares
canonical interned values over the same bounded contiguous windows.
Symbolic scalar elements still produce typed comparisons. The constant
path avoids allocating a term for each equality and leaves no integer
operand for bit blasting. Controls include unequal wide integers,
equivalent decimal fractions, a Boolean match and an absent integer.

Both original sequence sources now produce direct two-byte DRAT and
eight-byte LRAT traces. The independent checker accepted each on the
parsed query, rejected each against an empty assertion set, and rejected
the damaged DRAT and LRAT controls. Before the change the direct exporter
declined the literal `seq-eval-contains` input because a lowered equality
still contained an Int. Scoped sessions and the typed symbolic replay
tests still pass. The parser suite passed 280 tests, the solver text
suite 109 and the session suite 54.
[Clausal proof checks](../../../bench-results/solver-review-c/joint/explicit-seq-literal/clausal-replay.json.gz)
and [test logs](../../../bench-results/solver-review-c/joint/explicit-seq-literal/controls.log.gz).

The 221-file ABBA run preserved every source hash and result category
from the previous explicit sequence audit. It still reports 43 errors,
14 unknown, 57 flat SAT replays, seven source-word SAT replays and
100 UNSAT verdicts. Proof replay remains separate from the ABBA
verdicts. The feedback audit found three changed attempt sequences,
including one unchanged verdict whose final route moved between
`abv-online-cdclt` and `array-fast-path`. It found no contradictory
verdict or replay failure. These runs do not establish a wall-time
speedup or supply human preferences.
[Paired observations](../../../bench-results/solver-review-c/joint/explicit-seq-literal/regression-pairs.jsonl.gz)
and [feedback audit](../../../bench-results/solver-review-c/joint/explicit-seq-literal/feedback.json).

### First blocking diagnostics across the 43 remaining errors

All four observations agree on the first diagnostic for each error input in
the 221-file run at `4bd4859cd`. The table groups each affected file once by
that diagnostic. A file can encounter additional blockers once the first one
is removed. The trailing fixture names below identify entries in the
[raw run](../../../bench-results/solver-review-c/joint/explicit-seq-literal/regression-pairs.jsonl.gz),
which has full paths and source hashes.

| First diagnostic | Files | Original fixture names (without `.smt2`) |
| --- | ---: | --- |
| Single-result API received multiple checks | 3 | issue9043_3, issue9043_4, issue10057 |
| Sequence element sort has no packing | 10 | issue5543-unit-cmv, nested-const-unsat, proj-issue559-unit-inj, proj-issue665-nested-const, query0-subtype-skel, query1-subtype, query2-subtype, seqa-model-unsound-dd, update-eq, wrong-model-020322 |
| Sequence intermediate exceeds packed length | 5 | issue5547-seq-len-unit, seq-ex5, issue5547-small-seq-len-unit, proj-issue747-cmi-len-split, proj-issue733-mbqi-w |
| Nonliteral operand of `str.to_re` | 5 | issue4674-recomp-nf, issue6057-replace-re-all-jiwonparc, issue6057-replace-re, issue9269-rei-nconst, issue6639-replace-re-all |
| Nonconstant replacement operand | 4 | repl-all-non-const-range, issue6203-6-replace-re, issue6636-replace-re-all, issue6637-replace-re-all |
| Byte alphabet excludes literal or symbolic code point | 3 | issue5384-double-conflict, simple-nth-fail, issue8944-sygus-inst |
| `str.indexof_re` unsupported | 2 | indexof_re-start-index, issue10195 |
| `str.to_upper` or `str.rev` unsupported | 2 | to_upper_12, issue8926-sygus-inst |
| `re.diff` arity | 1 | issue5428-re-diff-assoc |
| `:global-declarations` outside start mode | 1 | proj-issue384-subtypes |
| Unsupported `seq.unit` | 1 | proj-issue586-nth-update-no-fact-2 |
| Unsupported `(Bag String)` sort | 1 | proj-issue586-nth-update-no-fact |
| Unsupported `set.choose` | 1 | proj-issue653 |
| Bool versus packed BV operand mismatch | 1 | proj-issue708-explain |
| Unresolved `-1` atom | 1 | seq-eval-extract |
| String operator rejected packed sequence operand | 1 | update-eq-unsat |
| Unresolved unqualified `seq.empty` | 1 | issue8148-const-mv |
| **Total** | **43** | |

The 40 parser and lowering diagnostics include five packed-length refusals,
one protocol-mode error and two operand-type failures. The remaining 35 rows'
files reached an unsupported syntax or representation diagnostic. All 43
remain in the single-result diagnostic's error denominator. A fresh Axeyum
session CLI run returned `sat, sat` for each array script and `unsat, unsat`
for the BV script. Those command-level verdicts are separate observations.
The CLI also emitted `unsupported` for one option in each array script and
two options in the BV script. Those replies remain part of the protocol record.

The ten sequence-sort cases cover nested sequences, strings, reals and
declared elements. The five sequence-length cases exercise concat and replace
with an intermediate wider than the packed bound. These are distinct design
problems. Raising a length cap cannot establish semantics for another element
sort. For the five regex cases, the failing converter checks for a literal
pattern string. A membership identity alone would leave replacement cases
open, so test the membership and replacement consumers independently when
reviewing symbolic patterns. For syntax extensions such as the unresolved
`-1` atom, first check dialect and symbol binding rules. Keep this census as
diagnostic telemetry and require source replay or checked proof before
crediting a newly admitted answer.

### Sequence access capacity under concatenation

The original `proj-issue733-mbqi-w` applies `seq.at` twice and reverses one
result. The two values formerly reserved eight Boolean slots each, so their
concatenation exceeded the eight-slot packed ceiling. At `dabe5580b`, the
parser uses those operands' proven capacity of one when the ordinary packed
layouts would exceed the ceiling. Reversal of a value known to contain at
most one element is an identity. The existing layout survives for other
consumers such as declared aliases. The two-slot result needs four packed
bits, including its length. The allocation cap stays in force.

The original moved from a parse refusal to `unknown` with kind
`Incomplete`. In the source theory, a sequence containing at least
9,510,905 elements makes the indexed subsequence a singleton and its doubled
concatenation a different sequence. The packing cannot contain such a
witness. The solver correctly withheld UNSAT when the separate unbounded
length abstraction did not confirm bounded exhaustion. A control replacing
both indices with zero returned SAT. Concrete parser replay checks element
order and the case where the second position is outside the sequence.
The source operator returns a singleton or empty sequence.
[cvc5 sequence access reference](https://cvc5.github.io/docs/cvc5-1.2.1/api/java/io/github/cvc5/Kind.html#SEQ_AT)

The release ABBA diagnostic preserved all 221 paths and source hashes.
The only category change was the original source above, in all four
observations. The resulting counts are 42 errors, 15 unknowns, 57 flat SAT
replays, seven source-word SAT replays and 100 unchecked UNSAT verdicts.
The feedback audit detected no contradiction or replay failure and recorded
no human preference. This increment makes one capacity refusal a structured
unknown. It supplies no measured wall-time speedup or additional source
verdict. The four other packed-length refusals remain open.
[Paired observations](../../../bench-results/solver-review-c/joint/seq-at-concat/regression-pairs.jsonl.gz)
[Feedback audit](../../../bench-results/solver-review-c/joint/seq-at-concat/feedback.json)
[CLI and test controls](../../../bench-results/solver-review-c/joint/seq-at-concat/controls.log)

### Length-only sequence concatenation

At `bdaa01125`, a direct `seq.len` of a builtin concatenation adds the
operands' decoded integer lengths. The parser validates their packed
element widths and supplies the matching integer sum to the unbounded
length abstraction. The change avoids building concatenated contents
for that consumer. A same-revision control on two Boolean units parsed
to 72 arena nodes through the direct projection and 83 through a let
binding that forced the existing packed concat route. These totals
include the arena's declarations and abstraction nodes. They measure
parser allocation in that control, with no wall-time or solver speedup
inferred. [cvc5 sequence reference](https://cvc5.github.io/docs/cvc5-1.4.2/theories/sequences.html#semantics)

The concrete parser check accepts two copies of a seven-element operand
at length 14 and rejects the length-14 constraint on a six-element
operand. The native solver returns SAT for length 14 and unknown for
length 16, whose eight-element witness exceeds the operand cap. The
original `issue5547-seq-len-unit` now passes the inner length-only
concatenation and declines at the outer content concatenation. Its
first reported capacity fell from 14 to eight 16-bit slots. The latter
requires 132 bits including the length field and still exceeds the
existing packed ceiling.

All 221 paths, source hashes and result categories match the prior
diagnostic. The original regression's first error detail was the sole
reason change across the four observations per path. Counts remain 42
errors, 15 unknowns, 64 SAT replays and 100 unchecked UNSAT verdicts.
The telemetry audit found zero contradictory verdicts and zero replay
failures. It collected no human preferences.
[Paired observations](../../../bench-results/solver-review-c/joint/seq-concat-length/regression-pairs.jsonl.gz)
[Feedback audit](../../../bench-results/solver-review-c/joint/seq-concat-length/feedback.json)
[Controls and arena counts](../../../bench-results/solver-review-c/joint/seq-concat-length/controls.log)

### Suffix of a two-part sequence without concatenation materialization

At `3f0357db5`, the direct builtin form
`(seq.suffixof (seq.++ a b) s)` compares two adjacent intervals of the
existing packed haystack. The left interval ends where the right starts.
The right interval ends at the decoded haystack length. Segment-length
tests ensure that empty operands and the ends of the haystack are handled
without looking at unused padding. The parser shares comparison prefixes
across interval lengths and retains the source length implication in the
unbounded abstraction. The packed declaration limits still apply.
[cvc5 sequence semantics](https://cvc5.github.io/docs/cvc5-1.4.2/theories/sequences.html#semantics)

The original `issue5547-seq-len-unit` moves from a parser refusal to SAT via
`int-blast-ladder`. Flat replay checks the active assertions on the returned
assignment. An independent test decodes all three original sequence
bindings and reconstructs the source suffix from their elements and the
length of the original inner concatenation. It accepts the witness and
rejects a changed first suffix element. A parser control compares 343
concrete triples against a literal suffix test. In a same-revision size
control using two Boolean units, direct matching used 196 arena nodes.
A let-bound control that materialized the concatenation used 269. These
are parser node counts for one control.

All 221 source hashes match the preceding diagnostic. Only the original
fixture changed category, with flat SAT replay in all four observations.
The total is 41 errors, 15 unknowns, 58 flat SAT replays, seven source-word
SAT replays, and 100 unchecked UNSAT verdicts. The feedback audit found
no contradictory verdicts or replay failures and collected no human
preferences. Three packed-length refusals remain in the original
population.
[Paired observations](../../../bench-results/solver-review-c/joint/seq-concat-suffix/regression-pairs.jsonl.gz)
[Feedback audit](../../../bench-results/solver-review-c/joint/seq-concat-suffix/feedback.json)
[CLI, tests, and arena counts](../../../bench-results/solver-review-c/joint/seq-concat-suffix/controls.log)

### Equality with a two-part sequence concatenation

At `fe137cb0c`, a binary equality or distinctness comparison can use a
prefix check, suffix check and exact length sum for a two-part
concatenation that exceeds the packed result limit. The length sum uses
an extra bit, and all three operands retain their existing packing
limits. The parser preserves operand evaluation order and validates
element widths. Fitting concatenations still take the packed route. A
Boolean-unit control used 147 arena nodes both through direct comparison
and through a let-bound packed comparison, after retaining that route.

The original `issue5547-small-seq-len-unit` now returns SAT. The test
checks the flat model and separately decodes the model's `a` and `b` to
test the source identity `a = b ++ [len(b) + 1]`. It rejects a changed
appended element. Adding `len(b) = 7` to the original yields unknown.
A source witness would need an eight-element `a`, outside its declared
packing capacity. The parser tests compare both equality orientations,
distinctness and the prior suffix matcher on 343 concrete triples each.

All 221 source hashes matched the preceding diagnostic. This was the
only category change and all four observations passed flat replay. The
comparison recorded 40 errors, 15 unknowns, 59 flat SAT replays, seven
source-word SAT replays and 100 unchecked UNSAT verdicts. The feedback
audit found no contradiction or replay failure and collected no human
preferences. Two packed-length refusals remain. The node counts apply
to the single control and supply no wall-time claim.
[Paired observations](../../../bench-results/solver-review-c/joint/seq-concat-equality/regression-pairs.jsonl.gz)
[Feedback audit](../../../bench-results/solver-review-c/joint/seq-concat-equality/feedback.json)
[Controls](../../../bench-results/solver-review-c/joint/seq-concat-equality/controls.log)

### First-replacement comparison without materializing the result

At `b2f2856fe`, comparing a builtin `seq.replace` with its own source
identifier uses containment and pattern equality. If the pattern
occurs, the first replacement retains the same context around the
match. Cancelling that context gives equality exactly when the pattern
equals the replacement. A missing pattern leaves the text unchanged.
The parser checks that both source references resolve to the same term
and preserves the operand evaluation order. A let-bound test that needs
the entire replacement value still declines if its packed result would
exceed the cap.
[cvc5 sequence semantics](https://cvc5.github.io/docs/cvc5-1.4.2/theories/sequences.html#semantics)

The original `seq-ex5` changed from a parser refusal to SAT. Its test
checks flat model replay and independently finds the first matching
integer and splices the decoded replacement into the decoded input.
It verifies the source inequality and rejects a control that replaces
the matched integer with itself. Both equality and distinctness passed
343 concrete triples each, including empty and absent patterns. For
one control using three symbolic Boolean units, the direct comparison
used 95 arena nodes versus 188 when the result was materialized via a
let binding. This measures parser arena size for that control.

Across 221 matched paths and source hashes, this was the only
result-category change and flat replay passed in all four observations.
The comparison recorded 39 errors, 15 unknowns, 60 flat SAT replays,
seven source-word SAT replays and 100 unchecked UNSAT verdicts.
`unguarded_recurrence_nonneg` remained unknown, with one of four
observations reporting timeout instead of incomplete at the three-second
budget. No contradictory verdicts or replay failures were observed.
The audit collected no human preferences. One packed-length refusal
remains in the original diagnostic.
[Paired observations](../../../bench-results/solver-review-c/joint/seq-first-replacement/regression-pairs.jsonl.gz)
[Feedback audit](../../../bench-results/solver-review-c/joint/seq-first-replacement/feedback.json)
[Controls](../../../bench-results/solver-review-c/joint/seq-first-replacement/controls.log)

### Nonexpanding symbolic sequence replacement

At `3f3a5b683`, the symbolic `seq.replace_all` route admits replacements
with capacity one. It computes a result for each suffix, working back from
the empty suffix. Every nonempty match consumes at least one input element
and emits zero or one. The next state starts after the match, so matches
cannot overlap and inserted elements cannot be matched again. The empty
pattern selects the copy path. The output fits the input layout by
construction. Ground replacement retains its existing behavior, and wider
symbolic replacements still decline. The builtin boundary rule also avoids
materializing a concatenation when its terminal operand is the suffix being
tested or its initial operand is the prefix being tested.

The original `proj-issue747-cmi-len-split` now returns SAT. The test checks
the active flat assertions, then decodes both Boolean sequences and
independently checks the source suffix, nonoverlapping replacements and
distinctness. Concrete parser controls cover overlapping candidates, empty
and absent patterns, empty input, and corrupted expected outputs. A CLI
empty-pattern control returns SAT with a seven-element input and unknown
when an eight-element input is required, preserving the distinction between
bounded exhaustion and source UNSAT.

Across 221 matching paths and input hashes, this is the sole category
change. All four observations pass flat replay and take about 6.1 to
17.5 ms to solve on this host. Those samples describe the new route and
do not measure a speedup. The run recorded 38 errors, 15 unknowns,
61 flat SAT replays, seven source-word SAT replays and 100 unchecked UNSAT
verdicts. The five original packed-length refusals now yield four replayed
SAT results and one structured unknown. The audit found no contradiction
or replay failure and collected no human preferences. Remaining first
diagnostics include ten sequence element-sort refusals, five symbolic
regex conversions and three single-result API refusals.
[Paired observations](../../../bench-results/solver-review-c/joint/seq-symbolic-replace-all/regression-pairs.jsonl.gz)
[Feedback audit](../../../bench-results/solver-review-c/joint/seq-symbolic-replace-all/feedback.json)
[Controls](../../../bench-results/solver-review-c/joint/seq-symbolic-replace-all/controls.log)

### Symbolic regex singletons and empty-word membership

At `250c61e07`, direct membership in `str.to_re` compares the subject
with the singleton word. A literal empty subject under a composite
regex uses the empty-word predicate of each component. For a symbolic
singleton the only relevant property is its decoded length. The
supported Boolean operators combine those predicates without building a
state machine for the symbolic language. The term parser still checks
all operands, including under star and option. The regex depth guard
and the bounded verdict gate still apply. Unbounded relaxation leaves
the packed singleton predicates opaque.
[SMT-LIB UnicodeStrings](https://smt-lib.org/theories-UnicodeStrings.shtml)

The original `issue4674-recomp-nf` now returns SAT. The test checks flat
replay and decodes the original string binding independently. The
complement of the one-character language contains the empty word, so
the original concatenation accepts it exactly when that binding is
empty. Concrete tests reject a nonempty binding for this case and
cover the opposite polarity under difference, plus, intersection and
union. They also reject a non-string singleton under star. A CLI
control requiring a singleton word longer than 96 characters still
returns unknown. The existing unsupported-language fallback test now
uses a composite symbolic regex on a general subject.

The 221 matched paths and input hashes show one category change. The
original fixture passes flat replay in all four observations. Totals
are 37 errors, 15 unknowns, 62 flat SAT replays, seven source-word SAT
replays and 100 unchecked UNSAT verdicts. The audit found no conflicting
verdicts or replay failures and collected no human preferences. Four
original symbolic-regex conversion failures remain across general
membership and replacement. The run establishes source admission and
replay for the empty-word case.
[Paired observations](../../../bench-results/solver-review-c/joint/symbolic-regex-nullability/regression-pairs.jsonl.gz)
[Feedback audit](../../../bench-results/solver-review-c/joint/symbolic-regex-nullability/feedback.json)
[Controls](../../../bench-results/solver-review-c/joint/symbolic-regex-nullability/controls.log)

### Symbolic regex substring intervals

At `00f277583`, a shared table evaluates a composite symbolic regex on
each substring of a packed subject. Concatenation considers splits,
Boolean operators combine the corresponding entries, and repetition
uses positive-length steps to avoid epsilon cycles. Membership selects
the entry ending at the actual packed length. The same table lets
`str.replace_re_all` choose leftmost-shortest nonempty matches on a
ground subject with a ground zero- or one-byte replacement. The table
is capped at 24 subject slots and 64 regex nodes. A CLI control over
the subject cap reports a resource-limit diagnostic. Tests exercise
nullable repetition, a nonempty subject, shortest-match selection, and
complement when the symbolic singleton is empty or equals the subject.
[SMT-LIB UnicodeStrings](https://smt-lib.org/theories-UnicodeStrings.shtml)

All 221 paths and source hashes match the preceding diagnostic.
`issue6639-replace-re-all` was the sole category change. It reaches the
solver and returns incomplete in all four observations because bounded
UNSAT was not confirmed by the unbounded abstraction. In the source,
the equality fixes the regex singleton to the empty word, so its
complement accepts the one-byte subject and replacement produces the
literal whose membership is negated. This direct argument explains
the expected UNSAT, while the original Axeyum run remains unknown.

Three former symbolic-conversion errors now expose the next consumer
failures. `issue6057-replace-re-all-jiwonparc` and
`issue6057-replace-re` require regex replacement on a symbolic subject.
`issue9269-rei-nconst` requires symbolic plain `str.replace_all`.
The previously unsupported `issue6636-replace-re-all` still needs a
symbolic subject for the new interval consumer. The run totals are
36 errors, 16 unknowns, 62 flat SAT replays, seven source-word SAT
replays and 100 unchecked UNSAT verdicts. The feedback audit found
no contradictory verdicts or replay failures and collected no human
preferences. A prior timeout in `unguarded_recurrence_nonneg` returned
to incomplete without changing its unknown verdict.
[Paired observations](../../../bench-results/solver-review-c/joint/symbolic-regex-intervals/regression-pairs.jsonl.gz)
[Feedback audit](../../../bench-results/solver-review-c/joint/symbolic-regex-intervals/feedback.json)
[Controls](../../../bench-results/solver-review-c/joint/symbolic-regex-intervals/controls.log)

### Nonexpanding replacements on symbolic subjects

At `c523d12d2`, the shared interval matcher also supports first regex
replacement with an empty replacement and replace-all with a ground
zero- or one-byte replacement on a symbolic subject. Plain symbolic
replace-all uses a singleton interval table. Every candidate interval
ends within the actual subject length. The scan preserves shortest
match priority, copies untouched input after the first match, and
skips empty matches for replace-all. These cases cannot outgrow the
input layout. Existing ground folds remain in use.
[SMT-LIB UnicodeStrings](https://smt-lib.org/theories-UnicodeStrings.shtml)

Three original inputs move from errors to SAT with all four flat
replays passing. The source test decodes each returned string and
checks its original operations independently of the packed circuit.
For `issue6057-replace-re` it scans the leftmost deletion and checks
membership in the resulting repeated alternatives. For
`issue6203-6-replace-re` it checks the first deletion and the original
difference-language or lexicographic condition. For
`issue9269-rei-nconst` it checks the self-replacement identity and
both source membership conditions.

Two inputs move from errors to incomplete. The bounded refutations
of `issue6057-replace-re-all-jiwonparc` and
`issue6637-replace-re-all` did not pass the unbounded gate.
`issue6636-replace-re-all` still declines because its replacement can
grow the result. The matched 221-input run records 31 errors,
18 unknowns, 65 flat SAT replays, seven source-word SAT replays and
100 unchecked UNSAT verdicts. The telemetry audit found zero
contradictory verdicts and replay failures and collected zero human
preferences.
[Paired observations](../../../bench-results/solver-review-c/joint/symbolic-nonexpanding-splices/regression-pairs.jsonl.gz)
[Feedback audit](../../../bench-results/solver-review-c/joint/symbolic-nonexpanding-splices/feedback.json)
[Controls](../../../bench-results/solver-review-c/joint/symbolic-nonexpanding-splices/controls.log)

### Source length certificate for a nonexpanding replacement

At `3f87f3303`, the interval splice supplies the unbounded fact that
its output length is at most the input length. An independent
string-length checker recognizes equal-size literal replace-all
splices, including singleton regex patterns, and re-derives their
unchanged lengths directly from the source. It declines growing or
shadowed replacement controls. This reflects character count and
does not depend on byte packing or its maximum length.
[SMT-LIB UnicodeStrings](https://smt-lib.org/theories-UnicodeStrings.shtml)

The original `issue6637-replace-re-all` now returns UNSAT. Its source
requires an input of length two and an output of length three from
replacing one character with one character. The source certificate
verified against both the retained and freshly parsed query, and the
changed query failed replay. The pinned Lean 4.34.0-rc1 accepted the
122,529-byte arithmetic module in 0.34 s. Its printed footprint lists
the two arithmetic hypotheses and the symbolic integer length
parameter. The Lean module checks the derived arithmetic rather than
the SMT-LIB-to-length projection, which the source checker re-derives.

The four release solve observations took 4.2 to 4.9 ms. The separate
evidence report took 3.38 s with a three-second solver setting. In
isolated probes the arithmetic certificate took 0.06 to 0.09 ms and
the internal Lean module reconstruction took 3.41 to 4.44 s. This
isolates a reconstruction cost outside the fast decision path. It
also identifies an end-to-end evidence budget gap.

Across 221 matched source hashes this was the only verdict-category
change. There are 31 errors, 17 unknowns, 65 flat SAT replays, seven
source-word SAT replays and 101 UNSAT verdicts in the diagnostic.
The diagnostic itself does not check UNSAT proofs. The separate
source-bound check covers this newly admitted refutation. The
quantified recurrence input stayed unknown, with timeout observed
again on some trials. There were no contradictory verdicts, replay
failures or human preferences.
[Paired observations](../../../bench-results/solver-review-c/joint/nonexpanding-splice-length/regression-pairs.jsonl.gz)
[Feedback audit](../../../bench-results/solver-review-c/joint/nonexpanding-splice-length/feedback.json)
[Evidence and timing controls](../../../bench-results/solver-review-c/joint/nonexpanding-splice-length/controls.log)
[Exact arithmetic module](../../../bench-results/solver-review-c/joint/nonexpanding-splice-length/issue6637.lean.gz)
[Pinned Lean replay](../../../bench-results/solver-review-c/joint/nonexpanding-splice-length/lean-replay.log.gz)

### Cold integer reconstruction under a string-evidence deadline

At `a95902f01`, timed string evidence reuses time remaining from
ingest and decision. The optional Lean backing for a source-length
certificate uses an already initialized integer template. The cache
readiness check neither initializes the template nor waits for a
concurrent initialization. An untimed call or direct reconstruction
can still build the integer development. Synchronous kernel calls
remain a deadline boundary, so the front door checks at stage
boundaries and discards optional modules that complete late.

A fresh-process control on `issue6637-replace-re-all` returned a
verified arithmetic certificate without initializing the integer
template. An explicit warm-up in that process restored optional
Lean production and successful module replay. The existing untimed
reconstruction and tamper tests still require and check the module
where supported.

In cold ABBA runs at the same three-second solver setting on two
subjects, the original binaries produced evidence in 3.59 to 9.70 s.
The new binaries returned arithmetic certificates in 5.0 to 12.9 ms.
All eight reports verified on the retained and freshly parsed source
and rejected the changed source. The old reports included optional
Lean reconstruction. The new timed cold reports leave it out. These
measurements cover two source-length fixtures and do not estimate a
corpus-wide speedup.

The separate 221-input solve comparison retained all source hashes
and verdict categories, with 31 errors, 17 unknowns, 65 flat SAT
replays, seven source-word SAT replays and 101 unchecked UNSAT
verdicts. The quantified recurrence input remained unknown, with
incomplete in all four new observations. The feedback audit found no
contradictory verdicts or replay failures and collected no human
preferences.
[Cold evidence comparison](../../../bench-results/solver-review-c/joint/cold-string-evidence/cold-evidence-abba.log)
[Controls](../../../bench-results/solver-review-c/joint/cold-string-evidence/controls.log)
[Paired solve observations](../../../bench-results/solver-review-c/joint/cold-string-evidence/regression-pairs.jsonl.gz)
[Feedback audit](../../../bench-results/solver-review-c/joint/cold-string-evidence/feedback.json)

### Source certificate audit of the 101 UNSAT subjects

Both release probes ran at `07226978f` against the original files in the
221-block [paired solve archive](../../../bench-results/solver-review-c/joint/cold-string-evidence/regression-pairs.jsonl.gz).
The auditor validated each archived source digest and required 101 distinct
UNSAT subjects. The 3-second solver configuration was separate from the
90-second process watchdog and 8 GiB address-space limit.

The report checker verified 86 of 101 on both the retained representation
and a fresh source parse, and each accepted certificate failed on the
changed query. All 88 historical subjects retained their prior coverage
category. All 13 added subjects passed fresh replay: ten BV and two
sequence term-level certificates, and one string length certificate.
Eight source cases still report an unfaithful lowered subject. Seven
others returned UNSAT without a certificate, comprising three array
cases and four induction cases.

The direct checker passed DRAT and LRAT on all 43 QF_BV sources, with
changed, gutted and damaged controls rejected. Those 43 are included in
the 86 verified reports. The export probe also found 19 Alethe proofs
that passed checking and rejected removed premises. Seven verified
reports list at least one uncertified translation step, so the replay
count carries the trust entries in the raw rows.

Ten report workers exceeded three seconds end to end. In seven of
those runs, the diagnostic fragment scan alone exceeded three seconds.
The two largest outliers were LRA scans of 35.10 and 26.96 seconds.
Three report production calls exceeded three seconds even before the
scan and replay. This was a coverage run alongside the push gates, so
those timings identify targets for isolated measurement. No report or
proof worker hit the 90-second watchdog.

[Source reports](../../../bench-results/solver-review-c/joint/source-unsat-101/unsat.jsonl),
[direct clausal controls](../../../bench-results/solver-review-c/joint/source-unsat-101/clausal.jsonl),
and [family counts](../../../bench-results/solver-review-c/joint/source-unsat-101/summary.tsv).

```sh
python3 scripts/solver-review-evidence-summary.py bench-results/solver-review-c/joint/source-unsat-101 \
  --archive bench-results/solver-review-c/joint/cold-string-evidence/regression-pairs.jsonl.gz \
  --expected-unsat 101
```

### Separate replay from the reconstruction classifier

The report worker now accepts a mode that skips the optional Lean fragment
scan. It still produces the same evidence, checks the retained report,
reparses the original source and repeats the changed-query control. A
faithful source view is labeled `unscanned` when the scan is skipped.
An unfaithful view retains the `source` label. Both use a zero scan time.
This leaves the original classifier available for reconstruction audits
and gives the timing campaign a worker that measures evidence directly.

The classifier is allowed to trial-build a Lean proof. In particular,
the conjunctive LRA Farkas branch checks its arithmetic certificate,
builds the constructed-real context and asks the kernel to infer the
trial refutation before selecting the Lean route. That work is outside
the evidence producer timing and can also warm the process before
replay. The report-only mode avoids this intervention.

At `2705ecf53`, the second full audit matched all 101 report kinds, trust
entries, retained and fresh checks, changed-query checks and Alethe export
availability from the original audit. The number of report workers over
three seconds fell from ten to three. The remaining workers spent
3.275 s and 3.590 s producing two Diophantine reports, and 3.001 s
producing an uncertified induction report. These are subsequent budget
targets. The 15 certificate gaps remain recorded by subject.

[Unscanned report observations](../../../bench-results/solver-review-c/joint/report-scan-budget/unsat.jsonl).

Fresh processes with the same executable ran scan, skip, skip, scan on
each of three subjects. The two LRA fixtures took 28.25–32.18 s with the
scan and 4.27–7.27 ms without it. Their scanned runs spent 28.09–32.00 s
in classification. The Diophantine parity control took 3.47–3.78 s
with the scan and 3.64–3.73 s without it, with production accounting
for the delay. All twelve reports passed retained and fresh replay
and rejected the changed query. These are two LRA fixtures and one
negative timing control, run while other validation work was active.
[Paired process timings](../../../bench-results/solver-review-c/joint/report-scan-budget/paired.jsonl).

The pre-push timeout-attribution suite exposed a nondeterministic control.
The nonlinear query could finish with an incomplete result within its
1 ms budget, leaving no timeout to attribute. The suite now retains its
driven expired-query check and tests conversion of a typed timeout
directly, including the original detail. All seven suite tests passed.

### Timed Diophantine evidence

At `fa5c1ae3b`, timed Diophantine reports use the checked arithmetic
certificate immediately. Optional Lean backing uses the same deadline
and warmed integer-template requirement as string length evidence. The
text evidence entry point starts that deadline before parsing. Standalone
production and untimed requests can initialize the template. Any optional
module completed after the deadline is dropped. Synchronous reconstruction
can still overrun a deadline during the work itself.

Fresh-process ABBA on the two previously late Diophantine sources measured
3.283–3.573 s before and 3.676–6.442 ms after. The same release executable
hashes appear in the corresponding full source sweeps. All eight reports
had verified retained and fresh replay and rejected the changed query.
The fresh-process test verifies the cold certificate with the template
still uninitialized, followed by untimed and warm timed Lean replay.

The 101-subject rerun matched every certificate kind, trust entry, retained
and fresh replay status, changed-query check and proof-export availability.
One producer exceeded three seconds at 3.001 s
(`guarded_parity_range.smt2`). The 15 certificate gaps are still present.
These timings cover two paired Diophantine fixtures, and the full rerun
is a coverage check using a three-second configuration.

[Paired timings](../../../bench-results/solver-review-c/joint/diophantine-budget/paired.jsonl)
and [source rerun](../../../bench-results/solver-review-c/joint/diophantine-budget/unsat.jsonl).

### Natural induction dispatch budget

Four fresh report processes on the guarded parity source alternated tracing
off, on, on, and off. Each returned uncertified UNSAT in 3.007–3.009 s.
In the traced runs e-graph search declined after 0.862–1.096 s, MBQI
returned after 1.236–1.473 s, and induction itself committed UNSAT in
4 ms. The report still attempted the generic certificate search with
the remaining time. The dominant cost is the quantified dispatch and
certificate retry. A source-bound induction certificate remains the
next evidence task.

The induction route now shares a single timeout between recognition,
base, and step. Each ground solver receives the remaining budget, and
the route declines if a ground answer arrives after the deadline. The
quantifier scan visits each shared term once without recursing through
the DAG. The source audit still records uncertified UNSAT on this fixture and
the generic quantified retry remains the evidence fallback.

[Handoff trace observations](../../../bench-results/solver-review-c/joint/induction-obligation-budget/handoff.jsonl).

Two smaller parity ground controls use a manually instantiated base and
step. Both produced arithmetic DPLL refutations with verified retained
replay. Both failed same-source replay on a fresh parse. The step control
uses the recurrence instance at the predecessor required by the proof.
The experiment isolates a portability gap in the available ground evidence
and leaves the source-bound induction proof open. Keep the original-query
binding and foreign-source controls when addressing this failure.

[Ground controls and replay outcomes](../../../bench-results/solver-review-c/joint/induction-obligation-budget/parity-ground-controls.jsonl).

### Fresh replay of arithmetic DPLL parity obligations

At `8893fcf03`, the evidence dispatcher confines speculative Alethe
lowering to scratch arenas. Both the zero-trust ladder and the mixed
UF/arithmetic ladder can intern terms while declining. Before the fix,
those terms shifted the allocation of the subsequent arithmetic DPLL
certificate. A retained arena included the speculative allocations and
passed replay. A fresh parse did not include them and rejected the
same-source certificate.

The parity base and step controls now pass both retained and fresh
replay. A changed arithmetic premise remains rejected. The Alethe
certificates own their serialized terms and replay from source. The
change isolates their staging allocations and leaves arithmetic DPLL
certificates tied to the deterministic arena construction used by the
producer and checker.

In paired fresh processes, both old ground reports failed same-source
replay twice. Both new reports passed twice. All eight runs verified
the retained certificate and rejected the changed query. The unscanned
101-subject rerun matched every report kind, trust entry, fresh and
retained replay result, changed-query control, and export availability.
The 15 certificate gaps in that population remain. The controls cover the two ground obligations. The source-bound
induction proof remains open.

[Paired ground rerun](../../../bench-results/solver-review-c/joint/arith-dpll-fresh-replay/parity-pairs.jsonl)
and [full source rerun](../../../bench-results/solver-review-c/joint/arith-dpll-fresh-replay/unsat.jsonl).

### Generated parity obligations and artifact reporting

A regression test now invokes the induction route to construct the
guarded parity obligations from the original SMT-LIB source. It produces
an arithmetic DPLL refutation for each obligation in scratch space.
A fresh source parse regenerates both obligations and checks the recorded
proofs. Changes to the base premise or recurrence and swapping the two
proofs are rejected. This covers source-derived ground replay. The
public evidence envelope for the full induction rule remains open.

Small arithmetic DPLL refutations prove propositional closure by
enumeration. They now report an external DRAT artifact only when the
refutation actually carries one. A large propositional closure serves
as the positive artifact control. That artifact checks the propositional
closure. The arithmetic lemmas still require their own checks.

The release gate also exposed a wall-clock assumption in the terminal
UF overbound test. It now invokes the actual dispatch stage for each
policy and verifies the terminal pathological refusal and its counters.
That control is independent of time spent in unrelated earlier stages
of the full dispatcher.

### Native evidence for guarded induction

The [induction evidence decision](../../research/09-decisions/adr-8462-checked-natural-induction-obligations.md)
adds a report containing two arithmetic DPLL refutations. A fresh checker
reconstructs the guarded goal, its base and its successor obligations
from the source. It checks the two refutations in their corresponding
obligations and rejects changed premises and swapped proofs. The step
variable also avoids internal symbols already present in the input arena.
An adversarial typed control fixes the old reserved name to zero and
rejects a false induction conclusion with counterexample 2.

The first release sweep upgraded the four previously uncertified
induction subjects. A second timing block exposed an occasional fallback
at a 250 ms speculative cap. The final release at `980652018` reserves
at most one second or one third of the remaining timed request for the
two ground proofs. Its 101-subject audit has 90 verified, eight
unfaithful and three uncertified reports. The four induction upgrades
are the only outcome differences. Every measured production stage in
this repeat stayed within the three-second configuration.

The final paired reports cover all twelve induction sources, including
six declared-satisfiable controls with unchanged outcome categories.
Both candidate runs on each of four proof gains verified original-source
replay and rejected the changed query. End-to-end times across those
inputs were 0.940–3.014 s before and 9.8–431.9 ms after. On guarded
parity the two candidate runs took 430.9 and 431.9 ms. The factorial
bound and Gauss sum remained unknown. These are report measurements under
a three-second configuration. The resulting induction proof is
checkable in-tree, and whole-proof Lean export remains open.

[Initial timing block](../../../bench-results/solver-review-c/joint/native-induction/initial-pairs.jsonl),
[final timing block](../../../bench-results/solver-review-c/joint/native-induction/paired.jsonl),
and [101-subject evidence rerun](../../../bench-results/solver-review-c/joint/native-induction/unsat.jsonl).

### Exact literal sequence replacement replay

The [literal sequence replacement decision](../../research/09-decisions/adr-8463-exact-literal-sequence-replacement-comparison.md)
adds an exact lowering for literal replacement comparisons. It compares
output fragments against the expected sequence, using the scalar terms
parsed from the original source. The matcher consumes non-overlapping
occurrences from left to right and treats an empty pattern as identity.
The explicit comparison introduces no packed sequence or element width.
The ordinary term-level refutation checker can now replay the original
cvc5 sequence replacement input. A changed expected sequence is SAT and
the original refutation fails on it.

At `35115faeb`, 91 of 101 UNSAT reports verified by fresh source replay.
Seven remained unfaithful and three remained uncertified. The original
sequence replacement was the only change in proof coverage or report
category and neither build exported a standalone proof for it. Paired
cold reports on that fixture took 23.0–26.2 ms before and 7.1–8.6 ms
after. Both new retained and fresh checks passed and the changed query
failed. The parser suite passed all 288 tests.

[Source evidence rerun](../../../bench-results/solver-review-c/joint/literal-sequence-replace-replay/unsat.jsonl)
and [paired fixture measurements](../../../bench-results/solver-review-c/joint/literal-sequence-replace-replay/paired.jsonl).

The 221-input paired solve sweep preserved every result category across
the pinned sources. It recorded 65 flat SAT replays, seven source-word
SAT replays, 101 UNSAT verdicts in the solve-only diagnostic, 17
unknowns and 31 errors. The feedback audit found no verdict
contradiction or replay failure and collected zero human preferences.
It records changed route attribution separately.

[Paired solve observations](../../../bench-results/solver-review-c/joint/literal-sequence-replace-replay/regression-pairs.jsonl.gz)
and [feedback audit](../../../bench-results/solver-review-c/joint/literal-sequence-replace-replay/feedback.json).

The previous integration attempt passed the complete workspace Clippy
gate and the solver unit sweep. The wide Float128 FMA correctness test
hit the shared 30-second limit in the SMT-LIB suite. Its dedicated
120-second test configuration keeps the same symbolic query and SAT
assertion and gives the expensive debug solve time under parallel gates.

### Exact string rewrite and containment replay

The [source string rewrite decision](../../research/09-decisions/adr-8464-source-string-rewrite-refutations.md)
adds a certificate for a false source conjunct or incompatible literal
containment requirements. Replay validates the flat source declarations,
active assertions, and expression sorts before checking the selected rule.
The certificate preserves the source commands and cites only active
conjuncts. Neither the packed arena nor a new solver verdict is needed.

The guarded normalizer now handles first replacement in a literal
subject with a literal needle and a symbolic replacement. It uses the
first code-point match and keeps the replacement between exact literal
prefix and suffix. The containment rule checks that both requirements
have the same subject and the forbidden literal is a factor of the
required literal. Controls reject malformed sorts, shadowed operators,
out-of-scope or disjunctive premises, different subjects and non-factors.

At `315b762e5`, all seven formerly unfaithful source-string reports
became verified. These are the only changes in the 101-subject rerun.
It records 98 verified and three uncertified array-related results.
Both candidate processes on each of the seven inputs passed retained
and fresh replay and rejected changed source. Archived report times
span 7.0–345.8 ms before and 5.9–333.2 ms after across distinct
fixtures, so the ranges serve as timing context for the proof coverage
gain. All 290 parser tests and six focused evidence front-door tests
passed. The broader string-length suite passed all seven tests before
the containment extension.

[Source audit](../../../bench-results/solver-review-c/joint/exact-string-rewrite-replay/unsat.jsonl)
and [paired observations](../../../bench-results/solver-review-c/joint/exact-string-rewrite-replay/paired.jsonl).

The first 221-input paired solve sweep had one invalid block. One
unattributed run of `bug615` returned unknown near the three-second
budget and the other three runs replayed SAT. The same executable
repeated the full sweep and replayed all four checks on that subject.
The repeat matched the baseline categories on all 221 inputs. Its
feedback audit found no contradiction or replay failure and collected
zero human preferences. The failed block remains available as a timing
diagnostic.

[Repeated solve sweep](../../../bench-results/solver-review-c/joint/exact-string-rewrite-replay/regression-pairs.jsonl.gz),
[feedback audit](../../../bench-results/solver-review-c/joint/exact-string-rewrite-replay/feedback.json),
and [unstable first block](../../../bench-results/solver-review-c/joint/exact-string-rewrite-replay/unstable-bug615.jsonl).

### Close the three remaining array certificate gaps

The [small-array evidence decision](../../research/09-decisions/adr-8465-small-array-refutation-evidence.md)
adds two source checks after an existing UNSAT decision. For the small
Boolean-array input, the checker evaluates each original assertion over
every assignment of scalar Booleans and the two cells of each array.
For each wide-BV input, the checker finds the cited positive equality
of stores, verifies the same last-write index, and checks the clausal
proof against the equality forced between the two stored values. The
bit-blast trust step is recorded separately from the array read rule.

At `c4fcb71a9`, all 101 original UNSAT subjects passed both retained
and fresh source replay. The three array upgrades are the only changes
from the previous source audit. No production stage measured over
three seconds in this run. The paired cold reports on the three arrays
took 10.8–54.0 ms before and 7.7–29.6 ms after. These ranges span three
different fixtures and the primary result is the coverage gain. The
six new reports rejected changed source. The focused test also rejects
a mismatched clausal payload.

[Full source audit](../../../bench-results/solver-review-c/joint/small-array-source-replay/unsat.jsonl)
and [paired array reports](../../../bench-results/solver-review-c/joint/small-array-source-replay/paired.jsonl).

The corresponding 221-input solve sweep matched every prior result
category. It recorded 65 flat SAT replays, seven source-word SAT
replays, 101 UNSAT verdicts in the solve-only diagnostic, 17 unknowns
and 31 errors. The paired feedback audit found no contradiction or
replay failure. It remains diagnostic and contains zero human
preference labels.

[Paired solve sweep](../../../bench-results/solver-review-c/joint/small-array-source-replay/regression-pairs.jsonl.gz)
and [feedback audit](../../../bench-results/solver-review-c/joint/small-array-source-replay/feedback.json).

The [exact-commit repeat](../../../bench-results/solver-review-c/joint/small-array-source-replay/confirmed-unsat.jsonl.gz)
at `3b45ebabd` includes the final verifier DAG bound. It matched all
101 source digests, evidence kinds and trust entries. Every retained
and fresh replay verified, and every changed query was rejected.

The [feedback evidence join](../../../bench-results/solver-review-c/joint/small-array-source-replay/feedback-evidence-join.json.gz)
validates the same-revision solve blocks and source certificate reports
at `c4fcb71a9`. It finds 101 source-replayed UNSAT cases, 72 replayed
SAT cases, 17 unknowns and 31 errors. The join rejects changed source
digests, failed controls, and replay from a different solver revision,
even when that replay passes. The evidence covers whole scripts. It
assigns no route credit, human preferences or training approval.
Per-subject trust steps remain attached. Eight joined UNSAT reports
record an uncertified reduction, 43 have an explicitly empty trust
step list, and the 120 records outside the UNSAT join have no
trust observation from this diagnostic.

### Separate the final route from the longest recorded attempt

The [paired timing audit](../../../bench-results/solver-review-c/joint/small-array-source-replay/trace-timing.json.gz)
at `c4fcb71a9` covers 221 complete ABBA blocks and 442 attributed
trials. Of the 346 trials with a final decision, 261 have a different
route on the longest completed segment. In 159 trials the final
route was QF_BV and the longest segment was the online difference
logic attempt. Six traced solves exceeded the 3 s setting. Recorded
segments sum to at most the measured solve time in all 442 trials.
The remainder is unassigned. That accounting check alone cannot
establish exclusive time or prove the absence of overlap.

Across the 221 subject-level pairs, the median attributed minus
unattributed solve time is −0.228 ms. Differences range from −66.057
to +36.549 ms under the archived four-worker schedule. These are
paired observations with fixed ABBA order and concurrent workers.
They do not establish causal recorder overhead. Keep the decider,
costliest completed segment and unassigned interval as distinct
fields for feedback and optimization.

The dispatcher now reuses its lifted-term feature scan to decline
`dl-online` before its second DAG walk when neither Int nor Real occurs.
The difference-logic admission walk requires at least one such term
even for a purely propositional skeleton. The existing decline event
is preserved. Its elapsed value is a recording interval that can include
preceding feature work, so compare the direct DL entry counter separately
from the trace timing. Mixed and arithmetic queries still use the
existing admission, solving and evidence routes.

At `c8b0a25a2`, the locked full-feature release run passed all 52
`dl_online::tests`, including the typed BV control with zero measured
difference-logic calls, source-bound real certificates, and the
100,000-node Boolean-spine admission control. The pre-change release
reported one difference-logic call on the same BV equality control.
The call count verifies the removed work. The full solve comparison
is pending.

Two additional typed controls retained an original numeric difference
cycle through dispatch. The release candidate returned UNSAT and
recorded one DL probe call for each of the Int and Real cycles.
A single bound on an integer is solved after it has been reduced to
a nonnumeric residual, so it is unsuitable as the positive probe control.

### Distinguish inventory from exercised trust

Reconciliation at `355b1c162` matched 27 workspace crates, 2,356
Rust files, 45 route labels, 65 proof fragments and 15 trust IDs.
The [trust coverage audit](../../../bench-results/solver-review-c/joint/small-array-source-replay/trust-coverage.json)
joins those IDs to the exact-revision 101-subject replay archive.
The archive exercises 24 evidence kinds and records nine trust IDs.
Forty-three reports have an empty trust step list. Bit-blasting and
FP-to-BV lowering still have uncertified steps in verified reports.
Retain those flags in any feedback export. The archive was collected
without optional fragment classification, so it supplies no
65-fragment coverage estimate.

The gate inventory still lists 81 named solver integration suites
among 358, with 276 explicitly unreviewed. The full-feature solver
unit sweep in the push hook already includes the new BV admission
control. The evidence gate also runs the separate decision and
evidence agreement suite on solver changes.

The [integrated ingest repeat](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-ingest-unsat.jsonl.gz)
at `bcd9feeca` matched all 101 source digests, certificate kinds
and trust records. Every retained and fresh replay verified, and
every changed-source control was rejected. All 54 session tests
also passed on the same integrated revision.

The [combined distributivity and ingest replay](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-distributivity-unsat.jsonl.gz)
at `66babc213` matches all 101 source digests, evidence kinds,
trust records and retained, fresh and changed-query outcomes from
the earlier integrated ingest revision.

On the original [Ridecore source](../../../bench-results/solver-review-20261212/b/ingest-reader-deadline/text-evidence.json),
the integrated evidence producer reported an ingest timeout with
no faithful checking subject and exited zero under the 8 GiB cap.
Retained-check telemetry reported `UnfaithfulSubject`. The
process returned in 5.55 s, including the file read.

The [combined 221-input solve sweep](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-distributivity-pairs.jsonl.gz)
matched each input, verdict and model replay result. The runner exits
nonzero for the same 31 single-result errors already present in the
baseline. Their exit states and categories match case by case.

### Integrated route coverage and remaining losses

The [route census](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-routes.tsv)
and [transition counts](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-transitions.tsv)
come from the 442 attributed trials on 221 distinct input paths at
`66babc213`. They record 49 observed labels. They exercise 29 of the
45 registered labels and 20 additional runtime labels. Twenty-seven
labels make a final decision. Unobserved routes remain in the
inventory. The graph shows selected consecutive trace events,
including repeated attempts and return paths. Its edge counts
describe runtime observations, not a static call graph.

```mermaid
flowchart LR
    Start([Start]) -->|442| Parse["fd:parse"]
    Parse -->|360| Probe["probe"]
    Parse -->|62| Error["single-result error"]
    Parse -->|44| String["fd:source-string"]
    Probe -->|336| DL["dl-online"]
    DL -->|242| BV["qf-bv"]
    DL -->|138| LRA["lia-simplex"]
    LRA -->|132| LIA["lia-dpll"]
    LIA -->|122| NIA["nia-square"]
    BV -->|114| U["UNSAT verdict"]
    BV -->|56| S["SAT model replay passed"]
```

| Evidence plane | Measured coverage | Remaining gap |
|---|---|---|
| Original SAT models | 65 flat and seven source-word replays in the 221-path sweep | The multi-check session evidence is separate. Other logics and bindings need their own matched controls. |
| Original UNSAT reports | 101 of 101 retained and fresh checks. All 101 changed sources rejected. | Nine of 15 trust IDs appear in the archive. Eight reports in the same-revision feedback join still carry an uncertified reduction. |
| Routing | 442 complete attributed observations and 120 distinct recorded transitions | Sequences and closed timing intervals identify possible work. They do not establish causal route cost or action credit. |
| Native integration suites | 81 of 358 suites mapped to named gates, including focused subsets | The tracker lists 276 unreviewed suites. A named target can cover only a subset of its tests. |
| Feedback | Whole-script evidence join and separate check-level session audit | No human preferences or approved training rows. Route-level credit requires a new paired intervention with verified active-query identity. |

| Source family | Single-result errors | Unknowns |
|---|---:|---:|
| QF_ABV | 3 | 0 |
| QF_LIA | 0 | 1 |
| QF_S | 2 | 2 |
| QF_SLIA | 8 | 4 |
| Sequences | 18 | 3 |
| UFLIA induction | 0 | 7 |

The three QF_ABV errors are multi-check scripts. Their six checks
decide and replay through the session front door. The 17 unknowns
include seven bounded or coarsely abstracted string/sequence cases,
seven quantified cases and three other arithmetic cases. Two of
the seven quantified cases are timeouts. The taxonomy describes
the recorded stopping reason and can span multiple attempts.

| Priority | Risk or loss | Evidence and next check |
|---|---|---|
| Soundness | Incorrect active scope or a source-incompatible certificate could turn a valid result into invalid feedback. | Six production session checks and eight cross-verdict swaps cover the current scope controls. Broaden to reset, declaration lifetimes and portable proofs. Keep proof assumptions in the feedback records. |
| Recoverable decisions | Sequence and string admission and quantified fallback leave the largest groups of single-result losses. | The table bounds the observed subjects. Use source replay and exact scope before removing a refusal or promoting a bounded verdict. |
| Cost and memory | Repeated shape scans, unpolled phases and parser cleanup can consume the budget before solving. | Ridecore demonstrates ingest allocation failure and improvement with a bounded reader. Difference-logic counters show one avoided call on a BV control. Separate parsing, search and cleanup in any throughput claim. |
| Proof coverage | A checked certificate can rely on an uncertified lowering. Portable proof and kernel admission cover different boundaries. | Preserve the eight flagged trust records. Expand external replay, including the unresolved conjunctive BV export, before assigning proof-level credit. |
| Policy validation | Lazy routing did not meet the registered hardware or synthetic criteria. | The observed results justify retaining the default. Broader evaluation needs independent industrial families and causal measurements of route selection. |

### Self-update replay and route timing

The [same-revision feedback join](../../../bench-results/solver-review-c/joint/small-array-source-replay/self-update-feedback-join.json.gz)
at `9247606d4` records 108 source-replayed UNSAT cases, 79 SAT cases
with replayed models, 17 unknowns, and 17 errors. Among UNSAT cases,
19 returned an Alethe export and 89 reported it absent. Eight carry an
uncertified trust step. The join records zero alarms and zero human
preferences. It grants neither route credit nor training approval.

The [route timing audit](../../../bench-results/solver-review-c/joint/small-array-source-replay/self-update-trace-timing.json.gz)
covers 442 traced trials. Of 374 traced decisions, 284 identify
different routes for the decision and the longest recorded segment.
The fixed-order comparison under four workers has a median traced
minus untraced difference of −0.158 ms, ranging from −132.127 ms to
+72.574 ms. This schedule cannot establish recorder overhead.

Six traced solves crossed the 3 s budget. Two attempts on
`arith_prp-13-24` ran for 3.033–3.035 s and spent 3.016–3.017 s in the
linear arithmetic route. Two attempts each on `guarded_product_factorial_bound`
and `guarded_sum_gauss` ran for 3.001–3.002 s before returning the
e-matching timeout. These lead to separate admission and cancellation
checks.

The [singleton-read feedback join](../../../bench-results/solver-review-c/joint/small-array-source-replay/singleton-read-feedback-join.json.gz)
at `bdff00d8b` observes 109 source-replayed UNSAT, 79 replayed SAT,
17 unknown and 16 errors. The added source refutation reports Alethe
absent, raising the absent count to 90 among UNSAT cases. The 19 returned
exports, eight reports with an uncertified trust step, and zero human
preferences are unchanged.

### Compare matched verdicts and deadlines by family

The [paired comparator](../../../scripts/solver-review-paired-delta.py)
checks source digests, trial schedules and run controls before comparing
verdict and replay fields. It keeps the per-family verdict counts,
joint decisions, overshoot, observed untraced latency deltas and PAR-2.
Undecided and late trials receive twice the configured solve budget.
An altered input digest, trial timeout or population fails validation.

The [singleton-read comparison](../../../bench-results/solver-review-c/joint/small-array-source-replay/singleton-read-paired-delta.json.gz)
covers 221 subjects and 884 trial slots. PAR-2 averaged 0.964 s before
and 0.936 s after under the same controls. One previously errored source
now decides in four trials. The 748 joint decisions agree and no replay
failure was recorded. Both runs have 12 trials over budget.

The [arithmetic admission replay](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-arith-admission-unsat.jsonl.gz)
at `1ca7c3be1` verified all 109 retained and fresh refutations and
rejected every changed query. The same-revision join preserved all 221
source classifications, proof export states and trust fields from the
singleton-read baseline.

The [online LIA evidence repeat](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-online-lia-unsat.jsonl.gz)
checks all 109 reports at `1e66194a1` and preserves the previous
classifications, export availability and trust fields. The
[singleton-prefix paired comparison](../../../bench-results/solver-review-c/joint/small-array-source-replay/singleton-prefix-paired-delta.json.gz)
finds one additional UNSAT subject. The
[110-source replay](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-singleton-prefix-unsat.jsonl.gz)
at `99d97d762` verifies all retained and fresh checks and rejects
all changed-query controls. The [feedback join](../../../bench-results/solver-review-c/joint/small-array-source-replay/singleton-prefix-feedback-join.json.gz)
records 19 returned and 91 absent Alethe exports, eight refutations
with an uncertified trust step, and zero human preferences.

### Quantified deadlines and final ground checks

The online LIA diagnostic also captures quantified cases. In the two
traced trials on `guarded_sum_gauss`, the e-graph reported expiry during
an interleaved ground check, with a resource-limit label. The terminal
reason reported only that the quantified clock expired after e-matching.
For `guarded_product_factorial_bound` and `unguarded_recurrence_nonneg`,
the e-graph reported a fixpoint while the caller again saw only the
outer timeout. The route and final messages did not identify whether
the accumulated set reached a final ground check with time left.

E-matching clock exits now use the timeout kind. A final ground timeout
retains the loop stopping condition and the ground check's reason.
When the shared deadline has expired, the outer solver includes the
refuter's reason in its terminal timeout. An expired-ground-check
control distinguishes wall-clock expiry from the ground-count cap.
A live-budget control leaves subsequent quantified routes eligible.

### Route coverage after singleton-prefix recovery

The [route census](../../../bench-results/solver-review-c/joint/small-array-source-replay/singleton-prefix-routes.tsv)
and [observed transitions](../../../bench-results/solver-review-c/joint/small-array-source-replay/singleton-prefix-transitions.tsv)
at `99d97d762` cover 442 attributed trials. They observe 30 of 45
registered labels, 20 additional labels and 122 distinct directed
transitions. Twenty-eight labels made a final decision.
`fd:word-only-fallback` is the added observed label relative to the
earlier integrated route census, with eight decisions across four
subjects. It covers the original nested suffix, opaque self-update,
singleton read and singleton prefix.

Focused tests at `3506dc2e3` extend the corpus census.

| Route or mode | Control and observed result |
|---|---|
| SMT-LIB source FP prefix | `source_fp_prefix_monotonicity_refutes_before_bitblast_search` sets the parsed source-refutation flag and returns UNSAT with a 1 ms search budget. |
| `fd:length-lia` | `the_length_lia_route_withholds_past_the_packed_cap` asserts the exact SAT decider and withholds the packed replay pair once the witness exceeds the packing bound. |
| Online string, direct helper | `online_string_verdict_decides_disjunctive_skeleton` constructs the disjunctive Boolean word skeleton and returns UNSAT through the online helper. |
| Ground real scenarios | `real_scenarios_decide_through_fourier_motzkin` executes the ground real scenario test. |
| Quantified Fourier–Motzkin, vacuous universals, and universal validity | The typed integration suites `quant_fourier_motzkin`, `quant_vacuous`, and `quant_valid_universal` pass 15, 8, and 11 tests respectively. Their controls cover real residuals, nonlinear refusals, and universal witnesses. |

The production references for `fd:dispatch` are its registry entry and
the exported constant in `route_trace.rs`. Static search of workspace
Rust sources finds the remaining references in the registry tests.
`int-linear-refuters` is the dispatcher ownership and typed error
label for the integer linear group. Its production entry in
`auto.rs` runs the member engines, which record their own route
events. Runtime coverage should inspect those member labels.

The [four focused SMT-LIB traces](../../../bench-results/solver-review-c/joint/small-array-source-replay/focused-route-controls.json)
use the exact release executable from the `3506dc2e3` corpus run
and carry their constructed sources. Both traced trials in each
case identify the same final route. Three add observed labels
outside the corpus census, including `fd:source-fp-prefix`,
`fd:length-lia`, and `q:fourier-motzkin`. The online string
control completes at `fd:source-string` through SMT-LIB and
uses the online engine when the test calls the helper directly.
The length witness is unavailable for source replay in the text
trace; the focused pairing test checks that the packed witness is
also withheld.

The [paired quantified-timeout repeat](../../../bench-results/solver-review-c/joint/small-array-source-replay/quantified-deadline-paired-delta.json.gz)
matches all 884 verdict and replay observations in the
[221-input sweep](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-quantified-deadline-pairs.jsonl.gz)
at `3506dc2e3`. Both traced Gauss trials now report an interleaved
ground-check timeout. Both traced trials of the factorial and recurrence
subjects report a final ground-check timeout after fixpoint, including
the declined reduced solver's cause. The recurrence path exposed an
incremental arithmetic clock exit classified as a resource limit.

The [exact deadline revision's source audit](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-quantified-deadline-unsat.jsonl.gz)
verifies 110 retained and fresh refutations and rejects every changed
source. The same-revision feedback join preserves all 221 source
classifications and the 110 reports' trust and export fields.

The quantified ground refutation retry now admits an unsupported-fragment
decline when a quantifier-free subset exists. The retry boundary preserves
backend failures, parse errors and invalid assertion errors even with that
subset available. A focused control exercises all four error classes
and the missing-subset case.

The incremental arithmetic SAT loop now reports wall-clock expiry as
a timeout before starting another round. Resource-limit status continues
to identify the core-size and skeleton-size guards. An expired-clock
control verifies that the SAT loop starts zero rounds.

### Distinct observations per source

The feedback audit validates each source's trial block in addition to
rejecting a wholly copied archive. An identical block reused in a later
run is flagged for that source, even if the remaining run contains new
trials. Eligibility for the stable replay diagnostic also requires a
source observation in every compared run and a single observed final
decider.

The [three-archive diagnostic](../../../bench-results/solver-review-c/joint/small-array-source-replay/feedback-distinct-observations.json.gz)
at `1ca7c3be1`, `99d97d762`, and `3506dc2e3` yields 68 stable replay
diagnostics. Neither a copied block nor a missing subject occurs in
these archives. Replacing one SAT block in the last archive with its
earlier trial rows passes archive validation and flags exactly that
source in the feedback audit. The report assigns zero human
preferences, route credit, or training approval.

The evidence join verifies every observed trust ID against
`ALL_TRUST_IDS` in the report's pinned solver revision. The
110-source quantified-timeout audit generates the same report
under this check. An otherwise valid archive modified to claim
a certified, unregistered reduction fails the join.

### Ground retry and incremental clock repeat

The [paired comparison](../../../bench-results/solver-review-c/joint/small-array-source-replay/ground-errors-paired-delta.json.gz)
at `d409727d5` preserves all 884 verdict and replay observations from
the preceding 221-input run. All four recurrence trials report a
typed timeout in the reduced solver's cause. Three carry the
incremental arithmetic round-expiry detail. Over-budget counts agree
at 16. The [raw observations](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-ground-errors-pairs.jsonl.gz)
remain training diagnostics.

All [110 exact source refutations](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-ground-errors-unsat.jsonl.gz)
passed retained and fresh replay and rejected a changed source. The
same-revision join matches every prior classification, proof export
status, and trust field.

### Retained length-route SAT evidence

The length route can retain a model certificate with the original
expressions and the correspondence from source variables to sequence
bindings. The text evidence checker confirms the subject and evaluates
the model currently carried by the report. Both retained and fresh
checks use the source expressions. A changed subject or a changed
integer binding fails. An arena-only check reports an unavailable
faithful subject.

The [paired source-length controls](../../../bench-results/solver-review-c/joint/small-array-source-replay/length-source-focused.json)
at `b3d680cbe` replay both 20-character assignments on all four
trials, with and without an integer binding. Source replay took
8–11 µs per trial. The [paired corpus comparison](../../../bench-results/solver-review-c/joint/small-array-source-replay/length-source-paired-delta.json.gz)
preserves all 884 verdict and replay fields, and the
[exact source audit](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-length-source-unsat.jsonl.gz)
verifies 110 UNSAT reports and rejects every changed query. The
[raw 221-input run](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-length-source-pairs.jsonl.gz)
has the same source classifications, trust and export fields as the
preceding run.

### Reconstruction dependency gate

The [module-graph comparison](../../../bench-results/solver-review-c/joint/small-array-source-replay/reconstruction-boundary-graph.json)
records a 43-module theory component of 141,526 lines on the parent
and the length SAT evidence revision. Both exceed the historical
58,215-line ratchet. The SAT evidence commit added one direct edge
to the certificate-data module. The follow-up constructs the
certificate through the model's existing interface, removing that
added edge.

In a local experiment, moving the shared reconstruction error into
the error module reduced the reconstruction component from eight
modules to three. The measured evidence-module fan-out increased
in four places because the graph counts the error module as an
external dependency. The production increment keeps the certificate
edge correction. The error move remains an experiment while the
component and fan-out requirements are reconciled.

The theory component also imports common CDCL(T) interface data
through the EUF implementation. The direct edges from the real
arithmetic solver and the Boolean driver give a concrete next
boundary to examine.

The [retained evidence repeat](../../../bench-results/solver-review-c/joint/small-array-source-replay/length-evidence-paired-delta.json.gz)
at `c35e0f43a` matches all 884 verdict and replay fields from the
preceding run. All [110 source refutations](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-length-evidence-unsat.jsonl.gz)
verify and reject their changed-query controls. The exact join
preserves all source classifications, trust and export fields.
The eight length evidence tests pass, including retained and fresh
SAT replay, a transplanted subject, and a changed integer binding.
The [raw paired run](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-length-evidence-pairs.jsonl.gz)
records the original outcomes and route attempts.

### Quantified e-graph admission deadline

The [221-input paired release run](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-qinst-admission-pairs.jsonl.gz)
at `eea7510bb` matches all 884 verdict and replay fields against the
earlier source-bound length evidence run. The runner exited one on the
same 15 error blocks. There are no replay failures or late decisions in
either archive. Each arm records 16 deadline overruns. The largest
quantified-family overrun falls from 5.61 to 4.58 ms in this run.
The [paired delta](../../../bench-results/solver-review-c/joint/small-array-source-replay/qinst-admission-paired-delta.json.gz)
includes the timing spread and route changes. The revision includes the
shared CDCL(T) interface extraction, so the timings do not isolate the
admission change.

The [route census](../../../bench-results/solver-review-c/joint/small-array-source-replay/qinst-admission-routes.tsv)
observes 50 labels across 442 attributed trials. Thirty of the 45
registered labels appear, along with 20 additional runtime labels.
Twenty-eight labels make a final decision. The 122
[transition pairs](../../../bench-results/solver-review-c/joint/small-array-source-replay/qinst-admission-transitions.tsv)
match the preceding length-evidence run in both source counts and
occurrence counts. Aggregate parity still permits a change in the order
of attempts on an individual source. The older route census remains
bound to its original revision.

### Parser scan repeat and timing-sensitive gate

The 221-input run at `50aa7cb74` produced one
[invalid ABBA block](../../../bench-results/solver-review-c/joint/small-array-source-replay/parser-scan-unstable-block.jsonl.gz).
On the same input it returned two incomplete outcomes at roughly 3.08
and 3.11 seconds and two source-replayed SAT outcomes at roughly 2.55
and 2.58 seconds. The remaining blocks contain 110 unchecked UNSAT,
72 flat-replayed SAT, six source-replayed SAT, 17 unknowns and 15 errors.
The whole-run validator rejected the archive, so the same-revision UNSAT
join has no accepted solve archive from this run.

The `7077c0b36` pre-push unit sweep passed 1,744 tests and failed the
time-bounded over-cap UF pre-LIA probe. Its result was a decline where
the test expected UNSAT. The same built test passed in isolated repeats.
The next integration attempt caps the test harness at four threads and
retains the existing corpus and evidence gates.

Three [serial reruns](../../../bench-results/solver-review-c/joint/small-array-source-replay/parser-scan-serial-reruns.json.gz)
used the same release binary and three-second budget as the invalid block. All 12 trials returned SAT and passed source
replay, with solve time between 1.85 and 2.14 seconds. The whole-run
failure remains part of the diagnostic record. The serial result
reproduces the witness but leaves the contribution from host contention
and parser changes unisolated.

The module graph ratchet run at `42bb4793c` failed. The largest cycle
contains 97,183 lines against the registered 58,215. Sixteen modules
appear in cycles relative to the old baseline, and the evidence,
reconstruction and SMT-LIB modules exceed their fan-out baselines.
The interface extraction reduced the theory component against its
immediate parent. The older ratchet remains the outstanding target.

### Published checkpoint repeat

The [release sweep at `b9afe7998`](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-cardinality-release-pairs.jsonl.gz)
validated all 221 ABBA blocks. All 884 verdict and replay fields match the
quantified admission sweep. Both runs have zero decision disagreements,
late decisions and replay failures. Total deadline overruns were 16 in
the prior run and 15 in this run. The [paired delta](../../../bench-results/solver-review-c/joint/small-array-source-replay/cardinality-release-paired-delta.json.gz)
retains the per-family timing spread and route changes. Fifteen input
blocks still return errors through the single-result front door.

The separate full-feature unit sweep with the lazy UF deadline follow-up
at `a5ffc1932` passed all 1,746 selected tests. The invocation excluded
321 tests with the reconstruction selector and exercises the tested
native feature set.

The [published-revision route census](../../../bench-results/solver-review-c/joint/small-array-source-replay/cardinality-release-routes.tsv)
again observes 30 of 45 registered names and 20 additional runtime
names. Twenty-eight are final deciders. Its transition table is
byte-identical to the preceding 122-row table. The [repeat feedback
audit](../../../bench-results/solver-review-c/joint/small-array-source-replay/cardinality-release-repeat-feedback.json)
retains 69 stable flat replay subjects and seven source-word replay
subjects. It records one path with a changed attempt sequence and one
with a changed unknown reason. These remain inspected diagnostics, with
zero human preferences and no training approval.

All 110 [UNSAT reports at the published revision](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-cardinality-release-unsat.jsonl.gz)
passed retained and fresh replay and rejected the changed query. Their
evidence kinds, replay dispositions, trust fields and Alethe availability
match the earlier 110-report archive. The same-revision feedback join
reports zero alarms, 19 Alethe exports and eight verified reports with
an uncertified trust step.

### Lowering assumptions in the published evidence join

The eight reports with an uncertified trust step account for nine
uncertified steps. Four ordinary DRAT reports and two store-value
DRAT reports flag bit-blasting. Floating-point lowering is flagged
on one ordinary DRAT report, one BV defined-enumeration report and
one term-level report. One ordinary DRAT report carries both flags.

For the store-value route, `small_array_proof` traces an array equality
to a forced last-write value equality. The report carries checked
array elimination, Tseitin encoding and SAT refutation. Its DRAT proof
does not establish the translation from the value equality to the bit
circuit. The ordinary BV route has a separate Alethe branch whose
checker rederives the bit-blast steps, with a capped attempt before
clausal fallback. Coverage of that branch cannot certify the clausal
reports that used a different path.

The floating-point trust row records the producer's operator and
format classification separately from replay over the lowered
subject. Verification on the lowered subject leaves the rounding
translation assumption in place. Measure bit-blast and floating-point
checking separately before giving these eight reports stronger
assurance in feedback.

The hosted Wasm job on `6dfff83d5` reproduced the lexer/parser clock
mismatch with compiler error E0308 at the call to `read_all_with_depth`.
The build stopped in `axeyum-smtlib`. The corrected local candidate
built the full target and ran the shared suite on both hosts.
[Hosted failure](https://github.com/mjbommar/axeyum/actions/runs/49094522724/job/151018348515)
and [local runtime receipt](../evidence/wasm-2026-12-12/solver-clock-runtime-receipt.json).

The [hosted docs run on `0f45ed483`](https://github.com/mjbommar/axeyum/actions/runs/49095958989)
failed in `scripts.tests.test_lean_u2_native_dependency`. The frozen
execution authority binds earlier bytes of `scripts/mem-run.sh`,
which was changed by `b548367ff` to preserve inherited lower hard
limits. The authority check rejects the drift before the negative
controls reach their targeted checks. The failed run cannot establish
Lean U2 authority for the current runner. Any executed outcome
credited to the current runner requires an execution bound to its
bytes.

The [hosted CI run on the same commit](https://github.com/mjbommar/axeyum/actions/runs/49095959019)
passed the wasm32 multi-theory runtime, the micro benchmark, and the
real Lean kernel and solver-proof cross-check. The overall run still
had failed jobs, including MSRV and L0 trust closure, whose local
repair commits were still awaiting publication at this observation.

A paired offline check at `cfbe2df4f` isolated the runner byte drift.
With the shipped runner, the contract and generated-output check
exited 1. With only the runner replaced by the bytes from
`b548367ff^` in an isolated archive, the contract, five synthetic
controls, generated outputs and all 12 dependency unit tests passed.
The preregistered execution authority carries zero observed outcomes.
This experiment therefore restores verification of the historical
contract. It supplies no execution or parity credit for the current
runner. The next contract repair needs an explicit binding for the
current runner and propagation through the frozen dependent contracts.

The [hosted CI run at `cfbe2df4f`](https://github.com/mjbommar/axeyum/actions/runs/49097312121)
passed both Rust 1.88 and the wasm32 runtime. Trust closure was still
running at this observation.

### Finite-set release comparison

The [interleaved release comparison](../../../bench-results/solver-review-c/joint/small-array-source-replay/finite-set-interleaved-release.jsonl.gz)
compared `b9afe7998` against `fa331cbab`. The two locked release
`route_pairs` binaries had SHA-256
`c35492969da7cac04af67cf19de5227f4806b1fe704b933974527f0275a46182`
and
`29ab582c49fc00478fa76e484b12ef86edf86e227eaccdbbce4144d88345b588`.
All 221 input hashes agree with the archived baseline. Four workers
alternated which build ran first for each input and applied the
same 3 s budget, environment policy and ABBA block validator.
Each build recorded 884 trials. All verdict and replay fields agree.
The two builds each report 72 flat-replayed SAT inputs, seven
source-word replay SAT inputs, 110 UNSAT inputs, 17 unknowns and
15 input errors. PAR-2 was 0.9140 s and 0.9132 s. This run establishes
agreement and gives no evidence of a material performance change.

Nine separate finite-set probes each ran four trials per arm. The
candidate refuted the two-point cardinality overflows and the
five-Boolean-set pigeonhole case. It recovered SAT for the five
let-bound integer sets and retained SAT for both valid controls.
It declined the mixed-sort equalities, wrong member sort, and
coupled cardinality arithmetic. The focused probes are diagnostics
and the candidate comparison predates the width-wrapper checker
repair. It does not establish current proof coverage.

The `44159cfb9` pre-push stopped on the original `card-6` proof
recognizer test. The parser's type-checking zero-union wrappers change
term identity without changing any bits. The checker now strips that
identity when matching popcount sources and subset edges and when
traversing union bounds. The original certificate again has lower
bound five and upper bound four. Relaxing one upper bound removes
the refutation. All three checker tests, all 1,746 selected native
solver unit tests, and all 30 parser verdict tests passed after the
repair.

The release evidence worker built from `b93ad4869` returned
`unsat-set-cardinality` for the original `card-6` input. Retained
and fresh verification both passed, and the changed subject was
rejected. The relaxed upper-bound control returned a replayed SAT
model. The dedicated set-cardinality report contains no uncertified
trust steps. Alethe export is absent for this report.

The [110 release reports on `b93ad4869`](../../../bench-results/solver-review-c/joint/small-array-source-replay/finite-set-repaired-release-unsat.jsonl.gz)
passed all retained, fresh and changed-query controls. The report
kinds and trust steps agree with the previous archive. Nineteen Alethe
exports remain available. The nine uncertified steps in eight reports
remain open.

The hosted L0 trust-closure job at `cfbe2df4f` received a runner
shutdown during setup. The job exited 143 before running
`scripts/check-trust-closure.py`, so that result gives no closure
verdict. [Hosted job](https://github.com/mjbommar/axeyum/actions/runs/49097312121/job/151027189147)

The [repaired-release solve sweep](../../../bench-results/solver-review-c/joint/small-array-source-replay/finite-set-repaired-release-pairs.jsonl.gz)
validated all 221 input blocks. All 884 verdict and replay fields
agree with the published baseline. The worker exited 1 because
its policy counts the 15 expected single-result input errors as
failures. The archive validator accepted all blocks. The
[same-revision feedback join](../../../bench-results/solver-review-c/joint/small-array-source-replay/finite-set-repaired-release-feedback.json.gz)
has zero alarms and zero human preferences, and carries no training
approval.

The local stable trust-closure gate passed on `b93ad4869` with
5,080 declarations, 2,586 kernel facts, 2,524 subjects and zero
guard failures. Eighteen entries remain explicitly unresolved.

### Bit-blast proof coverage on the clausal fallback

The [isolated miter probe](../../../bench-results/solver-review-c/joint/small-array-source-replay/uncertified-bitblast-miter.json.gz)
used a locked release `axeyum-bench` built at `b9f8659ea`.
Its SHA-256 was
`7f04ac20f5d58d29fbff6135a974b0eaf0ff4591bd0ddd07bfeb7ffc61295934`.
It selected the four plain DRAT subjects whose release reports
flag bit-blasting and added a commutative bit-vector sum control.
The original bytes ran on the raw full-query `sat-bv` backend with
rewrites off, a 3 s certification budget, and an isolated worker
with a 6 s hard timeout. All five queries were UNSAT and replayed
their clausal proofs. The miter additionally certified the three
original pure-BV queries and the positive control. All four
certificates rechecked, with per-subject assurance work from
3.5 to 8.7 ms including worker startup. The FP-derived
`abs-unsound2` query remained uncertified. The two reduced array
store-value reports need a probe against their exact lifted BV
obligations and were outside this run.

These results show that the independent-reference miter covers the
three pure-BV gaps. The benchmark worker verifies a fresh build from
the bound input. The current `EndToEndUnsatOutcome::recheck` verifies
its two stored CNF/proof pairs and does not take source assertions.
A report-level route therefore needs to bind both regenerated CNFs
to the active query before awarding a checked bit-blast step. The
archived evidence trust flags remain unchanged.

The end-to-end checker now offers query-bound replay. It rebuilds
the reference miter CNF and the production query CNF using the
same deterministic encoders as the producer, requires both to
match the stored DIMACS, and rechecks both refutations without
a SAT search. Both benchmark execution paths use this check before
reporting certification. The old text-only method remains available
for checking the two clause-level refutations. The mutation control
swaps separately valid miter and query proofs from a different
contradiction and requires rejection of each substitution. The
general solver evidence report has yet to adopt the bound miter.
All five end-to-end checker tests, three worker unit tests, two
process-isolation tests, and strict full-feature solver Clippy passed.

The general plain-BV clausal path now retains the bound miter under
[ADR-8480](../../research/09-decisions/adr-8480-bind-and-attach-bv-miter-evidence.md).
It reuses the query proof and adds the checked bit-blast trust step
only when the separate miter certifies. Both original and fresh
replay bind the two CNFs to the active terms. A changed satisfiable
query is rejected. Equivalent queries that regenerate the same two
CNFs can share a valid certificate. The two store-value reports,
which certify a separately reduced obligation, remain outside
this route.
The workspace all-targets and all-features check, strict solver
Clippy, 84 selected evidence integration tests, 35 evidence unit
tests, five standalone miter tests and both trust-ledger tests
passed. The integration invocation excluded the external Lean
module wrapper, as the native pre-push evidence gate does.

The [release reports at `db2611c9e`](../../../bench-results/solver-review-c/joint/small-array-source-replay/bv-miter-release-unsat.jsonl.gz)
passed all 110 retained, fresh and changed-query controls. The
query-bound miter replaced two plain DRAT reports, for
`bv-term-small-rw-228` and `extract-concat`. Uncertified steps
fell from nine to seven, affecting six reports. Nineteen Alethe
exports remain available. The padded 65-bit multiplication case
still uses plain DRAT under the report policy. The isolated miter
covered it, so report admission and proof coverage must be measured
separately.

The store-value report now retains a miter over the reconstructed
equality of the two final scalar writes. It uses the same bounded
miter attempt, reusing the existing full-query DRAT for that
equality. The consumer re-derives the array implication from the
source conjunct before validating the two BV CNFs. On both original
store-value controls, retained and fresh replay pass, changed
source queries fail, and independently damaging the miter or the
query CNF fails.

The remaining pure-BV subject multiplies two 25-bit values
inside explicitly zero-padded 65-bit words. In the raw release
probe it created 5,900 AIG gates and had only one reachable CNF
clause. The general solver estimate charged the full quadratic
65-bit product and excluded the miter. The evidence-only estimate
now discounts explicit zero padding on both inputs of a small
multiplier, while charging a full-width pass. The production
memory-admission estimate is unchanged. The original padded
multiplication now returns miter evidence in the focused verdict
test, passes retained and fresh replay, and rejects a changed
satisfiable subject. Strict solver Clippy passed.

The remaining bit-blast gap in `abs-unsound2` used a Float carrier
and a bit reinterpretation node. The reference circuit now handles
those IR shapes and independently maps all IEEE NaN encodings to
the canonical carrier. Exhaustive FP8 comparisons against the
evaluator exercise zero, infinity, and multiple NaN payloads and
signs. The original source is checked through the miter with
`BitBlast` certified and `Fpa2Bv` still uncertified. Removing
`fp.abs` makes the source satisfiable and invalidates the
certificate. No source FP arithmetic or rounding assumption is
discharged by this change.

The [release sweep at `87a39d542`](../../../bench-results/solver-review-c/joint/small-array-source-replay/padded-miter-release-unsat.jsonl.gz)
passed all 110 retained, fresh, and changed-query controls. The
three pure-BV reports and both store-value reports now certify
bit-blasting. Four uncertified steps remained across three FP
reports. The Float-carrier change above passed its exhaustive
reference test, original-source evidence test, and strict solver
Clippy. Its full release result is still pending.

The [release reports at `8a19dfac3`](../../../bench-results/solver-review-c/joint/small-array-source-replay/fp-carrier-miter-release-unsat.jsonl.gz)
passed all 110 retained, fresh and changed-query controls. All
bit-blasting steps in that population are now checked. The only
remaining uncertified steps are the three Fpa2Bv steps.

[ADR-8481](../../research/09-decisions/adr-8481-check-negative-absolute-value-at-fp-source.md)
adds an independent source refutation for the original `abs-unsound2`
case. An active negative absolute-value conjunct over a typed Float
leaf is false for finite values, infinities, signed zeros and NaN.
Retained and fresh replay both check that rule. Arena-only replay
reports no faithful subject. The direct source proof bypasses the
FP translation assumption on this case. The original round-to-integral
and exact-cancellation cases still require separate source evidence.
The two focused FP evidence tests, all eight Fpa2Bv trust
tests, workspace all-targets and all-features check, and strict
solver Clippy passed.

The [release replay at `62f0b41f0`](../../../bench-results/solver-review-c/joint/small-array-source-replay/fp-source-abs-release-unsat.jsonl.gz)
passed all 110 retained, fresh and changed-query controls. The
negative absolute-value report now has no translation trust step.
Two Fpa2Bv steps remain in that release population.

[ADR-8482](../../research/09-decisions/adr-8482-check-round-to-integral-idempotence-at-source.md)
adds a source proof of the round-to-integral case. It checks two
well-typed rounding equations and the asserted disequality. The
second rounding mode can differ because the first result is
already integral or a fixed special value. The exact-cancellation
case still needs its own source proof.
The three focused FP evidence tests, the workspace all-targets
and all-features check, and strict solver Clippy passed.

The [release replay at `0c53a52a8`](../../../bench-results/solver-review-c/joint/small-array-source-replay/fp-source-integral-release-unsat.jsonl.gz)
passed all 110 retained, fresh and changed-query controls. The
round-to-integral report now has no FP translation step. One
uncertified step remains in that release, on the exact-cancellation
report.

[ADR-8483](../../research/09-decisions/adr-8483-check-exact-fp-cancellation-at-source.md)
adds a source proof of exact cancellation. For equal finite nonzero
magnitudes with opposite signs, round-toward-negative chooses
negative zero. The checker reads both source bit patterns, matches
their formats and checks finiteness and the rounding mode without
using the FP translation. The original and hexadecimal controls
verify, and changes to the mode, magnitude and infinity status
give satisfiable controls that the checker rejects.
The four focused FP evidence tests, strict solver Clippy, and the
workspace all-targets and all-features check passed.

The [release replay at `3de6a8c26`](../../../bench-results/solver-review-c/joint/small-array-source-replay/fp-source-cancel-release-unsat.jsonl.gz)
verified all 110 retained and fresh UNSAT reports and rejected all
110 changed-query controls. No uncertified trust steps were recorded in
this population. The [same-revision feedback join](../../../bench-results/solver-review-c/joint/small-array-source-replay/fp-source-cancel-release-feedback.json.gz)
records 72 flat-model and seven source-word SAT replays, 17 unknowns,
15 errors, 19 returned Alethe exports, zero join alarms and zero
human preferences. Route credit and training approval remain disabled.

The [paired solve archive](../../../bench-results/solver-review-c/joint/small-array-source-replay/fp-source-cancel-release-pairs.jsonl.gz)
contains 221 four-trial blocks. The [comparison against the repaired
finite-set release](../../../bench-results/solver-review-c/joint/small-array-source-replay/fp-source-cancel-release-paired-delta.json)
records 756 joint decisions with zero disagreements and no late verdicts.
The over-budget trial count went from 13 to 14. These timings are
observations from one run per revision.

The inventory gate passed for 27 crates and 2,358 Rust files. All
7,383 distinct paths in the 37 pinned populations were present. The
[typed input scan](../../../bench-results/solver-review-c/joint/small-array-source-replay/fp-source-cancel-input-summary.json)
emitted 8,618 records, including 8,442 typed inputs and 88 word-only
inputs. It recorded 59 unsupported inputs, 19 term errors, six
resource limits, two syntax errors and two QF_UFLIA worker timeouts.
The timeouts blocked the coverage matrix. The next matrix run needs
complete records for those two inputs.

A second full input scan used five workers with a uniform 60-second
worker cap and the same inventory binary. The scan ran from `75c75597d`,
whose code is identical to `3de6a8c26`. The 8,618 source digests and
all prior typed cells match the 12-second scan. Both QF_UFLIA timeouts
became typed records, bringing the count to 8,444. Scan, summary and
matrix all exited zero. The resulting matrix contains 1,312 observed
logic, command, result-sort and operator cells. These are translated
input observations, with decision and evidence coverage tracked by their
own checks.
[Raw records](../../../bench-results/solver-review-c/joint/small-array-source-replay/typed-inputs-60s.jsonl.gz) ·
[Summary](../../../bench-results/solver-review-c/joint/small-array-source-replay/typed-inputs-60s-summary.json) ·
[Matrix](../../../bench-results/solver-review-c/joint/small-array-source-replay/typed-inputs-60s-matrix.tsv)

Three of the 15 single-result refusals were multi-check scripts. On
the native session CLI, both array scripts returned SAT on both checks
and the BV script returned UNSAT on both checks. The CLI separately
reported unsupported options. These session verdicts are diagnostics
pending per-check model or proof replay.
[Session controls](../../../bench-results/solver-review-c/joint/small-array-source-replay/session-multiple-check-controls.txt)

Per-check replay now covers the three scripts above. The audit kept
the original declaration and assertion order and removed only earlier
plain `check-sat` commands to reach each single-result replay subject.
All four array SAT checks produced models that passed flat replay.
The session-rendered array definitions also made the negation of
each active assertion conjunction UNSAT. Substituting an all-zero
array made each negation SAT. These rendered-model controls use the
Axeyum solver. Both BV checks produced array-axiom certificates that
passed retained and fresh replay and rejected a changed satisfiable
query. The session's portable proof request returned unsupported for
both checks.
[Per-check replay](../../../bench-results/solver-review-c/joint/small-array-source-replay/session-active-check-replay.jsonl.gz) ·
[Rendered model controls](../../../bench-results/solver-review-c/joint/small-array-source-replay/session-rendered-model-controls.jsonl.gz)

The [single-query refusal join](../../../bench-results/solver-review-c/joint/small-array-source-replay/release-single-query-refusals.tsv)
matches the 12 remaining errors by source digest to the typed input
scan. Ten report unsupported input, one a syntax error and one a term
sort error. The sort error is a nested sequence lowered into a
bit-vector where `seq.unit` expects a Boolean element. Moving
`:global-declarations` before `set-logic` on the syntax case removes
its start-mode error and exposes the unsupported `real.pi` identifier.

The [10-second diagnostic](../../../bench-results/solver-review-c/joint/small-array-source-replay/release-unknown-10s.jsonl.gz)
reran all 17 unknown subjects from the 3-second release sweep with
the same binary and source bytes. All 68 trials remained unknown.
Nine subjects report incomplete string or sequence reasoning and
five report incomplete quantifier reasoning. The recurrence case
moved from timeout to incomplete. Three subjects still report
timeout. The arithmetic case retains the pre-SAT admission refusal
in its reason, and the factorial-bound case again spends the budget
before induction. Factorial-bound overshot the 10-second budget by
24–104 ms. This diagnostic covers the unknown subset and supplies
no policy or training credit.

The factorial-bound 10-second trace spends 9.443 seconds in
e-matching before full MBQI and reaches the induction handoff with
an expired deadline. The [3-second reserve comparison](../../../bench-results/solver-review-c/joint/small-array-source-replay/induction-reserve-pairs.jsonl.gz)
uses the same release binary across all 12 induction regression
scripts and three settings of the existing ADR-1970 control.
Each setting has four trials per source. The only verdict change is
factorial-bound, which goes from four unknowns to four induction
UNSATs in each reserve arm. The quarter reserve decides in
2.929–2.974 seconds, and the 1 ms e-matching ceiling in 1.089–1.117
seconds. Gauss remains unknown with full MBQI consuming the time
made available by the reserve. These are development fixtures.

The [evidence controls](../../../bench-results/solver-review-c/joint/small-array-source-replay/induction-reserve-evidence.txt)
classify factorial-bound as uncertified UNSAT in both reserve arms.
On Gauss, both evidence calls return unknown after the 3-second
budget, taking 3.437 and 4.581 seconds. The run leaves the default
reserve policy in place. Factorial-bound needs independently
checkable nonlinear step evidence. Gauss needs deadline attribution
in the evidence path and access to its induction obligations.

[ADR-8484](../../research/09-decisions/adr-8484-replay-positive-products-in-induction-obligations.md)
isolates the factorial-bound blocker and adds certificate replay. The
ground base already verifies with an arithmetic refutation. The
unmodified nonlinear step previously returned uncertified UNSAT; a
weaker induction hypothesis admits a replayed SAT model. The new
checker rebuilds a quantifier-free relaxation with fresh product
values and valid positive-integer implications before checking
the arithmetic refutation. The original factorial source now
passes retained and fresh induction replay, and a changed
recurrence is rejected. The existing parity and swapped-proof
controls still pass.

[ADR-8485](../../research/09-decisions/adr-8485-share-the-evidence-fallback-deadline.md)
closes a timeout reset in the generic evidence path. The arithmetic
DPLL probe and automatic fallback now receive the remaining time on
the evidence deadline. The expired-deadline Gauss control returns
timeout before automatic search and preserves the requested budget
in provenance. All 36 evidence unit tests and strict solver Clippy
pass.

The [release controls](../../../bench-results/solver-review-c/joint/small-array-source-replay/gauss-evidence-deadline-pairs.tsv)
repeat Gauss in before/after/after/before order for each reserve.
All eight results are unknown. Report production takes 3.009–3.017
seconds before and 3.004–3.099 seconds after. The measurements show
cooperative overshoot in the current solver and establish no latency
gain for this fixture. The factorial certificate verifies in retained
and fresh release replay, rejects the changed query, and takes about
10 ms to produce after the deadline fix.

The [110-report replay at `bc5646170`](../../../bench-results/solver-review-c/joint/small-array-source-replay/shared-deadline-release-unsat.jsonl.gz)
passed all retained, fresh and changed-query controls. Every evidence
kind and trust entry matches the pre-deadline archive. Alethe
availability remains 19 returned and 91 absent.

[ADR-8486](../../research/09-decisions/adr-8486-replay-affine-differences-of-induction-products.md)
makes the Gauss step independently checkable. Normalizing the
difference of its consecutive products yields the affine term
`2k + 2`. The arithmetic refutation uses this equality and the
source recurrence. The original query passes retained and fresh
replay, and changing the recurrence increment to `k` is rejected.
The producer uses affine equalities for linked products. Keeping
both these equalities and sign implications took roughly three
seconds in the debug step probe, while using the equalities alone
took about 74 ms in a focused run.

At `1b42da42b`, the [paired solve sweep](../../../bench-results/solver-review-c/joint/small-array-source-replay/gauss-affine-release-pairs.jsonl.gz)
retains all 221 release classifications. The
[paired comparison](../../../bench-results/solver-review-c/joint/small-array-source-replay/gauss-affine-release-paired-delta.json)
has 756 joint decisions, zero disagreements, 14 over-budget trials
on each revision and zero late decisions. The solve command exits
one for the 15 recorded errors, and all 221 blocks pass archive
validation. All 110 prior refutations pass the
[release replay](../../../bench-results/solver-review-c/joint/small-array-source-replay/gauss-affine-release-reports.jsonl.gz)
with unchanged proof kinds, export states and trust records. The
[same-revision join](../../../bench-results/solver-review-c/joint/small-array-source-replay/gauss-affine-release-feedback.json.gz)
records zero alarms, zero uncertified trust steps and zero human
preferences.

A [separate evidence probe](../../../bench-results/solver-review-c/joint/small-array-source-replay/gauss-affine-release-unknown-reports.jsonl.gz)
joins exactly the 17 ordinary unknowns by source digest and full
revision. Fifteen evidence reports are unknown. Gauss and
factorial-bound produce checked UNSAT evidence, with retained and
fresh replay passing and changed queries rejected. A separate
[focused repeat](../../../bench-results/solver-review-c/joint/small-array-source-replay/gauss-affine-release-induction.tsv)
recorded production at 10.7 and 22.9 ms respectively. The ordinary
solve sweep still records unknown on both subjects. Both diagnostics
leave route credit and training approval disabled.

The [large LIA admission comparison](../../../bench-results/solver-review-c/joint/small-array-source-replay/large-lia-admission-abba.jsonl.gz)
reruns `arith_prp-13-24` with the Gauss release binary, alternating
the shipped envelope and a 24,576-CNF-variable envelope. The latter
admits the observed 6,504 atoms and 20,520 CNF variables. All 16
trials remain unknown at the 3-second setting. The widened traces
reach model reconstruction or the arithmetic search timeout.
Process peak RSS was 61,252–61,348 KiB with shipped limits and
63,284–64,288 KiB with widened limits. These are process peaks
over four trials each on one input.

[ADR-8487](../../research/09-decisions/adr-8487-retain-oversized-arithmetic-probe-outcomes.md)
preserves the bounded online probe's unknown reason alongside the
preflight refusal. The old trace's refusal alone could not account
for the seconds spent by the subsequent probe.

The [release trace at `eb67ee71d`](../../../bench-results/solver-review-c/joint/small-array-source-replay/large-lia-probe-outcome-release.jsonl.gz)
preserves both the preflight refusal and the online driver timeout
on the two traced trials. All four ordinary trials remain unknown.

[ADR-8488](../../research/09-decisions/adr-8488-reuse-the-admitted-arithmetic-skeleton.md)
passes the admitted skeleton and its initial theory lemmas directly
to fallback when the online probe declines. The focused phase
control counts one build and one fallback solve. All 55 arithmetic
DPLL unit tests passed. Retaining the skeleton during the online
probe can raise its peak memory; a paired release measurement
remains open.

The [skeleton reuse release sweep](../../../bench-results/solver-review-c/joint/small-array-source-replay/arith-reuse-release-pairs.jsonl.gz)
at `725bf3932` retains all 221 ordinary classifications. The
[paired comparison](../../../bench-results/solver-review-c/joint/small-array-source-replay/arith-reuse-release-paired-delta.json)
records 756 joint decisions with zero disagreements. Over-budget
trials went from 14 to 16, with zero late decisions in either run.
The median observed untraced decision delta was −72 ns. The sweep
establishes neither a latency gain nor route credit.

The [widened arithmetic repeat](../../../bench-results/solver-review-c/joint/small-array-source-replay/arith-reuse-widened-abba.jsonl.gz)
compares `eb67ee71d` and `725bf3932` with the same admission setting
in before/after/after/before order. The large LIA case stays unknown
in all 16 trials. Peak RSS moves from 61,020–61,412 KiB to
75,016–75,952 KiB per process. The one-build result therefore
comes with higher measured peak memory on this workload. This is
a single-case measurement with a widened experimental envelope.

The [Wasm receipt](../../../bench-results/solver-review-c/joint/small-array-source-replay/arith-reuse-wasm-runtime.json)
binds the exact `725bf3932` stable debug build and runtime outputs.
Node and Chromium Headless each passed 30,408 runtime checks, and
Chromium passed 430 playground checks against a local bundle. Node
and browser bindings produced the same Wasm payload digest.

The [arithmetic reuse evidence replay](../../../bench-results/solver-review-c/joint/small-array-source-replay/arith-reuse-release-unsat.jsonl.gz)
at `6bd3a4799` covers the 110 UNSAT subjects selected by the
`725bf3932` solve sweep. The intervening commit changes plan
and benchmark evidence artifacts only; solver and harness code
are identical. All 110 retained and fresh reports verified and the
changed queries were rejected. The evidence kinds, trust records
and Alethe availability match the Gauss checkpoint, including 19
returned exports and 91 absent ones. The strict same-revision
feedback join remains tied to the solve binary's actual revision.

The [shipped-limit comparison](../../../bench-results/solver-review-c/joint/small-array-source-replay/arith-reuse-qf-lia-historical-pairs.jsonl.gz)
covers all 27 inputs on the existing historical QF_LIA loss list.
Both revisions reached the 30-second worker watchdog before
emitting any trial on RC-09, RC-11 and RC-15. All 96 corresponding
verdict slots agree on the other 24 pairs, including 12 SAT and
84 unknown trials per arm. Peak RSS rises in 20 complete pairs,
with a median increase of 8.7% and a range of −2.2% to +23.9%.
The median process-time change is +0.02 seconds across those
pairs. The first collector stopped after misreading an abnormal
GNU time record; the resumed run preserved the seven completed
pairs and reran the remaining 20 with explicit watchdog records.

[ADR-8489](../../research/09-decisions/adr-8489-dont-retain-the-arithmetic-skeleton-during-online-search.md)
restores the earlier admission-state lifetime based on the
observed memory cost and lack of a demonstrated latency gain.
The [watchdog phase traces](../../../bench-results/solver-review-c/joint/small-array-source-replay/arith-qf-lia-watchdog-phases.jsonl.gz)
locate RC-09 and RC-11 inside integer-box bound proving and
RC-15 inside Diophantine elimination. These are partial snapshots.
They identify phases to make deadline-aware.

[ADR-8490](../../research/09-decisions/adr-8490-bound-integer-box-and-diophantine-work.md)
threads the current deadline into integer-box bound proof discovery and
Diophantine row reduction. The verdict-only path omits the dense
provenance vectors, which remain available to the certificate producer.
Expired controls decline even on inputs with a contradiction. The
untimed controls still refute them. The release rerun of RC-09,
RC-11 and RC-15 is pending.

The [arithmetic precheck release controls](../../../bench-results/solver-review-c/joint/small-array-source-replay/arithmetic-precheck-deadline-controls.jsonl.gz)
at `8ddff37ac` return explicit integer-box timeouts on RC-09 and
RC-11. RC-15 reaches the integer simplex after Diophantine
elimination and still hits the internal watchdog. The
[110-report evidence replay](../../../bench-results/solver-review-c/joint/small-array-source-replay/arithmetic-precheck-deadline-unsat.jsonl.gz)
matches prior evidence kinds, trust entries, Alethe availability and
all retained, fresh and changed-query outcomes.

[ADR-8491](../../research/09-decisions/adr-8491-honor-the-lia-deadline-inside-simplex.md)
passes the deadline into each branch-and-bound simplex call. Tableau
creation, pivoting, row updates and model extraction can now stop
inside one node. The expired inner-call regression and existing
Gomory and relaxation-core controls pass. RC-15 needs a release rerun.

At `52d23ae05`, the [221-input solve sweep](../../../bench-results/solver-review-c/joint/small-array-source-replay/lia-simplex-deadline-release-pairs.jsonl.gz)
preserves classifications with zero disagreements over 756 joint
decisions. The [paired comparison](../../../bench-results/solver-review-c/joint/small-array-source-replay/lia-simplex-deadline-release-delta.json)
records 16 then 15 over-budget trials and no late decisions. All
110 previous subjects pass the
[evidence replay](../../../bench-results/solver-review-c/joint/small-array-source-replay/lia-simplex-deadline-release-unsat.jsonl.gz).

The [RC release controls](../../../bench-results/solver-review-c/joint/small-array-source-replay/lia-simplex-deadline-rc-controls.jsonl.gz)
show RC-11 returning the integer-box timeout and RC-15 returning a
branch-and-bound timeout. RC-09 still hits the watchdog in the
main run and all three repeats. A debugger sample locates the
post-timeout work in integer algebraic refutation.
[ADR-8492](../../research/09-decisions/adr-8492-budget-integer-polynomial-identity-refutation.md)
bounds the fallback and moves its no-target check ahead of the pair
scan. An early capped nonlinear probe preserves the identity
refutation that main dispatch used to starve. All five
integer-algebraic integration controls pass.

The [final RC release controls](../../../bench-results/solver-review-c/joint/small-array-source-replay/integer-algebraic-deadline-rc-controls.jsonl.gz)
at `a0e4bc884` return solver timeouts in all six trials, with
process wall times of 3.03–3.13 seconds under the 3-second setting.
RC-09 and RC-11 stop in integer-box bound proving. RC-15 stops in
branch-and-bound. None of these six runs required a watchdog exit.

The [pinned proof diagnostic membership](../../../bench-results/solver-review-c/joint/small-array-source-replay/pinned-proof-diagnostic-membership.json)
freezes 66 byte-distinct inputs from 34 of the 37 existing lists.
It selects up to two per list by source digest among typed,
single-check inputs no larger than 128 KiB and nominated UNSAT
by corpus metadata. It excludes release regression digests.
The FP, FP-fullspan and QF_SLIA lists contribute no subjects under
these filters. Nomination is separate from a checked Axeyum verdict,
and the pinned lists are established development populations.

Run `python3 scripts/solver-review-pinned-proofs.py` with the
membership file as its argument. The locked release worker retains
production and check times, fresh and changed-query outcomes,
worker status and trust steps. The probe supplies no route credit,
human preferences or training approval.

The [same-revision release join at `876607ead`](../../../bench-results/solver-review-c/joint/small-array-source-replay/algebraic-deadline-release-feedback.json.gz)
records all 221 ordinary classifications and all 110 checked prior
UNSAT reports, with zero alarms and zero uncertified trust steps.
The [matched solve comparison](../../../bench-results/solver-review-c/joint/small-array-source-replay/algebraic-deadline-release-delta.json)
has zero disagreements over 756 joint decisions and 15 versus 16
over-budget trials.

The [66-input pinned proof audit](../../../bench-results/solver-review-c/joint/small-array-source-replay/pinned-proof-diagnostic-reports.jsonl.gz)
records 20 checked refutations with no uncertified steps, six checked
refutations with uncertified steps, 20 uncertified UNSAT reports and
17 unknowns. Two workers errored and one timed out. The
[population summary](../../../bench-results/solver-review-c/joint/small-array-source-replay/pinned-proof-diagnostic-summary.json)
retains all outcomes and grants no route or training credit.
The two errors were an internal integer-BV symbol collision on
AUFLIRA and an unsupported quantified BV lowering. The
[QF_RDL stack](../../../bench-results/solver-review-c/joint/small-array-source-replay/pinned-proof-rdl-stack.log.gz)
places the watchdog in combined model replay.

[ADR-8493](../../research/09-decisions/adr-8493-isolate-integer-blast-bindings-and-share-model-replay.md)
avoids reusing occupied integer-blast helpers and shares the fixed
projected assignment's memo across original assertions. The baseline
release rerun clears the AUFLIRA error. The RDL input still exceeds
a 20-second watchdog.

[ADR-8494](../../research/09-decisions/adr-8494-bound-lra-certificate-refinement-and-decline-unsupported-quantifier-probes.md)
carries the original deadline through LRA proof refinement and gives the
optional quantified certificate search a scoped unsupported fallback.
The [matched release controls](../../../bench-results/solver-review-c/joint/small-array-source-replay/pinned-proof-targeted-release-controls.json)
report uncertified UNSAT for the quantified BV and AUFLIRA inputs in
25 and 59 ms, respectively. The RDL input returns unknown in 3.01 seconds
of wall time under the 3-second report budget. These controls produce
no additional certified refutations or human preference labels.

The [full repeat at `be247d848`](../../../bench-results/solver-review-c/joint/small-array-source-replay/pinned-proof-deadline-reports.jsonl.gz)
checks the same 66 source digests. All 26 verified refutations and
their trust records match. The new total is 20 checked without
uncertified steps, six checked with uncertified steps, 21 uncertified
UNSAT and 19 unknown. All workers returned and the audit has zero
alarms. One additional UF input,
`x2015_09_10_17_05_03_974_2039882.smt_in.smt2`, moved from
uncertified UNSAT to unknown at the 3-second budget. The repeat
assigns zero preferences and grants no training approval.

The [221-input release join at `42694bc7a`](../../../bench-results/solver-review-c/joint/small-array-source-replay/lra-evidence-deadline-release-feedback.json.gz)
matches the previous classifications, certificate kinds, trust records
and Alethe availability for every regression input. All 110 UNSAT
subjects pass retained and fresh replay and reject the changed source.
The 15 input errors and 17 unknowns keep their previous classifications.
The diagnostic exits 1 for the pre-existing input errors and the join
reports zero alarms and zero preferences.

The [paired delta](../../../bench-results/solver-review-c/joint/small-array-source-replay/lra-evidence-deadline-release-delta.json)
compares 884 trials with zero disagreements over 756 joint decisions.
Both releases have 16 over-budget trials. Maximum solve overrun falls
from 17.4 to 14.6 ms in these runs. Mean PAR-2 is 0.911 versus
0.909 seconds. These are descriptive measurements on the fixed
development set. The raw [solve trials](../../../bench-results/solver-review-c/joint/small-array-source-replay/lra-evidence-deadline-release-pairs.jsonl.gz)
and [certificate trials](../../../bench-results/solver-review-c/joint/small-array-source-replay/lra-evidence-deadline-release-unsat.jsonl.gz)
retain exact source and binary digests.

Deadline robustness, BV/FP budgeted evidence and original-query witness
pairing passed 22 tests in a full-feature run. Name the first two suites
in the integration gate. Witness pairing already ran there. This brings
the census to 85 gated solver suites out of 358, with 272 unreviewed.
The joint push's unit sweep also found two new integer-probe registry
rows out of lexicographic order. Reorder the rows without changing
their values or solver behavior.

[ADR-8495](../../research/09-decisions/adr-8495-skip-quantifier-instance-search-with-unbound-ground-assertions.md)
identifies a proof search that cannot bind its initial ground premises
to the source. The UF case above decides UNSAT in four ordinary calls
at `42694bc7a`, with two traces selecting `q:mbqi-quick`. Six reports
on that build return uncertified UNSAT near the budget. A traced report
shows a fresh e-matching pass after the decision. On the candidate,
the source-anchor check declines that proof pass before matching.

The [12-run ABBA control](../../../bench-results/solver-review-c/joint/small-array-source-replay/quant-portable-probe-paired.json)
compares the candidate binary with `d84109d96`. Median report production
is 2.978 seconds before and 2.300 after, and median peak RSS is about
374 MiB in both arms. All six baseline reports are uncertified UNSAT.
Five candidate reports are uncertified UNSAT and one is unknown at
3.029 seconds. The new condition runs only after the initial decision
and cannot turn an UNSAT result into unknown. Treat the outcome
variation as unresolved. These runs provide no training preference.

At `19c3e761f`, all [110 release UNSAT reports](../../../bench-results/solver-review-c/joint/small-array-source-replay/quant-portable-release-unsat.jsonl.gz)
pass retained, fresh and changed-source checks. Their proof kinds,
trust records and Alethe availability match the previous release.
The [66 pinned reports](../../../bench-results/solver-review-c/joint/small-array-source-replay/quant-portable-pinned-reports.jsonl.gz)
preserve all 26 checked refutations and their recorded trust. The
remaining 40 reports include 22 uncertified UNSAT and 18 unknown,
with zero worker alarms. The pinned UF case returns uncertified UNSAT.
Four other uncertified reports gain dispatch trust annotations. Two
have a checked propositional step and two have an uncertified
theory-dependent step. Their source classification is still
uncertified UNSAT.

[ADR-8496](../../research/09-decisions/adr-8496-bind-fallback-trust-and-timing-to-the-evidence-dispatch.md)
takes artifact ownership at dispatch return. A diagnostic build that
captured the slot but still graded every Boolean stream took 12.74
seconds on `sc-7.base.cvc.smt2` under a 3-second report budget.
The recorded trust step remained uncertified because it depended
on theory lemmas. The production change avoids that redundant
check and budgets lemma-free grading. Report records now identify
the evidence producer and retain typed solver unknowns separately
from worker timeout status, with fresh and changed-source replay
times. Fresh evidence coverage and latency checks follow on the
exact instrumented revision.

The [instrumented pinned sweep](../../../bench-results/solver-review-c/joint/small-array-source-replay/evidence-attribution-pinned.jsonl.gz)
at `1850be60f` preserves 26 checked refutations. It records 21
uncertified UNSAT reports, 15 solver timeouts and four incomplete
results, with all workers returning. The UF case again varies near
the budget. Two uncertified reports gain checked propositional trust
annotations. The [110 release reports](../../../bench-results/solver-review-c/joint/small-array-source-replay/evidence-attribution-release-unsat.jsonl.gz)
preserve replay, proof kinds and trust records with no production
overruns. The pinned run has 13 production overruns.

Two larger overruns stop before automatic solve. The [stack samples](../../../bench-results/solver-review-c/joint/small-array-source-replay/presolve-deadline-stacks.log.gz)
identify local BV/UF symbol scans and the closed-universal
counterexample probe. [ADR-8497](../../research/09-decisions/adr-8497-share-evidence-deadlines-in-two-pre-solve-probes.md)
reuses each premise's symbol set and gives both probes the report
deadline. In the [targeted release repeat](../../../bench-results/solver-review-c/joint/small-array-source-replay/presolve-deadline-targeted.json),
the BV/UF input moves from unknown at 6.632 seconds to uncertified
UNSAT at 0.319 seconds. The closed-universal input remains unknown and
returns in 3.008 seconds versus 9.047. No source proof or training
label is claimed for these two outcomes.

The [full pinned repeat at `92c5f0714`](../../../bench-results/solver-review-c/joint/small-array-source-replay/presolve-deadline-pinned-reports.jsonl.gz)
preserves all 26 checked refutations and their trust. It returns
23 uncertified UNSAT, 13 solver timeouts and four incomplete results.
All 66 workers return. Two formerly unknown reports are uncertified
UNSAT, including the BV/UF input and the timing-sensitive UF input
above. Maximum pinned production time is 3.165 seconds versus 9.047
at the preceding checkpoint. The [110 release reports](../../../bench-results/solver-review-c/joint/small-array-source-replay/presolve-deadline-release-unsat.jsonl.gz)
preserve all certificate kinds, trust records, Alethe availability and
replay controls.

The archive validator recognizes the original report fields and the
complete instrumented format. It rejects a mixed sweep, partial
telemetry, contradictory unknown reasons and negative durations.
The historical 221-input join still verifies all 110 UNSAT replays
and reports zero alarms and zero preferences.

Promote the string replace/membership and nonlinear integer deadline
suites into the named integration gate after all three tests pass.
The string control rejects UNSAT using a concrete satisfying input
string. The integer control binds the tracked original by exact path
and requires a timely return without an incompatible verdict. The
named census now covers 87 of 358 suite targets, with 270 listed as
unreviewed.

The [same-revision join at `c8fe6833f`](../../../bench-results/solver-review-c/joint/small-array-source-replay/presolve-final-release-feedback.json.gz)
matches all 221 classification, certificate, trust and alarm records.
The [paired delta](../../../bench-results/solver-review-c/joint/small-array-source-replay/presolve-final-release-delta.json)
finds zero disagreements over 756 joint decisions. Solve budget
overruns are 16 versus 15, with maxima of 14.6 and 20.6 ms.
The join records 110 checked source refutations, 19 Alethe exports,
zero alarms and zero human preferences. The raw
[solve trials](../../../bench-results/solver-review-c/joint/small-array-source-replay/presolve-final-release-pairs.jsonl.gz)
and [evidence trials](../../../bench-results/solver-review-c/joint/small-array-source-replay/presolve-final-release-unsat.jsonl.gz)
bind the same inputs and revision.

The feedback join records timing for the report worker and the
separate Alethe export worker. All 110 instrumented reports reconcile
with the worker wall clock. The legacy cohort has zero instrumented
reports and carries no residual estimate. The maximum fresh replay
is 213 ms. The largest reported Alethe worker cost is 3.197 seconds,
ending with no export for `bv-term-small-rw-228`. The corresponding
source report still has a checked refutation. Stage timing and
export availability supply neither route credit nor training approval.

The [BV export stack](../../../bench-results/solver-review-c/joint/small-array-source-replay/lrat-export-stack.log.gz)
locates the slow worker in LRAT unit-propagation hint reconstruction.
[ADR-8498](../../research/09-decisions/adr-8498-poll-the-lrat-deadline-within-clause-scans.md)
adds deadline polls inside RUP and RAT scans. An interrupted
addition now ends elaboration without output. All 26 LRAT tests
pass. The [targeted repeat](../../../bench-results/solver-review-c/joint/small-array-source-replay/lrat-export-deadline-targeted.json)
still finds no export, at 3.18–3.21 seconds versus 3.18–3.22 before.
This establishes an interruption point but shows no material
end-to-end speedup on this input.

At ed6b65988, all [110 release evidence reports](../../../bench-results/solver-review-c/joint/small-array-source-replay/lrat-deadline-release-unsat.jsonl.gz)
retain their replay, certificate, trust and Alethe availability.

The [export debugger controls](../../../bench-results/solver-review-c/joint/small-array-source-replay/export-deadline-emitter-stacks.log.gz)
show the BV input reaching the array/EUF emitter in the previous
build and exiting without reaching that emitter after the
[export deadline change](../../research/09-decisions/adr-8499-share-the-smtlib-proof-export-deadline.md).
The [eight matched export probes](../../../bench-results/solver-review-c/joint/small-array-source-replay/proof-export-stage-deadline-targeted.json)
return absent in both arms. Wall time is 3.19–3.22 seconds before and
3.18–3.20 after. The stage admission change removes the late attempt.
The main residual cost remains unresolved.

The [110 release reports at d264a9172](../../../bench-results/solver-review-c/joint/small-array-source-replay/proof-export-deadline-release-unsat.jsonl.gz)
match the earlier replay, certificate, trust and Alethe availability
records. All seven SMT-LIB proof tests pass, including an expired
request on a source that normally returns a checkable proof.

A stable Wasm check then found six clock-type errors across dispatch
trust grading, the local BV/UF certificate and closed-universal
evidence. Each now uses the same platform clock as its caller. The
stable Wasm compile check passes. The pending native-only publication
was stopped before the remote update so the corrected descendant can
ship with the review evidence.

The [Wasm repair receipt](../../../bench-results/solver-review-c/joint/small-array-source-replay/wasm-clock-repair-runtime.json)
binds the release build at 66407cdde. Node and Chromium each pass
30,408 runtime checks, and the local Chromium playground passes
430 checks. The Node and web bindings carry byte-identical Wasm.

A Node session on the measured BV proof input hits a 12-second
watchdog with a 3-second solver setting. [ADR-8500](../../research/09-decisions/adr-8500-apply-the-session-timeout-to-get-proof.md)
routes the session proof operation through the shared Alethe sequence
with the effective session timeout. The typed zero-timeout control
preserves UNSAT and permits a later proof request with more time.
Seven session and seven standalone proof tests pass.

The [session proof runtime receipt](../../../bench-results/solver-review-c/joint/small-array-source-replay/wasm-session-proof-deadline-runtime.json)
compares the same request bytes. The earlier build is killed by
the 12-second watchdog. At d1b7accb4 the request completes in 3.24
seconds of process wall time, retaining UNSAT and returning a typed
unsupported proof response with a timeout detail. Peak RSS over the
observed worker lifetimes is 816,800 versus 484,200 KiB.

The expanded suite runs 30,411 checks in both Node and Chromium.
Its new controls require the original UNSAT, an expired proof request
and an identical checked proof on retry. The local playground passes
430 checks and both runtimes use the same release Wasm payload.
