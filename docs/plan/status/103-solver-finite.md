# Lane: solver-finite — search, encodings and ground theories

<!-- plan-section: lane-status -->

The cold integer LP probe now carries the online theory deadline into its collector and simplex. Four relaxation controls and 31 online LIA tests pass. All 16 paired deadline outcomes remain unknown. The largest arith_prp excess is 14.14 ms before and 11.52 ms after. Node and Chromium each pass 32,937 Wasm checks.

The cold LIA equality fallback reuses cached strict branches in its owned arena. Both directions still require independent LP refutation before equality propagation. All 31 online LIA and 11 counter tests pass. The 11-input release regression slice preserves verdicts and replays all six SAT models. The largest observed arith_prp excess falls from 15.52 to 11.66 ms. Node and Chromium each pass 32,937 checks. The cold LP collector and simplex still need the inherited deadline.

Native CDCL(T) polls the deadline at theory callback boundaries and within long theory assertion batches. The focused controls verify an expired solve invokes no theory callbacks and an incremental retry can still decide. All 77 native SAT tests and 32,937 runtime checks each in Node and Chromium pass. The four-input release repeat keeps all 16 unknown outcomes. Largest arith_prp caller-wall excess is 14.07 ms before and 19.06 ms after.

The oversized LIA probe uses its active deadline for difference-shape admission. Shape classification no longer adds the model's internal zero symbol. The optional pre-SAT rescue inherits the same deadline. The prior release wheel returns unknown slightly beyond the 3 s caller budget on arith_prp. All 54 difference-logic and 54 arithmetic DPLL unit tests pass. The four-input release repeat preserves all 16 unknown outcomes. The largest arith_prp excess remains about 13 ms.

**Solver review A (`WIP`, solver-finite, 2026-12-12).** The [lane record](../notes/solver-review-a.md) compares direct, eager, lazy, automatic and incremental finite solving. The 50-input fixed matrix now admits the ten original `bvite` files and rechecks their DRAT proofs. Verdicts, DAG sizes and CNF sizes match the former translated matrix. Earlier controls covered DIMACS overflow, structural-key collisions, zero-conflict fallback, checked optimization rays, offline covers and interpolation vocabulary. All 5,184 linear arithmetic calls agreed with independent expectations in the recorded run. Remaining work includes full ground-engine records, broader finite and arithmetic workloads, CAS, distributed search and source derivations for Horn refutations.

The dispatcher reuses its lifted feature scan to avoid a redundant difference-logic walk on queries with no numeric term. The direct entry counter is the focused check. The first 221-input parity sweep matched all solve categories and replay dispositions. A follow-up defers allocating the difference-logic zero symbol until admission succeeds. All 53 focused difference-logic tests and both decision/evidence integration tests passed at the deferred-allocation revision.

A checked modular distributivity identity resolves the three original multiplication timeouts. All 101 prior UNSAT replays and all 221 solve categories match the pinned baseline.

Linear-arithmetic admission, the online probe and legacy search now share one caller deadline. An expired admission returns a structured timeout before search, and the same query decides without a time limit. All 53 arithmetic DPLL unit tests pass.

The 221-input admission replay run preserves all 884 paired verdict and model replay fields. The largest arithmetic overshoot falls from 44.55 to 12.35 ms. Total over-budget trials increase from 12 to 13.

Online integer CDCL(T) now charges atom collection, Boolean encoding and theory initialization to the same deadline as search. A zero-budget control times out during collection and the untimed control returns a replayed model.

The exact online LIA sweep preserves all 884 trial verdicts and replay fields. Across the full diagnostic set, deadline overruns rise from 13 to 16 trials. All 102 targeted tests and full-feature library Clippy pass.

Incremental arithmetic now classifies clock expiry as timeout at SAT-round entry. The expired control starts zero rounds.

The shared CDCL(T) interface extraction passes nine focused unit tests and full-feature library Clippy. The [production module scan](../../../bench-results/solver-review-c/joint/small-array-source-replay/cdclt-interface-graph.json) reduces the largest strongly connected component from 43 modules and 141,526 lines to 31 modules and 97,137 lines. The repository graph ratchet still reports inherited debt above its 58,215-line baseline.

The over-cap UF pre-LIA unit control now checks route selection and the refutation without a wall clock. The separate budget-inversion control still verifies the timed slice. Both pass on the same full-feature test build.

Lazy UF refinement now checks its inherited deadline before abstraction, pre-seeding and refinement, and samples it during the congruence-pair scan. Unsupported arithmetic attempts recalculate the remaining budget before falling back. The expired-deadline control and strict library Clippy passed. Individual abstraction and replay calls can still overrun their surrounding checks.

<!-- plan-section: landed-changes -->
| 2026-12-13 | Lazy UF refinement deadline | Share one deadline across preparation checkpoints, pair scanning and arithmetic fallbacks. |
| 2026-12-13 | Over-cap UF probe control | Verify dispatch and refutation independently of scheduler contention. |
| 2026-12-13 | Shared CDCL(T) interface | Move the common protocol out of EUF and measure the resulting dependency cycle. |
| 2026-12-12 | Nested array scaling | Measure insertion and typed admission through depth 16,384 and verify the shared solver feature scan. |
| 2026-12-12 | Nested array sort admission | Cache component validity and reject malformed nested IDs through declarations and UF signatures. |
| 2026-12-12 | SMT-LIB float reinterpretation | Reuse checked IR validation at the textual cast entry point and run the parser integration suite. |
| 2026-12-12 | Floating-point format admission | Reject malformed IR sort widths consistently across builders and validate valid boundary formats. |

| 2026-12-12 | `3fbdfbbb9`, `c304e8f42`, `6811b822b`, `beacdcd42` | Reject overflowing DIMACS numbers, compare native BV routes with source controls, preserve symbol namespaces in query keys and honor caller limits across XOR fallback. |
| 2026-12-12 | `5c6f9ee1d`, `53a6a0c5c`, `17d0f8061`, `d353b1c94` | Check objective rays and remaining budgets, cardinality sorts and MaxSAT witnesses. Require original Horn clauses for multi-predicate refutations. |
| 2026-12-12 | `49b88464b`, `10da56954`, `837a50d60` | Check interpolant syntax, scan shared sort components once and replay offline cover proofs even for rows marked passed. |
| 2026-12-12 | `4da8fc5a6` | Compare four native linear arithmetic paths over 1,296 formulas and retain 496 ground regression outcomes. |
