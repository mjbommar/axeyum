# Solver review A — finite search and ground theories

This is the lane A record assigned by the [lane guide](solver-review-lanes.md).
The [checklist](solver-review-checklist.md) remains open. Results below use
the native Rust solver on Linux with `full`, default policies unless specified,
no external oracle, no randomized case selection and no policy training.
The subject for the overflow reproduction is `7f8d031b8`, the fix is
`3fbdfbbb9`, and the harness is `c304e8f42` and the measured revision is `6811b822b`. Paths below are relative to
`crates/axeyum-<crate>/src` unless marked otherwise.

## What is being compared

The [driver](../../../crates/axeyum-solver/tests/finite_review.rs) parses each
file once. Every source contains one check, no scopes and no assumptions.
Each row uses the ordered assertion vector. The driver holds the input arena
fixed for external replay. The unmodified DIMACS baseline comes from
`bv::lower_terms` and `cnf::tseitin_encode` before solver preprocessing.
`solve_with_drat_proof_counted` runs with the default conflict ceiling and
a two second search deadline. A model must satisfy the CNF, lift via the
AIG and evaluate every original root to true. A refutation must pass
`UnsatProof::recheck_for_bool_terms` on the original roots and fail against
the empty query. This compares regenerated DIMACS bytes and checks DRAT.
Different terms with identical encodings can share that check. Keep the
source hash alongside the proof. No kernel reconstruction is claimed.

Run from the lane root with `python3 scripts/solver-review-finite.py`.
The [collector](../../../scripts/solver-review-finite.py) checks the 50
QF_BV paths against the 221-path regression sweep. The ten unsupported
sources all use the cvc5 extension `bvite`. For B, the original result on
these is `Unsupported("operator \`bvite\`")`. The separate test translation
uses `(ite (= guard #b1) t e)` for the seven observed guard spellings.
It retains exact translated bytes and a second digest. All translated
miters should be UNSAT. Treat each as a related development case. No
source support, replay credit or training preference follows from the
translation. The other 40 inputs go straight through the parser.

For C, [manifest](../../../bench-results/solver-review-20261212/a/bv.json)
and [raw records](../../../bench-results/solver-review-20261212/a/bv.tsv.gz)
join by CASE path. Within each case the rows are ordered. Durations are
nanoseconds except fields explicitly marked otherwise.

| Row | Fields after tag |
|---|---|
| CASE | path, arena term count, distinct reachable nodes, saturated expanded occurrences |
| DERIVED | refused operator, escaped translation |
| RAW | SAT flag, variables, clauses, watch visits, decisions, propagations, conflicts analyzed, restarts, reductions, construction, search, lift including CNF check, verification including evidence formatting |
| REUSE | retain trail, pass index, search time, reused trail length, learned count, last conflicts, cumulative native counters |
| MAP | term bits, symbol inputs, variable bindings, root bindings, DIMACS, CNF truth vector in variable order or DRAT text. Retained for the five local fixtures. |
| RUN | mode, result, time, external replay or verdict comparison time, additional scratch terms, mode detail |

The eight one-shot calls run forward, reverse, reverse, forward with a
fresh scratch clone outside each timer. Each block then builds a fresh
incremental instance and checks it twice. Cold and warm timers exclude
assertion and CNF setup. Stats are cumulative within that pair. Reuse
experiments use the identical RAW formula in a separate native instance.
The counted run measures a separate search. Its counters cannot be
attributed to automatic or lazy runs. The two second configuration applies
per solver call. Replay and the direct construction have no separate
deadline. Missing results, unknowns, errors and mismatches abort publication.
A deadline is cooperative. Reported RSS covers the whole test process.
Expanded tree size is a structural measure, independent of actual visits.

## Implementation records

Each row inherits the revision, limits, replay and controls above. The
abridged crate names in the first column identify the implementation and
the calling mode. Records describe the exercised domain only.

| Identity and caller | Contract | Algorithm and representation | Control flow | Evidence | Tests and measurements | Decision |
|---|---|---|---|---|---|---|
| cnf/lib.rs `parse_dimacs`, direct | Single p cnf line, unsigned counts, signed decimal literals, 0 terminator | Scan lines then tokens, retain current clause across lines, O(bytes + literals) work. Comments beginning with c after trim are skipped. | Reject a missing or duplicate header, invalid index, unterminated clause and count mismatch. No variable vector allocated on parse. | Round trip preserves order and empty clauses. Comments and symbol names do not survive. | `parser_rejects_malformed_dimacs`, `dimacs_preserves_empty_formula_empty_clause_and_multiline_clauses` | Retain parsing independently of memory admission. Huge representable counts still require a caller budget before dense solving. |
| cnf/lib.rs `CnfVar::new` → `to_dimacs`, also Tseitin | Zero-based index plus one must fit u32 | Constant-time conversion, decimal buffer initially estimated at seven bytes per literal plus overhead. Wide decimal tokens can grow the buffer. | Parser checks last declared variable even with zero clauses. Encoder now propagates the same fallible constructor. | Old debug panic on `p cnf 4294967296 1\n4294967296 0\n` at lib.rs:198. Wrapping to zero would create a terminator. | `dimacs_variable_numbers_never_wrap_to_clause_terminators` round trips both signs at 4294967295 and checks the next index, empty oversized header and i64 minimum | High severity serialization defect at the boundary. Fixed at the constructor. No claim of a solver verdict on that enormous universe. |
| query/planning.rs `plan_full` via SatBvBackend::check_query | Ordered assertions and active assumptions, roles retained | Clone planned entries, role-separated structural fingerprints, iterative memo per root. Shared descendants revisited across roots. | QueryBuilder checks Bool. Full plan retains both vectors and identical keys. | replay_original evaluates each original term and returns first role-specific failure. | `a_slice_model_must_still_satisfy_dropped_assumptions` starts with this full model | Keep roles. Measure repeated fingerprint cost before changing memo scope. |
| query `slice_for_targets`, direct | Keep ground terms and terms intersecting target support | Iterative BTreeSet walk per root, direct intersection only. No transitive closure. | Empty targets or empty target support restore full plan. | A sliced SAT model needs all dropped terms replayed. Subset UNSAT transfers by monotonicity. | Damaged other binding passes the selected root and fails the original assumption ID | Retain replay gate. Treat keys as lookup hints. |
| query `slice_exact_targets`, direct | Filter by requested term identities | BTreeSet membership, preserve input order and dropped entries | Empty list restores full plan | Same original replay requirement | Same damaged binding control independently applied | Keep separate from support slicing. |
| aig/lib.rs `Aig::and` via bv | Ordered DAG with complemented literals | Simplify constants and complements, sort the pair, try absorption, then structural table. Expected constant table work per request. | Existing pair reuses node. New node follows both children. | Evaluate lowered roots against independent IR evaluation | `scalar_cross_layer`, direct construction counters | Retain sharing. Balancing on adversarial cones remains open. |
| cnf/lib.rs `TseitinEncoder::encode_with_origins` via RAW | Assert every Boolean root with polarity | Plan reachable and direct-root masks, skip fused helpers, allocate bindings, encode gates then roots. Linear masks over arena nodes even for small cones. | Invalid variable creation now propagates. Direct roots can have no allocated variable. | Satisfying assignment reconstructs missing node values before BV projection. Proof bound to regenerated root encoding. | RAW and MAP, `tseitin_keeps_shared_and_helper_variable`, `constants_encode_without_variables` | Keep maps through evidence export. A DIMACS file alone cannot restore source symbol identities. |
| solver/sat_bv_backend.rs `check`, direct Eager | Supported scalar Boolean/BV roots | Whole reachable words, AIG, sparse CNF, native CDCL | Admission, optional guard split, translation, search, reconstruction, model lift. Unsupported lowering can error. | Internal replay and external check_model. RAW supplies separate UNSAT evidence. | RUN direct and `sat_bv` | Baseline. Never count RAW as an inline proof. |
| Same, DemandSliced | Same source semantics | Dense demand masks union shared slices, arithmetic barriers expand to full operands | Explicit choice, traverse demanded cone and complete omitted model bits | Original-model check | RUN dense, `demanded_lowering_unions_disjoint_shared_slices_and_completes_model_bits` | Useful for narrow extracts. No speed claim on full arithmetic. |
| Same, RangeSliced | Same source semantics | Range planning with bounded work and promotion of fragmented masks | Default RangeDemandPolicy can fall back to full lowering | Original-model check | RUN range, `range_demand_budget_exhaustion_falls_back_deterministically` | Record the admission decision. Selecting this mode alone cannot prove slicing occurred. |
| Same, inprocess with prove_unsat | Same roots, evidence for original formula required | Scheduled reductions, recorded prefix and reverse model reconstruction | Skip above 4M variables or 16M clauses. Half remaining time for passes. Proof mode restricts unrecordable steps. | Every UNSAT must set original coverage and omit reduced coverage. SAT replays after reconstruction. | RUN inprocess, `inprocessed_unsat_is_checked_against_the_original_formula` | This combines two switches. Isolate the cost of checking before changing defaults. |
| solver/auto.rs `solve_inner`, eager | General solve on QF_BV inputs | Scan quantifiers, retain original vector, normalize, delegate ground residual to check_auto | Memory guard and shrinking deadline. No quantifier ladder required here. | External original replay and baseline comparison | RUN eager | Includes dispatch overhead. Distinguish from direct lowering. |
| solver/lazy_bv.rs `solve_until`, mutable | Relax mul, div, rem, signed mod and optionally BV ITE | One fresh symbol per distinct heavy op. Memoized substitution, ordered definitions, up to H+1 calls for H operations. | Disable lazy in recursive solve. Return relaxation UNSAT or unknown. Refine mismatches on failed replay. Stalled refinement errors. | SAT restricted to source after replay. Relaxation UNSAT carries no exported proof here. | RUN lazy, square enumeration, `lazy_bv_dispatch` | Retain opt-in. Repeated solving and fresh symbols preclude inferring a memory bound from avoided gadgets alone. |
| solver/auto.rs `check_auto` | Ground ladder on typed terms | Scan and preprocess, try applicable routes, scalar tail calls check_with_all_theories with SatBvBackend | Remaining budget and route refusals. Residual unsupported arrays or declared sorts can become incomplete. | External replay, separate RAW | RUN auto | Use as trace-off comparator. |
| Same, `check_auto_explained` | Same inputs, records attempts | Ordered trace including probe and declines | Early memory decline possible before probe. Reject partial traces in this run. | External replay plus complete trace | RUN trace | Preserve attempt order. A probe is not a decision. |
| solver/incremental.rs `IncrementalBvSolver` cold | Scalar assertions registered before check | Retained lowering, CNF, scoped selectors | push allocates selector, pop drops frame, assumptions last one call. Base pop returns false. | Original replay and repeated assumption recovery | RUN cold and square scope controls | Compare only with like setup boundaries. |
| Same, warm | Identical active assertions checked again | Same engine, retained clauses and phases | No new assertion between paired checks. No optional model cache requested. | Repeat external replay | RUN warm | Timing alone cannot identify retained trail reuse. Use REUSE counters. |
| ir/arena.rs `intern_node` and symbol declarations | Arena-local handles, matching sort on redeclaration | Append node clone and sort on first insertion. Separate named user and internal maps. A cloned arena preserves old indices and owns new storage. | Equal structure reuses the interned ID. New symbol conflicts within a namespace reject. | Distinct SymbolIds remain distinct assignments even with equal display labels. AIG input IDs are freshly allocated. | Namespace counterexample below | Keep namespaces through fingerprinting and replay. No cross-arena ID validation is implied. |
| query/planning.rs `term_fingerprint` via structural_cache_key | Structural candidate lookup within a declaration context | Iterative postorder and FNV-1a. Sort fingerprints within each role. O(sum of reachable subgraphs plus sorting). | Name and sort for symbols. Role counts and DAG shape retained. | Model replay must follow lookup. Function and datatype IDs can be context-local. | `structural_cache_key_distinguishes_user_and_internal_symbols`, role and padding controls | Fixed a systematic collision. Digest equality alone remains insufficient for acceptance. |
| cnf/proof_sat.rs `Cdcl::run` counted one-shot | Finite CNF. Empty clause refutes, empty formula satisfies. | Packed signed watch index, binary tag and blocker. Propagate consumes trail and moves watches. Branch heap orders activity then lower index. | Zero conflicts immediately declines. Otherwise process units then search, polling at 1,024 loop iterations and conflict cadence. Default ceiling 2M conflicts. Sink failure interrupts proof production. | SAT checked against CNF, DRAT against regenerated premises | RAW, `an_all_binary_formula_is_solved_without_one_arena_dereference`, `sink_failure_aborts_the_search_without_panicking` | Keep conflicts separate from visits. Polling does not bound one propagation burst. |
| Same, conflict analysis and reduction | Reason remains live until assignment unwinds | Analyze walks reasons backwards, allocates assignment-sized seen map per conflict and copies antecedent literals. Recursive minimization precedes assertion. Tiered deletion scans learned suffix and exempts locked clauses. | Backtrack restores heap membership. Prune or rebuild watches after deletion. Default pinned phase and Luby restarts. | Learned and deleted clauses go to sink. Alternative sweeps can change watch order. | `recursive_minimization_keeps_proofs_drat_checkable`, `reduce_db_never_deletes_a_locked_clause`, `the_two_reduce_sweeps_agree_on_the_watch_set_and_differ_only_in_order` | Profile reason copies on harder inputs. Deleting a clause does not imply its arena allocation was reclaimed. |
| cnf/inprocess.rs `inprocess_scheduled` recorded | Preserve SAT lift and link from search proof to input | Eligible XOR propagation, decomposition, simplification, optional vivification, bounded elimination, compaction. Recording skips Gaussian units lacking a proof. | Observer grants occurrence budgets. Renaming maps compact search variables back to prefixed proof steps. | SAT expands compaction then reconstructs eliminated variables then extends equivalences. UNSAT checks prefix plus renamed suffix. | RUN inprocess and `a_scheduled_sat_model_replays_against_the_original` | Keep the lift order. Changing it risks reading missing representatives. |
| cnf/proof_sat/incremental.rs `NativeIncrementalCdcl::solve`, keep false | Monotone database with transient assumptions | Reset assignments between calls, preserve learned clauses and heuristics. Cumulative counters. | Grow for assumption variables, open epoch, run, distinguish permanent and assumption conflict | REUSE SAT checks CNF. Warm UNSAT compared to RAW, no proof recording requested. | REUSE false, `contradictory_assumptions_report_both_of_them` | Reset is the control for measuring retained assignments. |
| Same, keep true | Retain only a reusable prefix | resume_for_solve reconciles assumptions. Permanent UNSAT pins empty clause because a consumed propagation event cannot be rediscovered by resume. | Failed sink resets state. Reinitialize clauses affected by a level change. | Same checks. Failed assumption subset requires a separate solve. | REUSE true, `refused_root_step_discards_the_incomplete_retained_trail`, `keep_trail_random_sessions_agree_with_a_fresh_solver_and_every_model_replays` | Check changed assumptions and newly attached units in addition to identical repeats. |
| solver/auto.rs `dispatch_int_linear_refuters`, one worker | Linear integer residue after early refuters | Default bypasses group. Direct LIA DPLL after simplex refusal subject to UF ordering. | Overbound UF can preempt it. SAT guard replays source. | Inspect trace and group counter | `at_the_default_worker_count_no_fused_group_is_constructed_at_all` | Separate from the synthetic one-worker group control. |
| solver/portfolio.rs `run_reserved`, primitive | Declared weighted order | Clone scratch per attempted arm. Charge setup against cumulative deadline. | Skip expired slices. Carry unused time and stop on first decision. | No simultaneous disagreement check possible | `one_worker_gives_each_arm_its_reserved_slice_with_carry_over` | Unit control only for this production pair. |
| Same, `run_raced` via run_int_linear_group | Two workers, lia-dpll and int-blast-ladder | Scoped threads with separate clones, stop tokens, shared deadline, per-arm MB floor of one. | First decision requests stop. Join all. Missing outcome errors. Reject opposite verdicts. Earliest declared decisive arm wins. | Label stopped unknowns separately. Caller applies replay_int_linear_sat after arbitration. | `portfolio_fused_group`, panic and disagreement unit controls | Cooperative stop can delay join. Do not infer a hard RSS ceiling from divided configuration. Measure late-arm behavior separately. |

## Structural key counterexample

At `c304e8f42` declare two Boolean symbols with the same spelling, one user
variable U and one internal helper H. Assert U or H, then assert U. Under
the assumption ¬U there are no models. Under ¬H there is one, U true and H
false. All four assignments were replayed on each query. Both keys had
digest 9630339519490812707, two assertions, one assumption, four DAG nodes
and six tree occurrences. The test failed only at the key comparison.
Commit `6811b822b` gives the helper tag 10 and retains user tag 3. The query
suite passed nine unit, two integration and one doc test. Python and Wasm
expose these keys and bench serializes them. No observed solver decision
depended on this collision. B and C should treat older helper-bearing keys
as stale and retain source and active-query identity.

## Coverage boundary

The separate non-ignored tests enumerate all 30 square residues across
widths 1 through 4, including every impossible target. Each compares
modular enumeration with the counted and dispatched solutions and checks
a negated scope, pop, transient negated assumption and recovery.
`scalar_cross_layer` exercises 41 builder forms across 340 input pairs.
It compares ground evaluation with canonicalized roots and all three AIG
modes and round trips each result bit through the writer and parser.
This includes zero divisors, signed minimum divided by minus one, shifts
past the width and rotations by width plus one. The evaluator is shared.
Only square satisfiability has the separate modular reference here.

| Inventory | Reviewed in this experiment | Remaining |
|---|---|---|
| Sort | 2/10 Boolean and small BV | Int, Real, Float, RoundingMode, Array, Datatype, Uninterpreted, Seq |
| TermNode | 4/8 BoolConst, BvConst, Symbol, App | WideBvConst, IntConst, WideIntConst, RealConst |
| Op | 41/82 scalar builder forms through RotateRight | Select through SeqConcat. Folding may erase individual nodes. Per-op proof and model coverage still open. |
| BitLoweringMode | 3/3 selected | Prove actual range admission on more sparse workloads. |
| Construct | 11/11 declarations inspected, 1/11 exercised as the BV feature class here | Real, Int, Datatype, Function, UninterpretedSort, Array, NonBvArray, NonBoolBvArray, NestedArray and WideInt need independent admission cases. The last two have no owner in the ladder declaration. |
| DispatchRoute | 12/12 labels reconciled, scalar tail traced | DatatypeElim, DatatypeNative, LiraDpll, UfNra, Nra, UfArithOverboundProbe, Bv2NatBlast, IntLinearRefuters, UfRoutes, AbvOnlineCdclt and ArrayFastPath remain open at engine granularity. |

The shared inventory script finds 36 additional literal candidates in
auto.rs. For C, the 2,353-file checklist needs the new
`crates/axeyum-solver/tests/finite_review.rs` in the solver section.
There are 2,354 Rust files on this branch. That one unmatched path makes
the script exit nonzero until the combined checklist is refreshed.
C included this path on the integration branch at `ee75bd092`. The
section below extends the initial experiment. A whole-file audit remains
open across the eleven owned crates and the shared solver. In particular,
alternative SAT policies, combined theories, CAS, induction, synthesis and
distributed execution need further caller and evidence records.
The regression population is inspected development data. No fresh split,
human preference, policy ranking or claim of whole-stack coverage follows.

## Measured comparison at 6811b822b

All 40 parseable originals agreed across ten modes and four blocks.
Seven SAT inputs yielded 280 successful external model checks. The other
33 yielded 33 independently replayed RAW proofs and 132 inprocessed
original-formula checks. All ten translated inputs were UNSAT, with ten
RAW proofs and 40 inprocessed checks. The remaining UNSAT verdicts agree
but the harness does not collect separate certificates from those calls.
Every RAW proof failed the changed-premise control.

| RAW totals | DAG / tree | Variables / clauses | Watch visits | Decisions | Propagations | Analyzed conflicts | Restarts | Reductions |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Original | 327 / 443 | 799 / 2,376 | 49,080 | 1,375 | 10,230 | 548 | 4 | 0 |
| Translated | 115 / 176 | 227 / 546 | 4,504 | 533 | 1,220 | 138 | 0 | 0 |

The original inputs used 2.449 ms in RAW construction, 2.923 ms in search,
0.029 ms in lift and 61.114 ms in checking. One input,
`bv-term-small-rw-228.smt2`, took 59.108 ms in checking and 2.571 ms in
search. Its checker time includes both premise checks. These small inputs
do not exercise database reduction. The process peaked at 20,044 KiB.
Each case induced 32 explicit one-shot scratch clones, including unused
clones for read-only calls. This is harness overhead outside timing.
Internal allocations and peak memory per mode are still unmeasured.

| Mode | Original median / p95 µs (160 runs) | Translated median / p95 µs (40 runs) |
|---|---:|---:|
| direct | 15.84 / 327.99 | 62.15 / 90.55 |
| dense | 18.22 / 316.03 | 65.21 / 89.58 |
| range | 18.38 / 298.72 | 59.74 / 98.69 |
| inprocess with proof | 31.09 / 3599.71 | 648.80 / 903.97 |
| eager | 131.58 / 501.77 | 187.60 / 286.24 |
| lazy | 137.24 / 414.66 | 189.50 / 264.42 |
| auto | 118.70 / 391.31 | 178.85 / 249.46 |
| trace | 127.17 / 418.52 | 177.55 / 260.46 |
| cold check | 2.22 / 62.41 | 47.18 / 83.23 |
| warm check | 0.82 / 18.69 | 0.62 / 1.45 |

These are nearest-rank p95 observations under concurrent host load. Repeats
of related formulas are dependent. Median paired trace minus auto was
4.00 µs on originals and 0.41 µs on translations. Of 200 traces, 196
recorded probe, dl-online decline and qf-bv decision. Four went from probe
to term-identity-refuter. Lazy had no heavy op on 176 calls, refined one
in two rounds on 20 and left two abstract in one round on four. On the
second native solve, 15/50 reused a nonempty trail with retention enabled
and 0/50 did with retention disabled. This does not measure cache hits.

### Handoff examples for C

- `corpus/regression/qf_bv/sat_wraparound.smt2` requires x + 1 = 0 at
  width eight. RAW has 14 variables and 33 clauses. The all-true vector
  maps the eight x bits to 255. All four reductions left zero variables
  and zero clauses. Lifting must still produce 255 and pass the original
  equality. The MAP holds the unprocessed assignment and symbol inputs.
- `corpus/regression/qf_bv/unsat_eq_conflict.smt2` pins x to zero and
  one. RAW contains eight variables, nine clauses including opposite units
  and a one-step empty-clause DRAT proof. Inprocessing leaves one empty
  clause and zero variables. All four runs recorded ten prefix steps and
  one search step checked against the original. The raw certificate and
  the inline reduction counters describe separate searches.

The manifest provides each input digest, compiler, lock and binary hashes
and exact build and test arguments. Use the original paths and ordered
roots above for replay. The five MAP rows contain unprocessed bindings.
Only the two example cases above received this manual reconstruction.

## XOR search and the resource boundary at beacdcd42

At `6811b822b` the direct SatBvBackend with fallback enabled answered
SAT on a one-bit x XOR y = 1 with resource_limit zero. The witness x = 0,
y = 1 satisfies the formula. The defect is that no search was permitted.
The integration test `zero_conflicts_does_not_start_a_second_search` failed
on that answer. The earlier flag-on SAT test let native CDCL decide,
so it never exercised the trigger.

The fix treats an explicit caller conflict ceiling as terminal on
exhaustion. Only the native engine's default ceiling permits starting
another engine. Rejected proof checks and interruptions cannot be
converted to fallback decisions. The XOR loop polls the shared deadline
and stop hook, and fallback time now enters SolveStats.solve. A definite
answer still needs the usual replay. Extraction, initialization, individual
watch lists and post-decision proof production can still overrun. The
measurement at `6811b822b` used the default disabled fallback throughout.

| Identity and caller | Contract | Algorithm and representation | Control flow | Evidence | Tests and measurements | Decision |
|---|---|---|---|---|---|---|
| cnf/xor_extract.rs extract_xors via fallback | Recover complete parity encodings with 2 to 8 distinct variables | Group sorted variable tuples in BTreeMap, retain forbidden assignment masks. Exact parity class needs 2^(k−1) distinct masks. | Ignore repeated variables, incomplete or mixed groups. Process groups in key order. | Original clauses remain authoritative | `no_false_positive_missing_one_clause`, duplicate and mixed parity controls | Retain exact matching. Fallback currently extracts once for admission and again in search. |
| Same, extract_xors_hinted via XorGateTable | AIG encoding available | Gate membership filters groups. Same clause validation. | Missing entries lose opportunities. No table falls back to mining. | Corrupt hints cannot supply premises | `a_corrupt_table_cannot_change_the_recovered_xor_set`, `an_incomplete_table_visibly_loses_exactly_the_dropped_gate` | Useful only where bindings survive. No claim that production fallback uses hints. |
| cnf/gf2.rs Gf2System::solve via xor_propagate | Explicit parity rows including repeated variables | Clone u64 bitsets and RHS, pivot in column order, clone each pivot, eliminate from all other rows. Worst elimination work proportional to rank × rows × words plus pivot scan. | Duplicate variables cancel. Zero row with true RHS refutes. Free variables default false. | Assignment, units and equalities or inconsistency. Separate unsat_reason_subset tracks provenance. | `many_variables_cross_word_boundary`, `reason_subset_chained_three_rows`, `reason_subset_soundness_fuzz_no_false_subset` | Distinguish inconsistent row from independently checked proof. Dense memory grows with rows × variables. |
| cnf/xor_propagate.rs via scheduled inprocessing | Recover units entailed by parity subsystem | Mine and reduce, augment a CNF copy only when useful | Solver cap 20,000 clauses. Recording rejects unproved units. Subsystem UNSAT recorded separately. | Exhaustive model-set comparison on mixed inputs | `mixed_xor_and_ordinary_clauses_preserve_model_set`, `added_units_are_entailed_by_every_input_model` | Do not promote the diagnostic counter to a refutation. |
| cnf/xor_search.rs xor_implications via reference DPLL | Valid indices and exact partial-assignment length required | Fold fixed values, cancel sorted repeats, union variables sharing a constraint and recompute. Reasons can include all assigned variables in the component. | Immediate conflict for fully assigned wrong parity. Invalid lengths panic by contract. | Check implications against every completion | `exhaustive_small_systems_brute_force`, `reduced_system_conflict_under_partial_assignment` | Retain as small reference. Component reasons may be nonminimal. |
| cnf/xor_matrix.rs IncrementalXorMatrix, standalone | Assignment trail with explicit rewind points | Packed rows, pivot and secondary watches, assignment mask. Re-pivoting can touch multiple rows. | assign updates affected watches, backtrack_to restores earlier branch | Compare conflict and propagation behavior with fresh rebuilds | `differential_random_systems_and_sequences`, `differential_backtrack_heavy` | Do not attribute this matrix's cost to the separate CDCL XOR watches. |
| cnf/xor_dpll.rs solve_with_xor, reference | Finite Boolean formula plus recovered constraints | Chronological search alternating clause and fresh parity propagation to fixpoint | 2M steps then unknown. No clause learning. | Small truth tables and native comparisons. No proof. | `brute_force_agreement_random`, `differential_vs_native_core_random` | Retain as reference. Exponential enumeration risk. |
| cnf/xor_cdcl.rs solve_with_xor_cdcl and deadline variant | Same formula, optional stop | Watched clause and XOR lists on one trail. Synthesize clausal reasons from parity assignments for first UIP. Saved phases, Luby restarts and glue-based deletion. | Conflict ceiling 2M, first reduction at 2,000 then +300. Poll at setup, loop and propagation boundaries. | Debug model assertion, solver-level source replay. Interleaved UNSAT remains trusted. | `clause_db_reduction_fires_and_still_decides`, `expired_xor_search_cannot_report_a_verdict`, `cooperative_stop_during_xor_search_returns_unknown` | Keep optional. Seven integration tests and 111 XOR-filtered CNF tests passed. |
| solver/sat_bv_backend.rs maybe_xor_cdcl_fallback | Default-off, recognized gate, ≤50,000 clauses | Retry on the actual solve formula. Separate pure Gaussian certification attempt. | Only default primary resource exhaustion with time remaining. Inconclusive fallback preserves primary unknown or timeout. | Check lifted SAT. Distinguish certified subset from XorGaussian trust. | `zero_conflicts_does_not_start_a_second_search`, `interleaved_xor_unsat_stays_trusted_not_certified` | Explicit resource semantics fixed. No timed trial here exhausted the entire default primary ceiling. |
| cnf/xor_drat.rs via pure_gauss_xor_unsat_certificate | Nonempty in-range reason subset summing to 0 = 1 | Canonicalize supports, encode subset to clauses and rerun proof-producing CDCL. Exponential per row, width capped at 16. | Decline invalid subset, oversized row or undecided proof search | Caller runs check_drat. Replaying subset alone does not bind source. | `xor_gauss_drat_tamper_is_rejected`, `sat_xor_system_declines_no_false_proof` | Preserve subset inclusion obligation for C. |

## Optimization and cardinality

At `c1c1deb4a`, maximizing the literal 170141183460469231731687303715884105727
under no constraints returned **Unbounded**. The only feasible objective
value is the literal itself. The first checked addition overflowed. The
doubling ceiling and negation path had the same unsupported inference.
`5c6f9ee1d` adapts the checked affine direction, replay and budget changes
from the separate historical branch at `4564410fe`. It also handles literal
extrema after testing feasibility and retains the current timeout and stop
categories. `53a6a0c5c` uses the standard overflow-safe midpoint. Test input
`crates/axeyum-solver/tests/optimize.rs` has SHA-256
`2380f5ec83e4a608aff51aaa2f5687627df2e26f74374134e627bc1beb3cb477`.
Run `scripts/cargo-serialized.sh test -p axeyum-solver --features full --test optimize finite_i128_max`
with default limits and no seed. To reproduce the original failure, use
that test file against the earlier implementation. A pinned variable at
the same ceiling can still yield Unknown. The variable ranges over
mathematical integers and running out of machine numbers proves no bound.

| Identity and caller | Contract | Algorithm and representation | Control flow | Evidence | Tests and measurements | Decision |
|---|---|---|---|---|---|---|
| solver/optimize.rs maximize_lia and minimize_lia | Integer objective, arbitrary supported assertions | Check feasibility via check_auto. Negate to minimize. Exponential then binary search on integer bounds. | Up to 126 doublings. Return Unknown on undecided probe, representation failure or exhausted budget. | Recheck each feasible query and evaluate objective. Upper bounds depend on trusted UNSAT. | optimize_robustness uses seed 0x230020261010, 128 affine cases, full enumeration of 81 points each. Modular, division and nonlinear controls. | Fixed false unboundedness. No independently checked optimum proof. |
| Same, has_improving_ray | Feasible base, affine direction with strictly positive objective slope | Homogenize constraints. Preserve equalities and disequalities with zero slope. Strict comparisons need weak direction inequalities. Only closed checked affine coefficients. | Depth 256 and 4096 operations. Decline unsupported shape and continue bound search. | Native SAT direction replayed on rebuilt obligations. The algebraic reduction remains trusted. | Coupled equality, coupled cap, negative coefficient, negation, strict inequality and two coefficient controls including division by zero | Keep the positive witness requirement. Direction is internal and not exported to C. |
| Same, signed and unsigned BV extrema | Signed through 64 bits, unsigned through 127 bits | Binary search from a feasible objective toward finite domain edge. Signed probes encode two's complement. | At most width further probes. Empty feasible region gives Infeasible. | Evaluate returned objective on each SAT model. UNSAT boundary trusted. | optimize, optimize_bv_timeout and exhausted_budget_stops_every_single_bv_optimizer | Retain width limits. Full-width unsigned results need another result type. |
| Same, box and lexicographic LIA/BV | Independent extrema or ordered objectives | Box repeats on original constraints. Lexicographic pins each optimal face with one inequality. | Pass time remaining into each call. Lex stops at first non-optimum. | Earlier values constrain later objective probes. No exported joint witness. | Independent box, stopped predecessor, mixed signed BV lex and SMT-LIB lex controls | B owns front-door agreement. Nested probes still rely on cooperative polling. |
| Same, pareto and pareto_bv | Nondominated objective vectors | Repeated feasibility, strict improvement of one coordinate with no regression in the others, then block dominated region | Check deadline in both loops and retain partial front on truncation | Per-probe models, completeness relies on final infeasibility | Two-coordinate fronts, single objective, signed mixed directions, 101-point timeout control | Distinguish complete fronts and truncation. Real and mixed optimization remain open. |
| solver/cardinality.rs at_most, at_least, exactly, between | Boolean inputs even on trivial ranges | Minimum-width BV sum of conditional units. Compare k with full slice length. | Validate sorts on shortcuts. Reuse typed ite builder otherwise. | Ground evaluation and native model count | Seven tests including five invalid shortcut calls | Fixed at 17d0f8061. No allocation of a slice longer than u32::MAX attempted. |
| solver/maxsat.rs value and model variants | Nonnegative u64 weights including duplicates and zero | Shared conditional BV sum fitting total weight. Optimize and pin optimum for model. | Reject totals over 127 bits. Propagate witness-query unknown reason. | Replay hard assertions and pin. Recompute all soft flags and sum. Evaluation failure cannot count as false. | Six tests including 16 weight pairs from 0, 1, 3, u64::MAX, three feasible assignments, empty and inconsistent cases | Fixed at 17d0f8061. No shared timeout parameter on these APIs. |
| cnf/weighted.rs encode_weighted_at_most | Weighted Boolean literals, checked source indices | For n positive weights, w = bound + 2, allocate (n+1)w variables. Pairwise exclusions cost (n+1)w(w−1)/2 clauses. | Preflight dimensions, variable numbering and exact clause demand before matrix allocation. Cap overflow state at bound + 1. | Project composed model. Separate forced contradiction checked by backward DRAT. | Three tests including exhaustive source projection, u64::MAX−2 bound and 10/11 clause threshold | Fixed at 17d0f8061. Custom limits can still authorize very large representable allocations. |

## Horn refutation counterexample

At `17d0f8061` the four real clauses below returned **Unsat { steps: 0 }**
in debug. The same failure occurred in the release trial before the Horn
change. All variables are universally quantified within their own clause.

1. x = 0 implies P(x).
2. P(x) and x = y imply P(y).
3. P(x) implies Q(x).
4. Q(x) and x = 1 imply false.

The interpretation P = Q = {0} satisfies every clause. An invariant for P
can include 1 because its own component has no local query. Folding that
invariant into Q and finding a satisfiable query body refutes one candidate
model. It does not refute the system. This also affects counterexamples
found by downstream recursive engines after folding earlier components.

`d353b1c94` requires replay from the original clauses for multi-predicate
refutations. With the fix the stuttering case declines. Changing the step
to y = x + 1 and the target to 3 returns UNSAT with depth four, including
the transfer to Q. Reproduce with `scripts/cargo-serialized.sh test --release -p axeyum-solver --features full --test horn --test horn_lia -- --test-threads=6`.
Use default configuration and no seed. The SHA-256 of
`crates/axeyum-solver/tests/horn.rs` is
`8e63e20b8a609b9589b096cd2df6814c68deedbd239e2782b73aed716ed1384a`.
For the original negative control run only
`invariant_overapproximation_is_not_a_reachable_predecessor` against the
prior implementation. The two suites passed 23 and 3 tests respectively.
Several older tests explicitly accept Unknown, so these counts do not
measure completeness.

| Identity and caller | Contract | Algorithm and representation | Control flow | Evidence | Tests and measurements | Decision |
|---|---|---|---|---|---|---|
| solver/horn.rs solve_horn, single predicate | Linear clauses, variable argument lists, disjoint pre/post variables | Reduce facts, steps and queries to transition system | Dispatch by homogeneous state sort to PDR then IMC for BV, LIA or LRA | Validate interpretation by refuting body and constraint and negated head for every original clause. Reachability relies on engine replay. | safe_lra_horn_is_sat_and_rechecks, unsafe_lia_horn_query_is_reachable, mixed_int_real_state_still_declines | Single-component counterexamples have no new tree check. |
| Same, solve_horn_multi | Up to eight body atoms, recursive components subject to size and sort limits | Condense dependency graph. Substitute direct definitions. Merge compatible mutual components with tags. | Process dependencies first. Decline unsupported nonlinear recursion. | All SAT clauses rechecked. Candidate query hits and recursive counterexamples require source replay. | Direct chains, nonlinear conjunction, even/odd mutual recursion, three-predicate component and stuttering counterexample | Invariant substitution is useful for proof search but insufficient for reachability. |
| Same, checked_multi and Derivation | Multi-predicate UNSAT candidates | Freshen each clause occurrence in term order. Conjoin links and all sibling goals. Disjoin defining rules. Iterate increasing depth. | At most 16 transitions per branch, 4096 clause visits and 65,536 term visits across tries. Stop or unsupported nested applications decline. | check_auto on expanded source formula followed by check_model. Only depth is exported. | Four-step positive control and impossible target. Prior zero-step report rejected. | Bounded replay can lose deep answers. Expansion may grow exponentially. No proof artifact or guarantee of termination within a hard external deadline. |

## Admission and shared vocabulary

At `d353b1c94` the private LRA verifier accepted a deliberately altered
candidate x + (y − y) ≤ 0 for A = {x ≤ 0, y ≤ 0}, B = {x > 0}, given
an empty coefficient map. Entailment and contradiction hold. The returned
syntax contains a private variable. The verifier read its vocabulary from
the construction metadata. This is a checker gap found by injection.
There is no observed public generator failure here. `49b88464b` inspects
the candidate independently. The regression uses the actual nonzero
coefficient for x and also damages each semantic condition. Run
`scripts/cargo-serialized.sh test -p axeyum-solver --features full --lib interpolant::review_controls`.
Both controls passed. The SHA-256 of solver/src/interpolant.rs is
`fa326ee0320710120adbbe2c8e2b2efc956a37a8865ff017579b50efb76e7565`.

At `10da56954` the feature scanner tests 11/11 construct flags directly
on typed roots. Run the same command with `feature_scan_classifies`.
This tests classification independently of parsing and ladder decisions.
In particular, both nested array components point to the same subarray
64 times. Recursive expansion would visit the Real leaf 2^64 times.
The new worklist follows each interned component once, observes the Real
flag and respects an expired deadline. The old visit count follows from
the recurrence, not a timed run. No engine acquires nested-array support.

| Identity and caller | Contract | Algorithm and representation | Control flow | Evidence | Tests and measurements | Decision |
|---|---|---|---|---|---|---|
| solver/auto.rs Features::scan_within | Roots and arena from the same query | Seen term IDs and nested sort IDs, explicit stacks, project flags to ConstructSet | Deadline or stop aborts scan. Bool contributes no class. Sequence dispatch remains separate. | Compare exact sets, including absence of unrelated flags | Typed Boolean, 256th power of two, constructor, function on uninterpreted carrier, BV, rounding mode, float, three array classes and nested DAG | Flag coverage 11/11. This is not ownership or successful solve coverage. |
| cnf/interpolant.rs propositional_interpolant and certified variant | Equal variable space, ordered A then B clauses | Elaborate refutation to LRAT, fold McMillan expressions | Decline unsupported fold or failed variable or semantic test | Certified route retains both augmented CNFs and DRAT refutations | 18 tests across interpolant and propositional_interpolant_certified. External checker cases can skip internally. | Count native checks only. No independent tool coverage claim. |
| solver/bv_interpolant.rs qf_bv_interpolant | Lowerable terms | Lift shared Boolean variables back to symbol bits then shared interior bits | Decline unmapped variables. Check both negated implications via check_auto. | Syntactic intersection and two UNSAT obligations | 300 generated BV pairs in interpolant_fuzz | A generated pair need not produce a candidate. No coverage fraction inferred. |
| solver/interpolant.rs lra_interpolant | Conjunctive linear real partitions | Aggregate Farkas coefficients from A and build comparison | Arithmetic failures decline. Check actual free symbols and both obligations via check_with_lra. | Certified variant packages two refutations | 400 generated pairs and private-symbol control | Fixed vocabulary check. Shared symbol walk in BV, LRA and LIA uses an iterative visited set. |
| solver/lia_interpolant.rs | Integer partitions | Map to reals, reconstruct integer comparison with scaled coefficients | Check coefficient support and actual vocabulary, then integer entailment and contradiction | Native integer rechecks | lia_interpolant and lia_interpolant_cnf | Relaxation cannot separate every integrality conflict. |
| solver/euf_interpolant.rs | QF_UF equalities | Color steps and summarize congruence paths | Verify both symbols and function IDs before two check_qf_uf calls | Case-specific native obligations | 800 generated pairs | Distinguish interpreted symbols from shared functions. |
| solver/uflia_interpolant.rs and uflra_interpolant.rs | Combined arithmetic and UF partitions | Rebuild application vocabulary after abstraction | Check variable and function intersections and both UF arithmetic obligations | Conditional certificate production | uflia_interpolant, uflra_interpolant and 800 generated UFLRA pairs | These counts are attempted pairs only. Proof reconstruction is a separate obligation. |

## Transition and candidate search

| Identity and caller | Contract | Algorithm and representation | Control flow | Evidence | Tests and measurements | Decision |
|---|---|---|---|---|---|---|
| solver/bmc.rs run_bounded_model_check | Stable step symbols, init, trans, bad | Accumulate transitions. Scope just the bad assertion per depth. | Check depths zero through bound. Optional memory route. Pop after failed checks. | First SAT model and step count | memory_bmc_reaches_a_written_cell, memory_bmc_is_bounded_before_the_write | UnreachableWithinBound establishes only the prefix. |
| Same, run_safety_k_induction | Base reachability and inductive step | Fresh warm chain starts at arbitrary good state. Assert links and prior good states. | One temporary bad successor per k. Failed step extends hypothesis. | Certified variant rebuilds base and step | certified_k_induction_emits_checkable_proofs, memory_k_induction_surfaces_reachable_counterexample | Failed induction does not establish reachability. Total timeout across checks still needs audit. |
| solver/pdr.rs and pdr_lia.rs, pdr_lra.rs | BV or homogeneous arithmetic transition systems | Block obligations in frames and propagate toward convergence | Route unsupported sorts to decline. Rebuild primed candidate. | Refute violations of initiation, consecution and exclusion of bad. Recheck reachable traces separately. | pdr, pdr_lia, pdr_lra and pdr_robustness, including accumulator and reaches-three | Multiple tests permit Unknown. No complete safety decision claim. |
| solver/abduct.rs abduct | Consistent axioms and shared grammar | Stable order of shared atoms and negations then synthesized comparisons | Return true for entailed goal. Bound synthesis to 4096 atoms and separately limit candidates. | Require SAT consistency and UNSAT with negated conjecture | abduct suite checks shared vocabulary and both logical conditions | First verified hypothesis carries no global minimality guarantee. |
| solver/imc.rs, imc_lia.rs and imc_lra.rs | BV, integer and real transition systems | Alternate bounded checks and interpolant-based reachability overapproximations | In Horn, reached after a PDR decline. Verify candidate invariant before safety. | Separate initiation, consecution and safety obligations plus reachable traces | imc 4, imc_lia 7 and imc_lra 6 passed. Seven certified dispatch controls passed separately. | The measured comparison below concerns integer systems only. |

At `837a50d60`, run `scripts/cargo-serialized.sh test --release -p axeyum-solver --features full --test pdr_imc_lia_reachability_probe -- --ignored --nocapture`.
The committed instrument has SHA-256
`c20e8ab5cc84ae58b7d5d90c9e00c756a5c16b7435652f145521444f4d3671a2`.
It runs both engines on the same seven fixed systems with the test's own
configuration. The [decision matrix](../../../bench-results/solver-review-20261212/a/pdr-imc.txt)
shows four joint safe decisions and two joint reachable decisions.
Only EvenStepperOddTarget produced PDR unknown and IMC safe. The final
column infers the Horn fallback from that ordering. It does not measure
an actual Horn dispatch trace. The probe prints counts without enforcing
them. The ordinary integration tests above carry the replay controls.

## Offline certification and search families

At `10da56954` the offline flat checker returned a four-cell certificate
with four claimed proof steps after removal of one proof and replacing
its row's Deferred flag with Passed. The same trust boundary applied to
tree covers. The script for reproducing this is
`scripts/cargo-serialized.sh test -p axeyum-search --lib ledger_pass_cannot`
using the regression in `837a50d60` against the earlier implementation.
The fixture is the deterministic Schur two-colour problem on 1 through 5,
branched on points 2 and 3. The SHA-256 of search/src/certify.rs is
`f5fa53665afc5915023877d9e85f7cb31392aa263ac00385eb632ab59b133fc4`.
Default options dump the deferred proofs in a temporary test directory
when the fixture enables Deferred and supplies the directory.

The fix rechecks every successful or deferred claim against the supplied
formula plus rebuilt units. A missing file now returns ProofUnavailable.
A second control keeps the original files and supplies only the branch
clauses as the formula. All true satisfies that formula, and both DRAT
directions reject the old proofs. An empty tree proof with a Passed flag
also fails. Already failed rows remain rejected. An offline caller that
previously supplied only the deferred subset must retain the other files
as well. Online summarizers still assume trusted in-memory check results.

| Identity and caller | Contract | Algorithm and representation | Control flow | Evidence | Tests and measurements | Decision |
|---|---|---|---|---|---|---|
| search/cover.rs certify_cover | Flat product and in-process checks | Verify branch clauses, complete distinct indices and inverse choices, then sum checked rows in index order | Reject duplicate, missing or mismatched cells, non-refutations, deferred or failed checks and overflowing aggregates | Structural obligations plus supplied checker statuses | cell_set_check_rejects_holes_and_repeats, step and duration overflow | A public CellRecord is forgeable. Use dumped certification for external input. |
| Same, certify_tree_cover | Mixed-depth cubes | Prefix codes with level offsets and complete trie walk | Refuse overlapping, duplicate and uncovered subtrees. Check full prefix count fits before issuing IDs. | Structural check and same trusted aggregation | Root-only, mixed depth, prefix overflow and missing cube controls | Node count can overflow even with a representable leaf count. Fixed. |
| search/ledger.rs parse_ledger | Nine tab-separated fields | Parse row, check run ID and duplicates | Preserve empty root path. Refuse malformed choices and unrepresentable finite seconds. | Text round trip is syntactic | root_cube_round_trips_and_oversized_times_decline | Never treat a serialized status as proof. Times render to milliseconds. |
| search/certify.rs recheck_dumped | External flat or tree ledger and proof files | Clone CNF, add units from recorded choices, parse DRAT, recompute metrics | Forward or backward checking. Refuse Deferred checking mode. Require every file. | Changed source, corrupted tree proof and missing file | 27 focused cover, ledger and certification tests passed | Fixed. Increases offline checking cost for mixed ledgers. |
| search/compose.rs compose_cover_proof | Full product and retained DRAT | Add negated cube to additions, omit deletions, discharge prefixes bottom up | Reject missing slots or no final empty clause | Caller checks composed proof on original CNF | composed_proof_is_accepted_on_the_original_formula, a_forged_cover_of_a_satisfiable_formula_is_rejected | Composition alone grants no certificate. |
| search/search.rs min_conflicts | Colour constraints, valid seed and optional start | Point incidence lists and swap-removal violation set | Deterministic seeded moves. Exhaustion yields no witness. | Independent family violation predicate | identical_seeds_walk_identically, gives_up_honestly_at_the_threshold | Local failure supplies no lower bound. |
| search/multiplicative_circuit.rs | Boolean truth table and AND gate budget | Affine selectors over inputs and earlier gates for every row | Bounded proof-producing CDCL | Lift to circuit, CAS truth table replay or checked DRAT | Zero-gate XOR, one-gate AND, dead gate controls | Exponential truth table cost. No extrapolation to larger arities. |
| search/job_shop.rs | Classical bounded makespan | Start-time layouts and machine ordering. Optional precedence and window tightening. | Reject infeasible bounds and invalid schedules | Independently check starts, precedence, capacity and claimed length | parser_checker_and_model_lifting_agree, lower_boundary_has_a_checked_refutation | Additional energetic and precedence passes need separate audits. |
| search/tensor_decomposition.rs | GF(2) factor budget | Select three supports per term and discard zero products | Evaluate source CNF before lifting | CAS checks decomposition coefficients against target | pinned_strassen_model_lifts_and_replays, matrix_boundary_shapes_are_deterministic | A pinned model alone establishes no rank lower bound. |
| search/simd_synthesis.rs | Unary AVX2 byte permutations | Encode instruction and control choices. Weighted route uses bound divided by minimum positive cost and zero-cost padding. | Reject zero costs and apply CNF ceilings. | Evaluate CNF, decode selectors, replay byte tags | One/two-step and cost-three/four reverse controls | Separate program synthesis, parallel scheduling and distributed-ledger provenance remain open. |

## Verification scope

The [test log](../../../bench-results/solver-review-20261212/a/checks.log.gz)
retains suite names, individual outcomes and durations, with the absolute
worktree root replaced by a dot. SHA-256 is
`80931788cf72520750b1296b6f0a9943046280b04327e6385f7caf6576a327fd`.
The release solver run used the solver sources at `10da56954`.
The search tests and the final combined source tree are at `837a50d60`.
The development inputs, seeds and caps are those committed in the listed
tests. Runs overlapped other builds. Do not rank latency from these logs.

- `finalrelease` has 2,050 solver library and 340 integration tests passed.
  The ignored regression_matrix has a separate run at the pinned revision above.
- `search-release` has 156 library tests passed. `covers2` repeats 27 focused
  tests in debug. These overlap.
- `imc` has 24 passes and one ignored measurement, run explicitly under
  `pdr-probe`. `prop` has 18 debug passes. An optional external checker
  inside a passing test does not establish external coverage.
- A debug Float128 FMA SMT-LIB test hit its 30-second timeout under load.
  It passed in both subsequent release runs. The earlier debug timing checks
  and the release matrix have different build profiles.

Reproduce from the lane root with a lane-local CARGO_TARGET_DIR.
These are the exact suite selections. The standard helper serializes cargo work.

```sh
export CARGO_TARGET_DIR="$PWD/target"
scripts/cargo-serialized.sh test --release -p axeyum-solver --features full --lib --no-fail-fast --test optimize --test optimize_robustness --test optimize_bv_timeout --test cardinality --test maxsat --test smtlib --test finite_review --test horn --test horn_lia --test pdr --test pdr_lia --test pdr_lra --test pdr_robustness --test abduct --test bv_interpolant --test euf_interpolant --test interpolant --test interpolant_fuzz --test interpolant_robustness --test lia_interpolant --test lia_interpolant_cnf --test lra_interpolant_cnf --test uflia_interpolant --test uflra_interpolant --test fp --test fp_preprocess --test fp_ground_division -- --test-threads=8
scripts/cargo-serialized.sh test --release -p axeyum-search --lib -- --test-threads=4
scripts/cargo-serialized.sh test -p axeyum-search --lib -- certify:: cover:: ledger::
scripts/cargo-serialized.sh test --release -p axeyum-solver --features full --test imc --test imc_lia --test imc_lra --test dispatch_interpolant_certified --test pdr_imc_lia_reachability_probe --no-fail-fast -- --test-threads=4
scripts/cargo-serialized.sh test -p axeyum-cnf --test interpolant --test propositional_interpolant_certified
scripts/cargo-serialized.sh test --release -p axeyum-solver --features full --test pdr_imc_lia_reachability_probe -- --ignored --nocapture
```

The cross-crate library pass excluding lean-kernel returned 6,561 passes
and 15 ignored tests before the last search changes. The full kernel run
was terminated by SIGTERM and remains unverified. These are separate
populations. This review does not close sections 3–6. The next comparisons
need original and lifted ground models for arrays, datatypes, FP and
arithmetic combinations, route-specific proof boundaries, and the CAS and
distributed search inventories. Ownership and first experiments do not
establish full cross-layer coverage.

The serial release progress_frontier repeat passed 12/12 at `837a50d60`.
Its generated timing snapshots were discarded to preserve the tracked
baseline. The full solver and search test targets passed Clippy with
warnings denied. The lane inventory mismatch above is expected at this
revision. The combined checklist belongs to C.

## Ground arithmetic and source replay at 70ab962bc

The [standalone driver](../../../bench-results/solver-review-20261212/a/linear.rs)
compares two inequalities on a single scaled variable over integers and
reals. Coefficients are −3 and 2. Both endpoints independently range from
−4 to 4 and either comparison can be strict. The 648 problems per domain
include empty, singleton, open and reversed intervals. They are inspected
controls. No seed, corpus sampling or external solver is involved.

An integer solution must lie in [−2, 2], so five substitutions suffice.
For reals a nonzero scale covers the line. Ordered distinct endpoints
always admit a solution and equal endpoints require both weak comparisons.
A separate count check rounded the integer endpoints inward to multiples
of the absolute scale after removing strict endpoints. It verified all
5,184 keys exactly once, no unknown or error rows and the expected replay
status on every row. Each engine receives a fresh clone. The timed call
excludes cloning and replay. Online and automatic calls receive a two
second timeout, direct conjunctive calls use their default limits.

| Domain | Inputs | SAT per engine | UNSAT per engine | Engines | Original SAT replays | Disagreements |
|---|---:|---:|---:|---:|---:|---:|
| Integer | 648 | 246 | 402 | 4 | 984 | 0 |
| Real | 648 | 306 | 342 | 4 | 1,224 | 0 |

The [raw rows](../../../bench-results/solver-review-20261212/a/linear.tsv.gz)
have SHA-256 `9670b6b1c34944311f5252f1cca3cf54ffd06770dd5d8f8901c9cc53b994c28f`.
The strictness mask uses bit zero for the lower and bit one for the upper
bound. SAT goes through check_model on the untouched arena. Enumeration
backs the UNSAT labels on this family only. These results do not show
pivot behavior, multivariate completeness or speed on held-out tasks.
The standalone executable used optimized rustc and the full release
solver and IR rlibs. For a fresh target, select the two rlibs reported
by the build. The source SHA-256 is
`1322d636f37234858b318864e640dd406fc771f57a8394077afd256e76a8c404`.

```sh
export CARGO_TARGET_DIR="$PWD/target"
scripts/cargo-serialized.sh build --release -p axeyum-solver --features full -p axeyum-ir
rustc --edition 2024 -O -L dependency=target/release/deps \
    --extern axeyum_solver=target/release/libaxeyum_solver.rlib \
    --extern axeyum_ir=target/release/libaxeyum_ir.rlib \
    bench-results/solver-review-20261212/a/linear.rs -o target/linear
target/linear >target/linear.tsv
```

| Identity and caller | Contract | Algorithm and representation | Control flow | Evidence | Tests and measurements | Decision |
|---|---|---|---|---|---|---|
| solver/lra.rs check_with_lia_simplex | Conjunctive integer atoms | Exact rational relaxation, integer tightening, cuts and branching | Search cap can decline | Integer enumeration and lifted assignment | 648 direct integer probes | No cut frequency or branch-depth attribution on this corpus. |
| Same, check_with_lra | Linear real conjunction | Fourier–Motzkin elimination pairs lower and upper bounds | Constraint growth guard. Default direct call supplies no deadline. | Rational replay and independent interval condition | 648 direct real probes | Small family does not stress elimination blowup. |
| solver/lia_online.rs and lra_online.rs | Linear atoms under Boolean structure | Map distinct atoms to propositional variables, maintain backtrackable theory state | Rebuild skeleton once per driver call. Decline if no theory atoms. | Source assignment replay | 648 per domain using online entry points | No cross-call reuse assumed. |
| solver/lia_theory.rs and lra_theory.rs | Corresponding CDCL(T) entry points | Boolean clauses and theory callbacks exchange implications and conflicts | Explicit config, default levers | Same original obligations | 648 per domain using cdclt | Explanations and learned clauses have no independent trace in this run. |
| solver/auto.rs check_auto | Original assertion vector | Preprocessing then automatic ladder | Normal selection, no forced engine | Same direct model check | 648 per domain using auto | Agreement does not establish the final decider. |
| solver/abv.rs check_with_array_elimination | Finite array observations | Counted eager elimination and projected values | Pass remaining deadline to backend | Complete assignment then project_replay_build | Read/write, const defaults, aliasing, disequality | Nested and recognizer-specific completeness remain open. |
| Same, check_qf_abv_lazy | BV arrays | Eager read-over-write then abstract selects and refine congruence | Direct backend on absence of arrays | Original query retained for projection | Separate array suites below | No claim of a per-route count on shared tests. |
| solver/datatype_elim.rs | Explicit constructor terms | Simplify tests and selects before deciding residual | Remaining datatype content enters native path | Transfer relies on simplifier | datatype_elim and datatype_solve_path | Prose about blanket Unsupported is stale. |
| solver/datatype_native.rs | Nonrecursive or partially expanded recursive fields | Projected tags and fields. Inexact equality tries restriction for SAT then relaxation. | Restriction UNSAT cannot transfer. Native replay uses simplified assertions at this boundary. | Recursive disequality and conflicting tester controls | datatype_native and datatype_int_fields | Original-to-simplified equivalence and wrong-constructor interpretation remain separate obligations. |
| solver/nia_square.rs high-degree equality | Single integer polynomial, bounded coefficient size | For nonzero constant enumerate signed divisor pairs through square root. Test zero separately. | Checked arithmetic failure declines | Exact polynomial evaluation of candidate roots | nia_square, nia_polynomial and nia_quadratic | No transfer from a failed bounded witness search. |
| solver/evidence.rs produce_nra_sos_evidence | Eligible polynomial contradiction | Generate SOS certificate and attempt Lean reconstruction separately | No certificate declines. Reconstruction failure can leave certificate only. | negated_le_goal_engages_sos_certificate checks returned evidence against input | Nine nra_sos tests took 37.58 s together under load | Combined duration cannot be attributed to decision alone. |

The [42-suite log](../../../bench-results/solver-review-20261212/a/ground.log.gz)
retains 496 passing tests with no ignored tests. The suite-name groups
are arrays 12, datatypes 38, EUF 14, LIA 38, LRA 52, NIA 116, NRA 172,
UFLIA 33 and UFLRA 21. A test may accept Unknown or exercise more than
one engine. These are regression counts, not decisive-verdict counts.
Run the following with the same release configuration.

```sh
scripts/cargo-serialized.sh test --release -p axeyum-solver --features full --no-fail-fast --test array_scenarios --test array_valued_uf_online --test arrays --test datatype_elim --test datatype_int_fields --test datatype_native --test datatype_solve_path --test euf_egraph_diff --test euf_online_arith_atoms --test euf_real --test lia --test lia_dpll --test lia_gomory --test lia_online --test lia_simplex --test lra --test lra_online --test lra_opaque_real_apps --test lra_warm_screen_2132 --test nia_algebraic_refutation --test nia_commutativity --test nia_deadline --test nia_divmod_linearize --test nia_ground_consistency --test nia_iand_bounded_blast --test nia_polynomial --test nia_quadratic --test nia_real_relaxation --test nia_square --test nia_tiny_witness --test nra --test nra_algebraic_witness --test nra_census_levers --test nra_fbbt_route --test nra_interval_refutation --test nra_no_hang --test nra_point_lemma_abstraction --test nra_real_root --test nra_sos --test nra_square_equals_negative --test uflia_online --test uflra_online -- --test-threads=4
```

## Pause point at e0a8bac67

A second build and run of the linear driver reproduced every non-timing
column. The 42 ground suites and the linear probes above are separate
populations and must not be added to the solver totals.

The system journal recorded memory exhaustion in the 24 GiB test scope
during the kernel runs. The first 18 completed single-threaded batches of
the retry reported 863 passes and one ignored test. This is a checkpoint
only. Reconcile the remaining test names against the kernel binary's
`--list` before claiming full coverage.

Resume with the unfinished sections 3–6 listed above. One specific lead
for the FP review is the unchecked `exp + sig` in `TermArena::fp_from_bits`
and sort validation in `axeyum-ir/src/arena.rs`. Compare debug and release
behavior at the u32 boundary and check component minima against the value
constructors. This concern is unverified and has no fix in this checkpoint.
Lane C owns the combined inventory and integration.

### Floating-point width admission in the typed IR

The pause-point lead reproduced in debug. Casting a three-bit operand
with exponent `u32::MAX` and significand 4 panicked on addition. The
same arithmetic can wrap to three in release. A shared validator now
rejects overflow, components below two, and sums above 65,536 bits
before building a cast, declaring a symbol or UF signature, or using
a float as an array component. The constant-array constructor
now validates its supplied index sort as well. The regression uses
minimum, standard single-precision and maximum-width controls.
See [ADR-8456](../../research/09-decisions/adr-8456-validate-floating-sort-widths.md).

The SMT-LIB indexed `to_fp` reinterpretation also added the two widths
before entering the IR. It now leaves width validation to the same cast
builder while still requiring a bit-vector operand. The parser controls
reject overflowing widths, invalid components and a mismatched operand,
and evaluate the minimum-width control to true.

Raw nested-array interning could also hide an invalid float behind a
structural ID. Interned sorts now record component validity once.
Typed admission rejects malformed inner formats and out-of-bounds
nested IDs, including in UF parameters and results. The valid nested
single-precision control still passes. Arena-local ID semantics are
unchanged.

The [release microbenchmark](../../../bench-results/solver-review-20261212/a/nested-admission.rs)
interned nested sorts with both edges sharing the prior node. It then
repeated 100,000 typed declarations of one name with that sort. Runs
used CPU 23 in baseline, candidate, candidate, baseline process order.
At depths 1, 64, 1,024 and 16,384, declaration medians were 1.42–1.45 ms
on baseline `4c4cb9888` and 1.53–1.61 ms on candidate `995b55a12`.
The roughly 0.1–0.17 ms difference applies to this hot loop. The
measured admission time did not grow with depth. At depth 16,384,
interning medians were 1.14 ms and 1.12 ms. Host load limits any speed
claim. The [80 observations](../../../bench-results/solver-review-20261212/a/nested-admission.tsv)
record separate intern and declaration spans. Compile the driver with
`rustc --edition 2024 -O -L dependency=target/release/deps
--extern axeyum_ir=target/release/libaxeyum_ir.rlib nested-admission.rs`
against each locked release build of `axeyum-ir`.

The combined branch also passed the existing feature scan test with
65 distinct shared array sorts and its expired-deadline control.

### Native bit-vector conditional follow-up

At `1030fdc4e`, the finite driver passed all 50 untouched inputs. The
ten previously translated files now enter the shared parser directly.
Each is UNSAT, with a DRAT recheck on the lowered original assertions
and rejection against an empty query. The source hash binds the
checker record to the input. Compared with the archived 50-input
measurement, all verdicts, distinct and expanded term counts, CNF
variable counts and clause counts matched. Those comparisons give no
wall-time estimate. The archive separates the new source admission
from the older translation records. See the
[native finite matrix](../../../bench-results/solver-review-c/joint/bvite-native/bv.json)
and [mode and proof evidence log](../../../bench-results/solver-review-c/joint/bvite-native/bv.tsv.gz).

### Difference-logic dispatch, shape admission and evidence

| Field | Production decisions | Evidence production and fallback admission |
|---|---|---|
| Identity and reachability | At `c8b0a25a2`, the full-feature automatic arithmetic ladder in `auto.rs` calls `dispatch_difference_logic` and `dl_online::try_check_qf_dl`. The route runs before the general arithmetic fallbacks. The direct route probe also exposes the same engine. | `evidence.rs` first tries `dl_conjunctive_farkas_report`, then the size-gated `dl_decided_report`. Separately, `dpll_lia::oversized_admission_probe` uses `is_difference_logic_shape` to avoid redundant numeric search before a general LIA fallback. |
| Contract | The surviving query must use Bool plus one numeric sort. Every accepted relation normalizes to a difference bound with unit coefficients. The collector validates the Boolean skeleton and refuses non-unit coefficients, arbitrary products, mixed Int/Real, unrelated sorts and UF application. Real denominators and arithmetic overflow are checked before edges are admitted. | A conjunctive certificate covers a rederived negative cycle over source relations. Boolean combinations can require theory lemmas at the propositional level. A checked propositional closure does not certify the meaning of those lemmas. |
| Algorithm and representation | The admission pass deduplicates terms with a hash set and an explicit stack. Normalization creates registered theory atoms and equality gates. The incremental graph maintains active edges and feasible potentials, and the SAT core drives a Boolean trail whose theory edges are retracted on backtrack. Graph work depends on vertices, active edges, and propagated constraints, beyond source term count. | The evidence front door uses a scratch arena after numeric admission. Its evidence path separately accounts for DRAT closure and theory lemmas. The LIA shape check currently calls the full scan with no deadline, even though the scan may allocate an internal zero vertex and normalized gates before declining. |
| Control flow | A lifted-term feature scan excludes nonnumeric queries before the second DAG walk. Admission, encoding and search use the probe budget with a bounded reserve for fallback. Declines and unknowns fall through, while decisions return immediately. An exact lifting or replay failure becomes unknown. | The scratch arena moves back to the caller only when evidence succeeds. The large Boolean proof route records native CDCL(T) artifacts during its own attempt and otherwise falls back. The LIA shape preflight keeps the original refusal when its follow-up probe does not decide. |
| Results and evidence | SAT reconstructs graph potentials, fills Boolean leaves and replays the original assertions. The decision path verifies theory conflict explanations before learning them. It reports a verdict independently of the evidence rendering path. | Farkas replay rechecks the exact original relations. The large Boolean case can return bare UNSAT with an explicit trust step. Preserve that distinction in coverage and feedback. |
| Tests and measurements | The 52-test release subset covered strict versus non-strict cycles, integer tightening, real strictness, admission timeout, a 100,000-node Boolean spine and the direct entry counter. The typed BV control removed one probe call. Int and Real difference-cycle controls still enter once and decide UNSAT. | Verified and nonnegative-cycle rejection tests cover the Farkas boundary. The focused suite includes large Boolean and conjunctive evidence controls. The pending paired comparison concerns overall solve cost and category parity. |
| Decision | Retain the cheap feature gate subject to full regression parity. The call count measures eliminated work without interpreting a trace interval as exclusive time. | Audit allocation and deadline spill in the LIA shape preflight before changing it. Rework the scan interface only if the measured benefit justifies a separate read-only analysis path. |

The direct scanner control at `c8b0a25a2` used `2x = y` over
integers. Three calls on one arena all declined. The first interned
two inequality nodes and one internal zero symbol. Later calls
reused the nodes and added another internal zero symbol each. The
LIA preflight invokes the same scanner and does not isolate these
allocations. The evidence producer uses a scratch arena. This
control establishes that the declined path mutates the arena.
Its wall-time and memory impact on actual LIA workloads is open.

The [221-input parity sweep](../../../bench-results/solver-review-c/joint/hardware-routing/nonnumeric-probe-regression.jsonl.gz)
at `bd3a42c26` matched every baseline path, source digest, solve
category and individual trial's verdict and replay disposition.
It retained 65 flat SAT replays, seven source-word SAT replays,
101 UNSAT decisions in the solve-only diagnostic, 31 errors and
17 unknowns. The [feedback comparison](../../../bench-results/solver-review-c/joint/hardware-routing/nonnumeric-probe-feedback.json)
found no contradiction or replay failure.

The candidate still labels `dl-online` the longest recorded segment
in 158 traced QF_BV decisions, versus 159 at baseline. The direct
counter separately demonstrates that the route is skipped when the
lifted query contains no numeric terms. The segment includes preceding
dispatch work, so its duration cannot establish the probe's own cost
or an end-to-end speedup.

### Checked modular distributivity

[ADR-8466](../../research/09-decisions/adr-8466-check-one-layer-bit-vector-distributivity.md)
adds a single-layer term identity for typed BV multiplication and
addition. The [release repeat](../../../bench-results/solver-review-c/joint/generated-routing-holdout/distributivity-replay.json)
decided all three original timeouts and checked the original sources.
The 101 pinned UNSAT replays retained their proof kinds and trust
flags. The 221-input solve sweep matched all verdict and replay
dispositions. The comparison covers the measured distributivity
shape and leaves the default eager versus lazy routing policy intact.

## Linear arithmetic admission and legacy fallback

| Field | Review at `1ca7c3be1` |
|---|---|
| Identity | `axeyum-solver/src/dpll_lia.rs` exposes `check_with_arith_dpll` and the LIA alias. The automatic arithmetic ladder, mixed array/BV handling and string arithmetic use this path. The separate certificate entry builds with certificate mode enabled. |
| Contract | The lazy Boolean skeleton admits linear integer, real and combined arithmetic. The online probe targets integer atoms. Unsupported operations and potentially zero divisors require an explicit semantic encoding. Nonlinear integer products skip the online probe. |
| Representation | The preflight builds a typed Boolean abstraction, prop variables, source assertion mappings and initial bound lemmas. The online probe builds its own Boolean encoding for native CDCL(T). The legacy fallback currently builds the preflight representation again. Its SAT rounds retain exact theory lemmas and use simplex-based arithmetic checks. |
| Control flow | The admission boundary compares arithmetic atom and CNF variable counts. Oversized non-difference-logic cases keep a bounded online probe. Other admitted cases give the online probe a fraction of the remaining deadline and give the legacy path the remaining time after that probe. A deadline exhausted in preflight exits before search. |
| Evidence | The online SAT path reconstructs its integer and Boolean values and replays the source assertions. The legacy builder records the propositional skeleton and theory lemmas for the certification path. The ordinary verdict path and subsequent source certificate report have distinct costs. |
| Tests and measurements | All 53 arithmetic DPLL unit tests passed, including an expired-admission control and an untimed refutation on the same input. The [221-input repeat](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-arith-admission-pairs.jsonl.gz) preserved every trial's verdict and replay fields. |
| Decision | Keep the shared deadline. Inspect the online encoder's setup clock and preflight construction reuse separately. Preserve source replay, boundary selection and certificate-mode semantics when changing either. |

The [paired analysis](../../../bench-results/solver-review-c/joint/small-array-source-replay/arith-admission-paired-delta.json.gz)
matches 884 trial slots at `bdff00d8b` and `1ca7c3be1`. It finds
752 joint decisions, zero disagreements and zero late decisions.
On `arith_prp-13-24`, overshoot dropped from 33.89–44.55 ms to
10.97–12.35 ms over four trials. The total over-budget count moved
from 12 to 13. The extra trial was an untraced
`unguarded_recurrence_nonneg` run at 3.001 s. The four-worker timing
isolates neither host contention nor whole-corpus causal speedup.

The [online LIA repeat](../../../bench-results/solver-review-c/joint/small-array-source-replay/online-lia-paired-delta.json.gz)
at `1e66194a1` includes atom discovery and Boolean encoding in the
online search budget. All 102 targeted tests and full-feature solver
library Clippy passed. The [221-input sweep](../../../bench-results/solver-review-c/joint/small-array-source-replay/integrated-online-lia-pairs.jsonl.gz)
preserves all 884 verdict and replay observations at `1ca7c3be1`.
The arithmetic fixture overshoots by 6.76–12.00 ms across its four
trials. Across all inputs, 16 trials exceed the deadline versus 13
before. Diagnostic PAR-2 changes from 0.932 to 0.938 s. This measurement
does not establish an overall speed improvement.

## Shared CDCL(T) protocol and remaining cycles

At `533c86240`, moving the shared theory protocol out of EUF reduced the
largest production module cycle from 43 modules and 141,526 lines at
`b3d680cbe` to 31 modules and 97,137 lines. The interface itself has no
outgoing solver-module edges in the scan. The module graph ratchet still
exceeds its 58,215-line baseline. The [graph summary](../../../bench-results/solver-review-c/joint/small-array-source-replay/cdclt-interface-graph.json)
records the component membership and evidence-layer dependencies.

Removing one directed edge at a time from the measured graph ranks
`auto -> qinst_egraph` first by lines removed from the largest component.
Its simulated removal leaves 29 modules and 78,095 lines. Removing the
reverse edge alone leaves the current component intact. This is a graph
sensitivity result. The forward edge represents real portfolio calls to
quantifier instantiation, so work on this boundary needs to preserve
both retry sites, their inherited budget, and source-derived certificates.
Moving a helper or hiding an import would leave the dispatch relationship
intact. Use the quantified retry-share, ground-session soundness and
decision/evidence parity controls when evaluating a candidate.

The follow-up scan at `42bb4793c` measures 97,183 lines in the largest
component. Relative to `b3d680cbe`, no module became cyclic and six
left the cycle set: `cdclt`, `lia_online`, `lia_theory`, `lra_theory`,
`mbp` and `native_cdclt`. All seven evidence-layer fan-out counts
match that parent. The theory component still contributes zero
incoming edges into the evidence layer. The repository's older
ratchet remains red and supplies the longer-term target.

### Difference-shape admission and the oversized arithmetic probe

[ADR-8506](../../research/09-decisions/adr-8506-budget-arithmetic-difference-shape-admission.md)
passes the arithmetic deadline through the shape recheck and the
optional pre-SAT rescue. Shape admission validates the existing
difference edges without installing the model's internal zero
symbol. Numeric equalities still intern comparison terms, so
classification keeps the same atom sharing and admission limit.

The [221-input presolve release archive](../../../bench-results/solver-review-c/joint/small-array-source-replay/presolve-final-release-pairs.jsonl.gz)
has 15 late unknown observations across four inputs. The largest excess is 20.62 ms
on the pinned arith_prp fixture. The reduced solve reports a
pre-SAT skeleton refusal followed by the bounded online LIA
driver's timeout. The Python wheel built at `885078025` reproduced
an unknown at roughly 3.012 s with a 3 s caller budget. That
measurement includes ingest and binding overhead and does not
isolate the shape scan or an unpolled search segment.

All 54 difference-logic and 54 arithmetic DPLL unit tests pass. The
admission control also verifies that an expired clock declines and
that the solver still installs its zero symbol on an untimed scan.

The [paired release repeat](../../../bench-results/solver-review-c/joint/small-array-source-replay/arithmetic-shape-deadline-repeat.json)
uses four fixed inputs and a baseline, candidate, candidate, baseline
order through the Python solve entry point. All 16 calls return unknown.
The largest arith_prp excess is 12.75 ms before and 12.82 ms after.
The two candidate arith_prp observations are 12.48 and 12.82 ms over
the caller budget. The change removes an unbudgeted classification
step and an arena side effect, with no observed improvement in the
largest overrun. Next isolate the online driver's search and cleanup
on arith_prp. Both decision-and-evidence integration tests and
full-feature solver library Clippy pass.

### Native theory callback deadline checks

[ADR-8507](../../research/09-decisions/adr-8507-poll-deadlines-around-native-theory-callbacks.md)
adds polls before a theory round, within long assertion batches,
and before propagation and final checking. The driver consumes
a returned propagation batch before yielding. This bounds when
new callbacks can begin and leaves the Boolean-only polling cadence
intact. A single callback still runs cooperatively.

The expired one-shot control observes no theory callbacks or proof
steps. Its untimed control reaches both unit assertions and returns
SAT. The incremental control retries the interrupted input and
reaches the final check on the untimed call.

The [paired release receipt](../../../bench-results/solver-review-c/joint/small-array-source-replay/native-theory-deadline-repeat.json)
records 16 unknown results over four inputs on the same caller budget.
The largest arith_prp excess is 14.07 ms before and
19.06 ms after. The repeat includes ingest and does
not isolate time spent in Boolean search, theory callbacks or cleanup.
All 77 native SAT unit tests pass, including one-shot expiry and
incremental retry. Node and Chromium each pass 32,937 Wasm checks,
and the playground passes 430.

### Reused terms for cold integer equality probes

[ADR-8508](../../research/09-decisions/adr-8508-cache-integer-equality-probe-terms.md)
interns at most two strict branches per tracked equality. The LP
fallback now uses the theory's owned arena for both directions and
for deletion-minimized reasons. Both strict branches must still
refute for a positive equality propagation.

All 31 online LIA and 11 counter tests pass. The cold-path control
refutes both branches under paired bounds, keeps a feasible branch
open under one bound, and observes zero scratch arena clones.

The [release receipt](../../../bench-results/solver-review-c/joint/small-array-source-replay/lia-equality-arena-reuse.json)
records all 16 deadline outcomes as unknown. The largest observed
arith_prp excess fell from 15.52 ms to 11.66 ms across the two
calls per build. This is a caller-wall measurement on the pinned
fixture. The 11-input regression slice matched six SAT with
successful source replay, four UNSAT, and one timeout. Node and
Chromium each passed 32,937 checks and the playground passed 430.

The three debugger snapshots formerly found cloning or destruction
inside the cold equality probe. The candidate snapshots land in
simplex work. The cold LP entry passes no deadline to collection or
simplex, which leaves each probe free to finish after the outer
deadline. The snapshots identify a path for follow-up and do not
estimate time attributed to that path.

### Deadline through the cold LP probe

[ADR-8509](../../research/09-decisions/adr-8509-budget-cold-integer-relaxation-probes.md)
passes the online LIA deadline to the cold LP collector and simplex.
Both the ordinary and opaque-application relaxation decline on an
expired deadline. The untimed control still refutes the same
contradictory bounds. All four LP relaxation tests, 31 online LIA
tests and full-feature solver library Clippy pass.

The [paired release receipt](../../../bench-results/solver-review-c/joint/small-array-source-replay/lia-cold-lp-deadline-repeat.json)
records 16 unknown outcomes over four inputs. The largest arith_prp caller-wall
excess was 14.14 ms before and 11.52 ms after.
The 11-input LIA regression slice preserves all categories and all six
SAT models replay. Node and Chromium each pass 32,937 runtime checks,
and the playground passes 430.
