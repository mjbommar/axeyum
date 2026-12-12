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
A whole-file audit remains open across the eleven owned crates and the
shared solver. Alternate CDCL policies, XOR, PB, MaxSAT, cubes, theory
combinations, CAS, optimization, induction, Horn, synthesis, interpolation
and search families still need individual caller and evidence records.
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
