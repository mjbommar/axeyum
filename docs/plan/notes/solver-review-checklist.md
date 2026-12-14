# Complete SAT, SMT and reasoning stack review checklist

**Status — open.** Inventory dated 2026-12-12 and anchored at `400fcfa53`. Every box starts open, including areas with earlier fixes. The [earlier review](solver-architecture.md) supplies leads and measurements. A passing suite, a benchmark improvement or a module name alone cannot close a review item.

Review evidence and current denominators are in the [solver review record](solver-review-record.md).
See the [A, B and C lane assignments](solver-review-lanes.md) for ownership, first tasks and handoffs. The [C evidence review](solver-review-c.md) distinguishes source replay from proof export and residual checking.

**Objective.** Find where Axeyum loses correct answers, time, memory and checkable evidence. Account for every implementation, including alternate, disabled, experimental, direct-only, proof-only and unsupported paths. Finish the whole-system assessment before ranking architectural changes.

## Contents

- [1. Architecture and entry points](#1-architecture-and-entry-points)
- [2. Inputs, languages and sessions](#2-inputs-languages-and-sessions)
- [3. Shared representation, rewriting and planning](#3-shared-representation-rewriting-and-planning)
- [4. Boolean search and finite encodings](#4-boolean-search-and-finite-encodings)
- [5. Theory engines and combinations](#5-theory-engines-and-combinations)
- [6. Optimization, inference, search and verification](#6-optimization-inference-search-and-verification)
- [7. Models, proof and trust](#7-models-proof-and-trust)
- [8. Cross-cutting performance and reliability](#8-cross-cutting-performance-and-reliability)
- [9. Coverage, experiments and final plan](#9-coverage-experiments-and-final-plan)
- [10. Named inventories](#10-named-inventories)
- [11. Workspace file inventory](#11-workspace-file-inventory)

## How to use this document

1. Draw the system map in section 1. Use the inventories below to assign stable filenames and route names to each area. Expand every grouped item into individual entries in the review record.
2. For each implementation, complete the review record below. Trace at least one real caller to its result and checker. If no caller exists, document how that was established, including feature guards. Record prior work as partial until verified.
3. Reconcile the results with **both** route registries, the file inventory, the supported fragments, and actual input populations. Add anything missing before claiming coverage. Keep unresolved entries open.
4. Complete the measurement and decision sections last. Distinguish completion of the review from implementation of its recommendations.

### Required record for every implementation

| Field | Evidence required |
|---|---|
| Identity and reachability | Revision, crate, path, symbols, callers, build features, direct API, automatic and fallback routes. Classify production, optional, reference, experimental, test-only or unreachable. |
| Contract | Accepted sorts, operators and logic combinations, exact semantic restrictions, completeness in each direction, unsupported inputs and assumptions. Identify who validates those assumptions. |
| Algorithm and representation | Invariants, complexity in actual input parameters, dominant data structures, allocation and copying, indexing, sharing, recursion and lifetime across scopes. Compare alternatives on the same workloads. |
| Control flow | Admission conditions, ordering, bypasses, thresholds, budgets, state reuse, cancellation, restart, cleanup and every exit. Follow downstream calls and retries. |
| Results and evidence | SAT witness lifting and original-query replay, UNSAT explanation, certificate, independent check and kernel path where available. Record unknown, unsupported, invalid, timed out and unchecked separately. |
| Tests and measurements | Named controls, seeds, fixtures, oracle or independent check, counterexamples, performance evidence, uncertainty and untested cases. Use existing results only if they answer the question on a comparable revision. |
| Decision | Root cause, affected workload, severity, comparative cost, confidence, alternatives, recommended action or reason to retain, regression gate and link to evidence. |

Use one row per implementation and per distinct execution mode where behavior differs. Report reviewed / total for each inventory separately. Record missing functionality explicitly. A justified exclusion needs a path and reason. An unresolved assumption or unverified finding remains open.

## 1. Architecture and entry points

- [ ] Map the crate dependency graph and runtime calls from input through rewriting, planning, solving, model lifting, proof generation, checking and consumers. Mark ownership, mutation, copying, serialization, trust and resource boundaries.
- [ ] Trace DIMACS, direct typed IR, SMT-LIB single query, session, incremental solver, proof, optimization, verification, CLI, benchmark, Python and browser calls. Compare equivalent queries across all applicable doors.
- [ ] Enumerate public re-exports, backend and theory trait implementations, adapters, private deciders, specialized fast paths, generated code, macros, examples, scripts and external processes. Identify duplicate engines, orphan code and routes reached only under flags.
- [ ] Compare default QF_BV, full, no-default, Z3, static Z3, bench internals, native, WebAssembly, debug, release, MSRV and stable builds. Check build-time exclusions, platform clocks, stack limits, linking and deployability.
- [ ] Review `SolverBackend`, solver façade, capability negotiation, model preferences, result types, unknown reasons, error conversions and all trust levels. Check how callers handle a decline, late result, partial answer or cancellation.
- [ ] Trace eager pure Rust, lazy BV abstraction, auto and oracle strategies. Compare sequential and concurrent portfolios, result arbitration, determinism, budget division, worker cleanup and disagreement handling.
- [ ] Inspect every backend including SatBvBackend, LazyBvBackend, PblsBackend, Z3Backend, ArithDpllBackend, UfliaDpllBackend, DeclaredSortEufBackend and benchmark adapters. Include direct SAT APIs and solvers outside this trait.
- [ ] Map the research decisions, foundational DAG, support matrix, configuration registry and user-facing claims to current code. Identify superseded designs and undocumented behavior.

## 2. Inputs, languages and sessions

- [ ] Check SMT-LIB versions, dialects, declared versus inferred logic, missing logic, unsupported constructs and feature combinations against the standard and actual corpora. Build a command × sort × operator × logic coverage table.
- [ ] Inspect byte handling, comments and line endings, quoting, escapes, Unicode, numerals, indexed names, attributes, tokenization, S-expressions, depth guards, large lists, streaming, traversal and diagnostic locations.
- [ ] Review sort aliases, overloaded functions, polymorphism, coercions, arrays, datatypes, definitions, recursive definitions, macros, parallel let bindings, shadowing, quantifier binders and capture avoidance.
- [ ] Audit every command match arm, including parsed but ignored commands, directives, nonstandard extensions and errors. Trace options, info, logic, echo, exit, optimization commands, output order and protocol status.
- [ ] Exercise assertions before and after checks, no checks, multiple checks, push/pop, reset, reset-assertions, scoped declarations, named assertions, assumptions and stale results. Cross these with bounded, fallback and error paths.
- [ ] Validate get-model, get-value, get-assertions, get-assignment, get-info, get-option, objectives, unsat cores, unsat assumptions, proof requests and explicit unsupported replies. Check model availability against the exact active query.
- [ ] Review source summaries, desugaring, encoding guards, source depth, bounded completeness, translation retries and reused facts. Confirm a source decision cannot see future constraints or solve an empty lowered view.
- [ ] Compare parser, writer and external round trips for terms, commands, values and evidence. Check DIMACS input/output, clause and variable counts, malformed files, empty formulas and symbol maps.

## 3. Shared representation, rewriting and planning

- [ ] Audit term and sort identity, interning, arena boundaries, symbol freshness, function signatures, structural hashing, equality, traversal order, cache validity, clone costs and memory reclamation. Quantify distinct DAG nodes versus expanded occurrences.
- [ ] Check every IR operator and value representation against typing, folding, evaluator, rewriting, lowering, model, writer and proof rules. Include unrepresentable and unsupported values.
- [ ] Inspect signedness, machine overflow, wide integers, rational normalization, big-number fallback, algebraic roots, exact comparisons, rounding and interval enclosures. Test degenerate and underspecified operations.
- [ ] Review query roles, assertion identities, provenance, assumptions, partitioning, dependency slicing, dropped constraints, replay failures, query plans and reconstruction of removed symbols.
- [ ] Inspect each rewrite contract, pass order, termination, fixed points, duplication, simplification cost and proof obligations. Cover canonicalization, alpha conversion, propagation, substitution, solve-eqs, inversion and unconstrained elimination.
- [ ] Trace specialized lowerings for functions, arrays, datatypes, quantifiers, BV, integer blast and div/mod. Check side conditions, generated constraints, bounds, lift maps and preservation of cores and interpolant partitions.
- [ ] Review feature scans, route ownership, admission, nested calls, fallthrough, duplicate work, branch ordering, fast-path guards and phase counters. Reconcile logical fragments with actual route selection and terminal unknowns.

## 4. Boolean search and finite encodings

- [ ] Inspect Boolean simplification, AIG structural hashing, polarity, balancing, gate reuse, constant propagation, cones of influence and lowering from shared terms.
- [ ] Inspect Tseitin encoding, root polarity, auxiliary variables, literal identity, duplicate clauses, origin maps, estimated versus emitted size, absolute ceilings and preallocation. Check SAT model projection and proof lifting.
- [ ] Audit native CDCL storage, literal packing, binary implications, watch lists and blockers, propagation cost, assignment trail, reason lifetime, decision levels, conflict analysis, asserting clauses, backjumping and minimization.
- [ ] Inspect branching, variable and clause activity, phase saving, restarts, glue, clause reduction, compaction, deletion, garbage collection and locality. Check for stale references and nondeterministic tie-breaking.
- [ ] Evaluate preprocessing and inprocessing, simplification, subsumption, variable elimination, vivification, decomposition, probing, pass budgets, reconstruction, proof logging and incremental safety.
- [ ] Check native XOR extraction, GF(2) elimination, matrix representation, propagation, DPLL, CDCL integration, search, explanations, fallback and XOR proof routes. Include dependent, contradictory and mixed CNF systems.
- [ ] Inspect incremental SAT and CNF, assumptions, selectors, failed cores, learned clause reuse, retained trails, phase hints, duplicate assertions, contradictory assumptions, scopes and interrupted resumes.
- [ ] Review cube generation, cover correctness, decomposition, parallel search, symmetry, coloring, job scheduling, distributed ledgers, deterministic seeds, unvisited cubes and end-to-end certificates.
- [ ] Audit cardinality, weighted-at-most and pseudo-Boolean encodings, local search, MaxSAT and weighted MaxSAT. Check overflow, infeasible hard constraints, empty objectives, weights, optimality and distinctions between heuristic and exact outcomes.

## 5. Theory engines and combinations

### Bit-vectors and floating point

- [ ] Check eager and lazy bit-blasting, abstraction and refinement, miter construction, finite enumeration, width inference, sharing, word-level simplification and incremental lowering.
- [ ] Audit all signed and unsigned arithmetic, comparisons, shifts, rotates, concatenation, extraction, extension, division and remainder by zero, overflow, one-bit and very wide values, conversions to and from integers and BV quantification.
- [ ] Inspect FP format builders, interchange bits, all rounding modes, NaNs, infinities, signed zeros, subnormals, equality, arithmetic, FMA, square root, remainder, conversions and partial-operation semantics. Compare source shortcuts with exact lowering and oracle checks.
- [ ] Review mixed FP/BV/array/function routes, unusual formats, expression growth, symbolic rounding modes and replay of bit-level witnesses as original FP values.

### Equality, combinations, arrays and structured data

- [ ] Review congruence closure, union-find, parent indexing, signatures, rebuilds, explanation graphs, constant conflicts, proof checks, backtracking, equality propagation and Bool-valued predicates.
- [ ] Compare direct congruence, Ackermannization, lazy blocking, offline e-graph, online EUF, finite-model and uninterpreted-sort encodings. Audit pair growth, conflict quality, function table defaults, finite cardinalities and SAT replay.
- [ ] Compare legacy and native CDCL(T) engines. Inspect theory literal registration, propagation queues, reasons, conflict clauses, backtracking synchronization, final checks, restarts and interruption.
- [ ] Inspect shared-term discovery, purification, arrangements, care sets, equality exchange, model amalgamation and finite-domain assumptions. Include UF with BV, integers, reals, mixed arithmetic, nonlinear arithmetic, arrays and datatypes.
- [ ] Review array elimination, select/store, constant arrays, read-over-write, extensionality and diff witnesses, index/value domains, nested arrays, finite expansion, aliasing, lazy refinement, retained rows and functional models.
- [ ] Inspect standalone array recognizers and certificates for binary search, FIFO, memcpy, sorting, swapping, write chains and structural projections. Test near misses and ensure the general path remains reachable.
- [ ] Audit enum, record, algebraic and recursive datatype semantics, disjointness, injectivity, exhaustiveness, testers, selectors on wrong constructors, acyclicity, native versus eliminated representations, parametric and mutually recursive cases.
- [ ] Inspect sets, cardinality, finite fields, finite universes, modular arithmetic, inverses, field assumptions, finite quantifier expansion, pigeonhole reasoning and any unsupported infinite-domain cases.

### Arithmetic

- [ ] Review integer and real difference logic graphs, negative cycles, strict bounds, incremental propagation, explanations and fallback to general arithmetic.
- [ ] Compare exact LRA, simplex, warm tableau, online theory and lazy DPLL paths. Measure row sparsity, coefficient growth, pivot choice, degeneracy, cycling, strict inequalities, equalities, conflicts and Farkas certificates.
- [ ] Inspect LIA normalization, GCD and Diophantine tests, interval bounds, branch-and-bound, cuts, integrality, incremental state, mixed integer/real relaxation and bounded encodings. Test negative operands, div/mod by zero and overflow.
- [ ] Trace NIA linearization, square reasoning, univariate solving, nonlinear relaxation, bit-width ladders and bounded-to-unbounded verdict conditions. Measure ineffective probes, widening, lost models and late fallback.
- [ ] Review NRA polynomial normalization, interval tightening, root isolation, cells, cylindrical decomposition, projection/lifting, nonlinear clause learning, algebraic witnesses, strictness, singularities and multivariate coupling.
- [ ] Review every specialized nonlinear certificate including SOS, Handelman, monomial bounds, products, even powers and zero products. Identify where search, exact certification and reconstruction differ.
- [ ] Audit combined LIRA, UFLIA, UFLRA, UFNIA, UFNRA and array arithmetic. Check actual route eligibility, fallback order, coercions, shared substitutions, model consistency and completeness limits.

### Strings, sequences and regular languages

- [ ] Compare packed encodings, adaptive widths, source witnesses, word equations, membership, online string theory, length arithmetic and widening. Measure repeated parses, duplicated facts, guards and transfer of SAT and UNSAT across bounds.
- [ ] Review concatenation, length, containment, prefix/suffix, substring, character access, index, replacement, code point and integer conversions, lexicographic order, Unicode and out-of-domain cases.
- [ ] Review word arrangements, classes, normal forms, cycles, splits, disequalities, inference, opaque atoms, branch sharing, derivation checks and witness replay.
- [ ] Inspect regex construction, symbolic predicates, derivatives, membership, complement, intersection, nullable loops, repetition bounds, witness search and state explosion. Check native sequence coverage separately.
- [ ] Test strings combined with arithmetic, regex, Boolean structure and incremental scoping. Include unsupported model requests and long inputs both before and after checks.

### Quantification and symbolic mathematics

- [ ] Review quantifier simplification, substitution, skolemization, triggers and patterns, guarded and vacuous cases, macro expansion, nested alternation and finite-domain enumeration. Check polarity and dependency of witnesses.
- [ ] Trace e-matching, e-graph instantiation, candidate indexing, duplicate suppression, fair scheduling, saturation, quantified session state, MBQI, model completion and finite-model search. Count generated, retained and useful instances.
- [ ] Inspect quantified Boolean, BV, integer, real, UF and datatype engines individually. Include universal validity, existential witnesses, equality partitions, counterexample covers, paired existentials, residue classes, induction and all specialized search/certificate pairs.
- [ ] Review Fourier–Motzkin, model-based projection and CAS quantifier elimination, elimination order, cell decomposition, exact witnesses, alternating quantifiers and explosion controls.
- [ ] Audit CAS producers reached from solver, proof and public APIs. Cover Boolean circuits, GF(2), polynomial and Gröbner methods, linear elimination, matrices, finite fields, number theory, algebraic numbers, geometry, real analysis and certified approximations.
- [ ] Classify remaining CAS search and proof-producing families including groups, homology, normal forms, symbolic sums, series, integration, transforms, combinatorics and statistics. Document whether each can participate in dispatch, support evidence or is standalone.

## 6. Optimization, inference, search and verification

- [ ] Check BV signed and unsigned, integer, real and mixed optimization. Separate feasible, optimal, unbounded, infeasible and incomplete results. Audit objective bounds, strict optima, overflow, box, lexicographic and Pareto semantics and witness recovery.
- [ ] Inspect Horn systems, recursion, fixed points, induction, invariant discovery, abstraction/refinement, termination conditions and independent validation of inductive models.
- [ ] Check transition unrolling, initial states, frame conditions, BMC, k-induction, IC3/PDR and interpolation-based model checking across BV, LIA and LRA. Replay traces and verify initiation, preservation and safety.
- [ ] Audit interpolants for propositional, BV, EUF, arithmetic and combined systems. Test entailment on the left, contradiction on the right and the shared vocabulary condition.
- [ ] Review abduction, hypothesis and counterexample minimization, core minimization, synthesis, symbolic execution, path merging and enumeration. Check candidate validity, minimality claims and search exhaustion.
- [ ] Trace search workloads including circuit synthesis, graph coloring, combinatorial families, scheduling, tensor and SIMD problems to SAT, covers and certificates. Inspect local, parallel and distributed execution.
- [ ] Trace verification and property macros, lowering from Rust/MIR, loop systems, directed fuzzing, reproductions, scenarios, machine and EVM semantics, concrete cross-checks, symbolic memory and cross-ISA evidence.

## 7. Models, proof and trust

- [ ] Follow assignments through every substitution, eliminated symbol, AIG/CNF binding, selector, default function value, array store, datatype tag, string slot and algebraic value. Compare model shrinking, partial completion, evaluation and serialization with the original active assertions.
- [ ] Audit proof-enabled and proof-disabled SAT, DRAT addition/deletion and RAT/RUP checks, backward trimming, LRAT elaboration and hints, proof resources, interpolation, Alethe and bit-blast miters. Track original formula identity through preprocessing and incremental assumptions.
- [ ] Review theory explanations, specialized certificates, checker independence, assumption dependencies, unsat cores, named labels and lifting. Test valid, malformed, truncated, tampered, mismatched and resource-exhausted evidence.
- [ ] Map every proof fragment and trust ID to producer, checker, residual assumptions, replay boundary, failure handling and consumer. Separate solver verdict, independently checked result, reconstructed theorem and kernel admission.
- [ ] Inspect Lean reconstruction for all theory families, proof-term sharing, universe and binder handling, reduction cost, declaration admission, axiom footprints, imported declarations and theorem reuse. Check the producer-to-library feedback path and inaccessible or unproved steps.
- [ ] Check portable artifacts, hashes, provenance, schema versions, worker isolation, replay tools and renderer claims. For checker changes require targeted negative controls in isolated snapshots with meaningful exit codes.

## 8. Cross-cutting performance and reliability

- [ ] Trace one absolute budget from parse through every nested solve, fallback, model, certificate and checker. Include compilation of encodings, cancellation latency, retry amplification, deadline spill, late results and partial state.
- [ ] Account for deterministic work limits, memory caps, stack overflow, watchdogs, allocation failure, subprocess limits, host contention and out-of-memory handling. Separate clean unknown from crash, kill and invalid input.
- [ ] Profile hot loops and structures per engine. Measure retained versus peak bytes, allocations, cache locality, hashing, dense versus sparse indexes, bitsets, arena copies, repeated scans, recursion, queue churn, synchronization and contention.
- [ ] Vary input size, width, depth, fanout, repeated subterms, density, coefficient size, increment count, pop depth, refinement rounds and proof length. Identify asymptotic failures separately from constant costs.
- [ ] Audit caches and warm state for key completeness, lifetime, invalidation, memory growth, stale explanations and cross-query contamination. Compare cold, warm, repeated, reordered and interrupted executions.
- [ ] Reconcile configuration defaults, environment overrides, hard-coded thresholds, randomness, telemetry, benchmark-only policies and unsupported feature combinations. Validate counters against independent observations and measure instrumentation cost.
- [ ] Check bindings, CLI, subprocesses, Python conversions, Wasm sessions, serialization and external oracles for lost distinctions, hidden fallback, platform-specific semantics or trust escalation.

## 9. Coverage, experiments and final plan

- [ ] Reconcile every row of `SUPPORT_MATRIX` and `CAPABILITIES` with parser behavior, actual IR semantics, solver decisions, model replay, proofs and kernel evidence. Include unsupported SMT-LIB logics and constructs even if absent from all local corpora.
- [ ] Enumerate every pinned population below, the official SMT-LIB logic and theory catalog for the version under review, and every actual logic or missing declaration in local inputs. Cross-check combinations omitted by single-theory tests.
- [ ] Include DIMACS SAT, UNSAT, XOR, incremental, optimization, proof-heavy, industrial and generated cases. Inventory `corpus/`, scenario workloads, public regression sets, user applications and frozen held-out families. Check duplicates, leakage, stale rows and selection bias.
- [ ] Review benchmark commands, revision provenance, host calibration, hardware, builds, limits, seeds, external solver versions, CLI options, process status, timeout enforcement and baseline freshness. Keep held-out inputs untouched until the comparison is fixed.
- [ ] Collect paired per-file and per-check records. Separate parse, type, plan, lower, solve, lift, replay, certify and check time. Preserve every attempted route, exclusive cost, reason for refusal and final outcome.
- [ ] Compare identical CNF against external SAT engines, equivalent theory queries against Z3 and cvc5, and small domains against exhaustive enumeration. Minimize disagreements and independently verify witnesses and refutations before counting gains.
- [ ] Report SAT and UNSAT separately, joint decisions, disagreements, unknown reasons, checkable evidence, crashes, timeouts, peak memory, paired latency distributions, PAR-2, throughput, gains and losses by family. Include negative results and machine variability.
- [ ] Run nonzero tests for default, full, relevant feature combinations, differential suites, corpus, incremental sessions, progress frontier, proof replay and workspace. Record failing and incomplete gates by revision. Follow the repository's [gate reference](../../contributor-guide/gate-commands-reference.md).
- [ ] Revisit earlier leads independently. Check source scope across all fallback paths, repeated IR traversal and cost estimation, offline versus online SAT reuse, validity subqueries versus final MBQI messages, proof deadlines and the stale comparison board.
- [ ] Produce a route graph, coverage table, measured loss breakdown, evidence gaps and risk register. Rank root causes by soundness first, then recoverable decisions, paired cost, memory, proof coverage and engineering effort. Include shared causes across engines.
- [ ] For each proposed change specify alternatives, dependencies, target workloads, data structure or algorithm changes, semantics, evidence route, expected impact, counterexamples, comparison protocol, acceptance threshold and rollback conditions. Identify which need ADRs.
- [ ] Recount all inventories at the review revision. Publish unresolved items, exclusions with reasons, and numerator and denominator for each claim. **Do not mark the whole review complete while any route, implementation or required record is unaccounted for.**

### Wasm integration review

- [ ] Reconcile the [Wasm handoff](wasm-roadmap-2026-12-12.md) with the merged paths below. Trace typed arrays, sequences, floating point, algebraic values, named functions, SMT-LIB export and compound equality through admission, construction, solve, serialization and replay.
- [ ] Check the same original queries on native, Wasm, Node and browser targets. Track runtime bundle hashes, source revisions and per-operation resource limits. Keep historical measurements separate from validation of this merge.

## 10. Named inventories

Each name in a grouped row needs its own disposition. Check the row only when every member has a record. Enumerations are starting points. For example, `uf-routes` contains several actual solvers, and script keywords can be accepted without constructing a `ScriptCommand`. Trace those branches too.

### Dispatch and trace labels

Source authorities are `DispatchRoute` in `auto.rs` and `Route::ALL` in `route_trace.rs`. Check the guard, ownership, calls, fallback and reported outcome for each label.

- [ ] `datatype-elim` (DatatypeElim)
- [ ] `datatype-native` (DatatypeNative)
- [ ] `lira-dpll` (LiraDpll)
- [ ] `uf-nra` (UfNra)
- [ ] `nra` (Nra)
- [ ] `uf-arith-overbound-probe` (UfArithOverboundProbe)
- [ ] `bv2nat-blast` (Bv2NatBlast)
- [ ] `int-linear-refuters` (IntLinearRefuters)
- [ ] `uf-routes` (UfRoutes)
- [ ] `abv-online-cdclt` (AbvOnlineCdclt)
- [ ] `array-fast-path` (ArrayFastPath)
- [ ] `qf-bv` (QfBv)
- [ ] `probe` (Probe)
- [ ] `fd:parse` (FdParse)
- [ ] `fd:word-only-fallback` (FdWordOnlyFallback)
- [ ] `fd:source-fp-prefix` (FdSourceFpPrefix)
- [ ] `fd:source-string-entry` (FdSourceStringEntry)
- [ ] `fd:source-string` (FdSourceString)
- [ ] `fd:dispatch` (FdDispatch)
- [ ] `fd:string-gate` (FdStringGate)
- [ ] `fd:source-string-semantic-unsat` (FdSourceStringSemanticUnsat)
- [ ] `fd:word-route` (FdWordRoute)
- [ ] `fd:online-string` (FdOnlineString)
- [ ] `fd:membership` (FdMembership)
- [ ] `fd:lex-order` (FdLexOrder)
- [ ] `fd:length-lia` (FdLengthLia)
- [ ] `fd:source-string-sat-probe` (FdSourceStringSatProbe)
- [ ] `fd:bounded-completeness-unsat` (FdBoundedCompletenessUnsat)
- [ ] `q:ground-subset` (QGroundSubset)
- [ ] `q:bool-skeleton` (QBoolSkeleton)
- [ ] `q:checked-fast-path` (QCheckedFastPath)
- [ ] `q:skolem-qf` (QSkolemQf)
- [ ] `q:valid-universal-qf` (QValidUniversalQf)
- [ ] `q:vacuous-universal-qf` (QVacuousUniversalQf)
- [ ] `q:eq-partition` (QEqPartition)
- [ ] `q:unsat-universal` (QUnsatUniversal)
- [ ] `q:fourier-motzkin` (QFourierMotzkin)
- [ ] `q:forall-exists-witness` (QForallExistsWitness)
- [ ] `q:finite-expansion` (QFiniteExpansion)
- [ ] `q:uf-fmf-probe` (QUfFmfProbe)
- [ ] `q:mbqi-quick` (QMbqiQuick)
- [ ] `q:egraph` (QEgraph)
- [ ] `q:mbqi` (QMbqi)
- [ ] `q:uf-fmf-full` (QUfFmfFull)
- [ ] `q:nat-induction` (QNatInduction)
- [ ] `q:timeout` (QTimeout)

### Construct (11) in `axeyum-solver/src/auto.rs`

- [ ] `Real`, `Int`, `BvOrFloat`, `Datatype`, `Function`, `UninterpretedSort`
- [ ] `Array`, `NonBvArray`, `NonBoolBvArray`, `NestedArray`, `WideInt`

### CheckResult (3) in `axeyum-solver/src/backend.rs`

- [ ] `Sat`, `Unsat`, `Unknown`

### UnknownKind (7) in `axeyum-solver/src/backend.rs`

- [ ] `Timeout`, `ResourceLimit`, `MemoryLimit`, `NodeBudget`, `EncodingBudget`, `Incomplete`
- [ ] `Other`

### BitLoweringMode (3) in `axeyum-solver/src/backend.rs`

- [x] `Eager`, `DemandSliced`, `RangeSliced`

### ModelPreference (3) in `axeyum-solver/src/backend.rs`

- [x] `Any`, `PreferZero`, `LeastUnsigned`

### RouteOutcome (3) in `axeyum-solver/src/route_trace.rs`

- [x] `Probe`, `Decided`, `Declined`

### DeclineReason (6) in `axeyum-solver/src/route_trace.rs`

- [ ] `Unsupported`, `UnsupportedDetail`, `NotApplicable`, `Budget`, `Incomplete`, `VerifierRejected`

### Budget (10) in `axeyum-solver/src/route_trace.rs`

- [ ] `NiaRelaxationSliceExpired`, `NiaRefinementRoundCapReached`, `SquareCoefficientGuardExceeded`, `IntBoxEnumerationCapExceeded`, `Other`

- [ ] `Timeout`, `ResourceLimit`, `MemoryLimit`, `NodeBudget`, `EncodingBudget`

### VerifierRejected (11) in `axeyum-solver/src/route_trace.rs`

- [ ] `MbqiCandidateUnchecked`, `CoercionRelaxCouplingFailed`, `Backend`, `MbqiQuickReplayFailed`, `CasNormalFormDisagreement`, `CasDivisibilityCertificateFailed`
- [ ] `CasIdealCombinationFailed`, `NiaRelaxationReplayFailed`, `NiaRefinementNoNewLemma`, `SquareWitnessReplayFailed`, `RealRelaxationSatDoesNotTransfer`

### UnsupportedDetail (5) in `axeyum-solver/src/route_trace.rs`

- [ ] `Backend`, `IngestRefusal`, `OwnershipInconsistency`, `QuantOwnershipDecline`, `QuantOwnershipInconsistency`

### SMT-LIB command keywords

Check all explicit `parse_command` branches, including refusals, against source-only recovery and execution. Also inventory commands introduced or removed by desugaring, recursive definitions, extensions and missing commands.

- [ ] `set-logic`, `set-info`, `set-option`, `echo`, `exit`
- [ ] `get-info`, `get-option`, `get-model`, `get-value`, `get-assignment`, `get-assertions`
- [ ] `get-proof`, `get-unsat-core`, `get-unsat-assumptions`, `get-objectives`
- [ ] `assert`, `check-sat`, `check-sat-assuming`, `maximize`, `minimize`
- [ ] `push`, `pop`, `reset`, `reset-assertions`
- [ ] `declare-fun`, `declare-const`, `declare-datatype`, `declare-datatypes`, `declare-sort`
- [ ] `define-fun`, `define-const`, `define-sort`

### ScriptCommand (17) in `axeyum-smtlib/src/parse.rs`

- [ ] `Assert`, `Push`, `Pop`, `CheckSat`, `CheckSatAssuming`, `ResetAssertions`
- [ ] `GetAssertions`, `SetLogic`, `SetOption`, `GetModel`, `GetValue`, `GetUnsatCore`
- [ ] `GetProof`, `GetOption`, `Echo`, `UnansweredOutput`, `Accepted`

### Sort (10) in `axeyum-ir/src/sort.rs`

- [ ] `Bool`, `BitVec`, `Array`, `Int`, `Real`, `RoundingMode`
- [ ] `Datatype`, `Uninterpreted`, `Float`, `Seq`

### TermNode (8) in `axeyum-ir/src/term.rs`

- [ ] `BoolConst`, `BvConst`, `WideBvConst`, `IntConst`, `WideIntConst`, `RealConst`
- [ ] `Symbol`, `App`

### Op (82) in `axeyum-ir/src/term.rs`

- [ ] `BoolNot`, `BoolAnd`, `BoolOr`, `BoolXor`, `BoolImplies`, `BvNot`
- [ ] `BvAnd`, `BvOr`, `BvXor`, `BvNand`, `BvNor`, `BvXnor`
- [ ] `BvNeg`, `BvAdd`, `BvSub`, `BvMul`, `BvUdiv`, `BvUrem`
- [ ] `BvSdiv`, `BvSrem`, `BvSmod`, `BvShl`, `BvLshr`, `BvAshr`
- [ ] `BvUlt`, `BvUle`, `BvUgt`, `BvUge`, `BvSlt`, `BvSle`
- [ ] `BvSgt`, `BvSge`, `Eq`, `Ite`, `BvComp`, `Extract`
- [ ] `Concat`, `ZeroExt`, `SignExt`, `RotateLeft`, `RotateRight`, `Select`
- [ ] `Store`, `ConstArray`, `IntToReal`, `RealToInt`, `RealIsInt`, `Bv2Nat`
- [ ] `Int2Bv`, `Apply`, `IntNeg`, `IntAdd`, `IntSub`, `IntMul`
- [ ] `IntDiv`, `IntMod`, `IntAbs`, `IntPow2`, `IntLt`, `IntLe`
- [ ] `IntGt`, `IntGe`, `RealNeg`, `RealAdd`, `RealSub`, `RealMul`
- [ ] `RealDiv`, `RealLt`, `RealLe`, `RealGt`, `RealGe`, `Forall`
- [ ] `Exists`, `DtConstruct`, `DtSelect`, `DtTest`, `FpFromBits`, `RoundingModeFromBits`
- [ ] `SeqLen`, `SeqEmpty`, `SeqUnit`, `SeqConcat`

### TrustId (15) in `axeyum-solver/src/trust.rs`

- [ ] `BitBlast`, `Tseitin`, `SatRefutation`, `SatRefutationModuloTheory`, `ArrayElim`, `Ackermann`
- [ ] `IntBlast`, `DatatypeElim`, `Fpa2Bv`, `TermLevelEnum`, `Farkas`, `LraDpll`
- [ ] `XorGaussian`, `Sos`, `Diophantine`

### ProofFragment (65) in `axeyum-solver/src/reconstruct.rs`

- [ ] `QfBv`, `ReflexiveDisequality`, `TermIdentity`, `BoolSimplification`, `QfUf`, `QfUfBv`
- [ ] `FiniteDomainPigeonhole`, `BoolUfExhaustive`, `BoolEufExhaustive`, `BoolEufOnline`, `UfArithCongruence`, `DatatypeStructural`
- [ ] `FiniteDomainEnum`, `TermLevelEnum`, `BvDefinedEnum`, `SetCardinality`, `BvForallNonconstant`, `BvUfLocal`
- [ ] `ArrayAxiom`, `ConstArrayDefaultMismatch`, `StoreChainReadback`, `CrossStoreArrayDisequality`, `BoolArrayReadCollapse`, `FiniteArrayExtensionality`
- [ ] `BvAbstraction`, `TwoByteMemcpy`, `TwoElementBubbleSort`, `TwoElementSelectionSort`, `TwoCellXorSwap`, `TwoByteXorSwapRoundtrip`
- [ ] `BinarySearch16`, `FifoBc04`, `AlignedWriteChainCommutation`, `QfAbv`, `Datatype`, `Lra`
- [ ] `DisjunctiveLra`, `LraDpll`, `ArithDpll`, `IntFarkas`, `BoundedIntBlast`, `Diophantine`
- [ ] `IntInequality`, `Sos`, `NraEvenPower`, `RealZeroProduct`, `RealProduct`, `MonomialBound`
- [ ] `Forall`, `ClosedUniversalCounterexample`, `BvClosedUniversalCounterexample`, `BvVacuousExistsUniversalCounterexample`, `BvAlternationCounterexample`, `BvPairedExistentialTransfer`
- [ ] `IntNestedXor`, `IntEuclideanResidue`, `IntAffineGrowth`, `SinglePivotEqualityPartition`, `QuantifiedCounterexampleCover`, `BvPositiveUniversalInstanceSet`
- [ ] `BvConjunctiveUniversalInstance`, `NegatedExistentialWitness`, `Exists`, `WordEquation`, `Unsupported`

### Evidence (72) in `axeyum-solver/src/evidence.rs`

- [ ] `Sat`, `Unsat`, `UnsatSourceFpAbs`, `UnsatSourceFpIntegral`, `UnsatSourceFpCancellation`, `UnsatBvMiter`
- [ ] `UnsatAletheProof`, `UnsatArithAletheProof`, `UnsatGuardedQuantAletheProof`, `UnsatIntEuclideanResidue`, `UnsatIntAffineGrowth`, `UnsatIntNestedXor`
- [ ] `UnsatClosedUniversalCounterexample`, `UnsatVacuousExistsUniversalCounterexample`, `UnsatNegatedExistentialWitness`, `UnsatBvAlternationCounterexample`, `UnsatBvConjunctiveUniversalInstance`, `UnsatBvPositiveUniversalInstanceSet`
- [ ] `UnsatBvPairedExistentialTransfer`, `UnsatEqualityPartition`, `UnsatQuantifiedCounterexampleCover`, `UnsatQuantInstanceSet`, `UnsatTermLevel`, `UnsatFiniteDomainEnum`
- [ ] `UnsatBvDefinedEnum`, `UnsatBvForallNonconstant`, `UnsatBvUfLocal`, `UnsatSetCardinality`, `UnsatFarkas`, `UnsatLraDpll`
- [ ] `UnsatArithDpll`, `UnsatNatInduction`, `UnsatSos`, `UnsatIntQuadraticNegativeDiscriminant`, `UnsatIntUnivariatePoly`, `UnsatNraEvenPower`
- [ ] `UnsatRealZeroProduct`, `UnsatRealProduct`, `UnsatRealHandelman`, `UnsatMonomialBound`, `UnsatDiophantine`, `UnsatBoundedIntBlast`
- [ ] `UnsatFiniteDomainPigeonhole`, `UnsatBoolUfExhaustive`, `UnsatBoolEufExhaustive`, `UnsatBoolEufOnline`, `UnsatUfArithCongruence`, `UnsatDatatypeStructural`
- [ ] `UnsatFiniteArrayExtensionality`, `UnsatBoolArrayReadCollapse`, `UnsatArrayAxiom`, `UnsatConstArrayDefaultMismatch`, `UnsatStoreChainReadback`, `UnsatBoolArrayEnum`
- [ ] `UnsatStoreValue`, `UnsatCrossStoreArrayDisequality`, `UnsatTermIdentity`, `UnsatBoolSimplification`, `UnsatBvAbstraction`, `UnsatAlignedWriteChainCommutation`
- [ ] `UnsatTwoByteMemcpy`, `UnsatTwoElementBubbleSort`, `UnsatTwoElementSelectionSort`, `UnsatTwoCellXorSwap`, `UnsatTwoByteXorSwapRoundtrip`, `UnsatBinarySearch16`
- [ ] `UnsatFifoBc04`, `UnsatRegexEmptiness`, `UnsatWordClash`, `UnsatStringLength`, `UnsatStringRewrite`, `Unknown`

### EvidenceCheck (3) in `axeyum-solver/src/evidence.rs`

- [ ] `Verified`, `NothingToCheck`, `Failed`

### NoCheckReason (4) in `axeyum-solver/src/evidence.rs`

- [ ] `UncertifiedUnsat`, `Undecided`, `EmptySubject`, `UnfaithfulSubject`

### PortableArtifact (2) in `axeyum-solver/src/evidence.rs`

- [ ] `Drat`, `Alethe`

### Coverage outside the pinned lists

- [ ] Extract all logic names from the parser, corpus metadata, harnesses and capability reports. Include extensions for finite sets, finite fields, sequences, Horn clauses, optimization and mixed logics. Check unrecognized names, `ALL` and inference without a declaration.
- [ ] Record whether separate or embedded support exists for quantified Boolean formulas, counting, enumeration, projection, synthesis, recursive functions, induction, transcendental operations and nonstandard SMT dialects. Document absent capabilities and avoid assuming that related APIs decide the full fragment.

### Pinned SMT-LIB populations

The 37 lists under `bench-results/parity-lists/` are distinct populations. Keep FP-fullspan separate from FP and record overlapping files. Also review incremental inputs, every corpus-only logic and every standard logic without a local population.

- [ ] `ABV`
- [ ] `ALIA`
- [ ] `AUFBV`
- [ ] `AUFDTLIRA`
- [ ] `AUFLIA`
- [ ] `AUFLIRA`
- [ ] `AUFNIRA`
- [ ] `BV`
- [ ] `FP-fullspan`
- [ ] `FP`
- [ ] `LRA`
- [ ] `NRA`
- [ ] `QF_ABV`
- [ ] `QF_ABVFP`
- [ ] `QF_AUFLIA`
- [ ] `QF_BV`
- [ ] `QF_BVFP`
- [ ] `QF_DT`
- [ ] `QF_FP`
- [ ] `QF_IDL`
- [ ] `QF_LIA`
- [ ] `QF_LRA`
- [ ] `QF_NIA`
- [ ] `QF_NRA`
- [ ] `QF_RDL`
- [ ] `QF_S`
- [ ] `QF_SLIA`
- [ ] `QF_UF`
- [ ] `QF_UFBV`
- [ ] `QF_UFLIA`
- [ ] `QF_UFLRA`
- [ ] `UF`
- [ ] `UFDT`
- [ ] `UFDTLIRA`
- [ ] `UFDTNIRA`
- [ ] `UFLIA`
- [ ] `UFNIA`

## 11. Workspace file inventory

The root workspace has 27 crates and 2,360 Rust files including the review diagnostics. Each path below is relative to its crate. Expand a crate to see the list. Review solver implementations wherever they live. For unrelated files, record the boundary and justification. Tests, examples, fixtures and benches can contain independent implementations or witnesses. A file may contain multiple algorithms.

| Crate | src | tests | examples | benches |
|---|---:|---:|---:|---:|
| `axeyum-aig` | 1 | 0 | 0 | 1 |
| `axeyum-arith` | 5 | 0 | 0 | 0 |
| `axeyum-bench` | 5 | 2 | 40 | 0 |
| `axeyum-bv` | 1 | 1 | 0 | 1 |
| `axeyum-cas` | 138 | 7 | 18 | 0 |
| `axeyum-cnf` | 34 | 15 | 14 | 5 |
| `axeyum-egraph` | 2 | 0 | 0 | 1 |
| `axeyum-evm` | 7 | 17 | 1 | 0 |
| `axeyum-fp` | 1 | 3 | 1 | 0 |
| `axeyum-query` | 2 | 1 | 0 | 0 |
| `axeyum-ir` | 33 | 12 | 0 | 3 |
| `axeyum-lean-import` | 27 | 28 | 90 | 0 |
| `axeyum-lean-kernel` | 724 | 59 | 52 | 0 |
| `axeyum-machine` | 7 | 5 | 0 | 0 |
| `axeyum-machine-evidence` | 10 | 12 | 0 | 0 |
| `axeyum-property` | 2 | 3 | 1 | 0 |
| `axeyum-property-macros` | 1 | 0 | 0 | 0 |
| `axeyum-py` | 51 | 0 | 0 | 0 |
| `axeyum-rewrite` | 16 | 7 | 0 | 3 |
| `axeyum-scenarios` | 38 | 0 | 0 | 0 |
| `axeyum-search` | 18 | 3 | 23 | 0 |
| `axeyum-smtlib` | 10 | 4 | 4 | 1 |
| `axeyum-solver` | 237 | 364 | 20 | 3 |
| `axeyum-strings` | 14 | 19 | 0 | 0 |
| `axeyum-verify` | 30 | 59 | 1 | 0 |
| `axeyum-verify-macros` | 2 | 0 | 0 | 0 |
| `axeyum-wasm` | 40 | 0 | 0 | 0 |

### Additional surfaces to reconcile

- [ ] Review manifests, feature declarations, dependency versions, build scripts, generated includes, runtime configuration and CI jobs. Check for nested crates or standalone targets outside the root manifest.
- [ ] Inspect `python/`, `tools/`, `lean/`, `render/` and `scripts/` for solver calls, embedded search, proof replay, protocol adapters, report generation and evidence checks. Inspect `artifacts/` for schemas, ledgers and reproductions.
- [ ] Inventory all non-Rust inputs, ignored local corpora, reference binaries, downloaded libraries, harness versions and environment settings. Distinguish reproducible repository behavior from external dependencies.
- [ ] Compare the inventory against current HEAD and untracked source additions. Review changes in existing files too. Re-run this check from the repository root and reconcile the named enums separately.

```python
from pathlib import Path
import re, subprocess, tomllib

doc = Path("docs/plan/notes/solver-review-checklist.md").read_text()
members = set(tomllib.loads(Path("Cargo.toml").read_text())["workspace"]["members"])
sections = re.split(r"<summary>(crates/[^ <]+) ", doc)[1:]
listed = [f"{crate}/{path}" for crate, body in zip(sections[::2], sections[1::2])
          for path in re.findall(r"(?m)^- \[[ xX]\] `([^`]+\.rs)`$", body)]
actual = set(subprocess.check_output(
    ["git", "ls-files", "--cached", "--others", "--exclude-standard", "crates/*.rs"],
    text=True).splitlines())
if not actual or set(sections[::2]) != members or len(listed) != len(set(listed)) or set(listed) != actual:
    raise SystemExit(f"Check crate list and duplicates. Missing {actual-set(listed)}, stale {set(listed)-actual}")
print(len(members), "crates,", len(actual), "Rust files accounted for")
```

<details>
<summary>crates/axeyum-solver (624 files)</summary>

- [ ] `src/abduct.rs`
- [ ] `src/abv.rs`
- [ ] `src/abv/array_elim_certificate.rs`
- [ ] `src/abv/instruments.rs`
- [ ] `src/abv/lazy_ext.rs`
- [ ] `src/abv/row_warmth.rs`
- [ ] `src/abv/tests.rs`
- [ ] `src/alethe_lra.rs`
- [ ] `src/array_axiom.rs`
- [ ] `src/array_binary_search.rs`
- [ ] `src/array_bv_abs.rs`
- [ ] `src/array_fifo.rs`
- [ ] `src/array_finite.rs`
- [ ] `src/array_memcpy.rs`
- [ ] `src/array_sort2.rs`
- [ ] `src/array_write_chain.rs`
- [ ] `src/array_xor_swap.rs`
- [ ] `src/aufbv.rs`
- [ ] `src/auto.rs`
- [ ] `src/backend.rs`
- [ ] `src/bitblast_alethe.rs`
- [ ] `src/bitblast_miter.rs`
- [ ] `src/bmc.rs`
- [ ] `src/bool_euf.rs`
- [ ] `src/bool_simplify.rs`
- [ ] `src/bv2nat_blast.rs`
- [ ] `src/bv2nat_bound.rs`
- [ ] `src/bv_defined_enum.rs`
- [ ] `src/bv_forall_nonconstant.rs`
- [ ] `src/bv_interpolant.rs`
- [ ] `src/bv_uf_local.rs`
- [ ] `src/capabilities.rs`
- [ ] `src/cardinality.rs`
- [ ] `src/cas_certificate.rs`
- [ ] `src/cas_poly.rs`
- [ ] `src/cdclt.rs`
- [ ] `src/certify.rs`
- [ ] `src/combined.rs`
- [ ] `src/combined_theory.rs`
- [ ] `src/combined_theory_lia.rs`
- [ ] `src/config_registry.rs`
- [ ] `src/counterexample.rs`
- [ ] `src/datatype_acyclicity.rs`
- [ ] `src/datatype_elim.rs`
- [ ] `src/datatype_native.rs`
- [ ] `src/distinct.rs`
- [ ] `src/dl_online.rs`
- [ ] `src/dl_online/tests.rs`
- [ ] `src/dpll_lia.rs`
- [ ] `src/dpll_t.rs`
- [ ] `src/enums.rs`
- [ ] `src/error.rs`
- [ ] `src/euf.rs`
- [ ] `src/euf_alethe.rs`
- [ ] `src/euf_egraph.rs`
- [ ] `src/euf_interpolant.rs`
- [ ] `src/evidence.rs`
- [ ] `src/faithfulness.rs`
- [ ] `src/horn.rs`
- [ ] `src/hypothesis_min.rs`
- [ ] `src/imc.rs`
- [ ] `src/imc_lia.rs`
- [ ] `src/imc_lra.rs`
- [ ] `src/incremental.rs`
- [ ] `src/int_real_relax.rs`
- [ ] `src/int_reconstruct.rs`
- [ ] `src/int_reconstruct/affine_growth.rs`
- [ ] `src/int_reconstruct/counterexample_cover.rs`
- [ ] `src/int_reconstruct/diophantine.rs`
- [ ] `src/int_reconstruct/equality_partition.rs`
- [ ] `src/int_reconstruct/euclidean_residue.rs`
- [ ] `src/int_reconstruct/inequality.rs`
- [ ] `src/interpolant.rs`
- [ ] `src/layers.rs`
- [ ] `src/lazy_bv.rs`
- [ ] `src/lazy_smt_counters.rs`
- [ ] `src/lex_reconstruct.rs`
- [ ] `src/lex_reconstruct/tests.rs`
- [ ] `src/lia.rs`
- [ ] `src/lia_counters.rs`
- [ ] `src/lia_counters/tests.rs`
- [ ] `src/lia_gcd.rs`
- [ ] `src/lia_interpolant.rs`
- [ ] `src/lia_interpolant_cnf.rs`
- [ ] `src/lia_online.rs`
- [ ] `src/lia_theory.rs`
- [ ] `src/lib.rs`
- [ ] `src/live_instruments.rs`
- [ ] `src/lra.rs`
- [ ] `src/lra/warm.rs`
- [ ] `src/lra/warm/tests.rs`
- [ ] `src/lra_interpolant_cnf.rs`
- [ ] `src/lra_online.rs`
- [ ] `src/lra_route.rs`
- [ ] `src/lra_theory.rs`
- [ ] `src/maxsat.rs`
- [ ] `src/mbp.rs`
- [ ] `src/mbqi_model_finder.rs`
- [ ] `src/memory_budget.rs`
- [ ] `src/model.rs`
- [ ] `src/nat_induction.rs`
- [ ] `src/native_cdclt.rs`
- [ ] `src/native_cdclt/tests.rs`
- [ ] `src/nia_linearize.rs`
- [ ] `src/nia_square.rs`
- [ ] `src/nia_univariate_cert.rs`
- [ ] `src/nra.rs`
- [ ] `src/nra_cell_cert.rs`
- [ ] `src/nra_clause_cert.rs`
- [ ] `src/nra_clause_loop.rs`
- [ ] `src/nra_even_power.rs`
- [ ] `src/nra_fbbt.rs`
- [ ] `src/nra_handelman_cert.rs`
- [ ] `src/nra_monomial_bound_cert.rs`
- [ ] `src/nra_product_cert.rs`
- [ ] `src/nra_real_root.rs`
- [ ] `src/nra_single_cell.rs`
- [ ] `src/nra_zero_product_cert.rs`
- [ ] `src/optimize.rs`
- [ ] `src/pb.rs`
- [ ] `src/pbls.rs`
- [ ] `src/pdr.rs`
- [ ] `src/pdr_lia.rs`
- [ ] `src/pdr_lra.rs`
- [ ] `src/phase_breadcrumb.rs`
- [ ] `src/portfolio.rs`
- [ ] `src/preprocess.rs`
- [ ] `src/proof.rs`
- [ ] `src/qfabv_alethe.rs`
- [ ] `src/qfabv_elim_alethe.rs`
- [ ] `src/qfbv_alethe.rs`
- [ ] `src/qfdt_simp_alethe.rs`
- [ ] `src/qfufbv_alethe.rs`
- [ ] `src/qfuflia_alethe.rs`
- [ ] `src/qinst_egraph.rs`
- [ ] `src/qinst_session_theory.rs`
- [ ] `src/quant_affine_growth_cert.rs`
- [ ] `src/quant_alethe.rs`
- [ ] `src/quant_bool_model_sat.rs`
- [ ] `src/quant_bv_alternation_cert.rs`
- [ ] `src/quant_bv_alternation_search.rs`
- [ ] `src/quant_bv_conjunctive_cert.rs`
- [ ] `src/quant_bv_conjunctive_search.rs`
- [ ] `src/quant_bv_instance_set_cert.rs`
- [ ] `src/quant_bv_model_sat_cert.rs`
- [ ] `src/quant_bv_model_sat_search.rs`
- [ ] `src/quant_bv_paired_exists_cert.rs`
- [ ] `src/quant_bv_paired_exists_search.rs`
- [ ] `src/quant_closed_counterexample_cert.rs`
- [ ] `src/quant_closed_counterexample_search.rs`
- [ ] `src/quant_counterexample_cover.rs`
- [ ] `src/quant_eq_partition_cert.rs`
- [ ] `src/quant_eq_partition_search.rs`
- [ ] `src/quant_exists_witness.rs`
- [ ] `src/quant_finite_cert.rs`
- [ ] `src/quant_fourier_motzkin.rs`
- [ ] `src/quant_guard_vacuity_cert.rs`
- [ ] `src/quant_guard_vacuity_search.rs`
- [ ] `src/quant_guarded_int.rs`
- [ ] `src/quant_instance_set_cert.rs`
- [ ] `src/quant_macro_inline.rs`
- [ ] `src/quant_negated_exists_cert.rs`
- [ ] `src/quant_negated_exists_search.rs`
- [ ] `src/quant_nested_xor_cert.rs`
- [ ] `src/quant_residue_cert.rs`
- [ ] `src/quant_sat_cert.rs`
- [ ] `src/quant_sat_certificates.rs`
- [ ] `src/quant_skolemize.rs`
- [ ] `src/quant_uf_model_sat_cert.rs`
- [ ] `src/quant_unsat_universal.rs`
- [ ] `src/quant_vacuous_exists_counterexample_cert.rs`
- [ ] `src/quant_vacuous_exists_counterexample_search.rs`
- [ ] `src/quant_vacuous_universal.rs`
- [ ] `src/quant_valid_universal.rs`
- [ ] `src/reconstruct.rs`
- [ ] `src/reconstruct/arithmetic.rs`
- [ ] `src/reconstruct/arithmetic/axreal_call_site_guard.rs`
- [ ] `src/reconstruct/arithmetic/control.rs`
- [ ] `src/reconstruct/arithmetic/control/control_tests.rs`
- [ ] `src/reconstruct/arithmetic/monomial_bound.rs`
- [ ] `src/reconstruct/arithmetic/ordered_ring.rs`
- [ ] `src/reconstruct/arithmetic/ordered_ring/ordered_ring_tests.rs`
- [ ] `src/reconstruct/arithmetic/ordered_ring/setoid.rs`
- [ ] `src/reconstruct/arithmetic/product_positivstellensatz.rs`
- [ ] `src/reconstruct/arithmetic/signature.rs`
- [ ] `src/reconstruct/arithmetic/signature/signature_tests.rs`
- [ ] `src/reconstruct/arithmetic/string_length.rs`
- [ ] `src/reconstruct/arithmetic/string_length/tests.rs`
- [ ] `src/reconstruct/arithmetic/zero_product.rs`
- [ ] `src/reconstruct/bitblast.rs`
- [ ] `src/reconstruct/cnf.rs`
- [ ] `src/reconstruct/datatype.rs`
- [ ] `src/reconstruct/direct.rs`
- [ ] `src/reconstruct/equality.rs`
- [ ] `src/reconstruct/quant_bv_instance_set_lean.rs`
- [ ] `src/reconstruct/quantifier.rs`
- [ ] `src/reconstruct/resolution.rs`
- [ ] `src/reconstruct/tests.rs`
- [ ] `src/records.rs`
- [ ] `src/regex_reconstruct.rs`
- [ ] `src/regex_reconstruct/tests.rs`
- [ ] `src/route_trace.rs`
- [ ] `src/sat_bv_backend.rs`
- [ ] `src/set_cardinality.rs`
- [ ] `src/simplex.rs`
- [ ] `src/skolem_alethe.rs`
- [ ] `src/smtlib.rs`
- [ ] `src/source_fp_evidence.rs`
- [ ] `src/solver.rs`
- [ ] `src/span_log.rs`
- [ ] `src/strategy.rs`
- [ ] `src/string_length_cert.rs`
- [ ] `src/string_theory.rs`
- [ ] `src/strings.rs`
- [ ] `src/support_matrix.rs`
- [ ] `src/symexec.rs`
- [ ] `src/term_identity.rs`
- [ ] `src/term_walk.rs`
- [ ] `src/theory_combination.rs`
- [ ] `src/theory_interface.rs`
- [ ] `src/toy_bv_vm.rs`
- [ ] `src/trust.rs`
- [ ] `src/uf_arith.rs`
- [ ] `src/uf_fmf.rs`
- [ ] `src/ufbv_finite.rs`
- [ ] `src/ufbv_online.rs`
- [ ] `src/uflia_interface.rs`
- [ ] `src/uflia_interpolant.rs`
- [ ] `src/uflia_online.rs`
- [ ] `src/uflra_interpolant.rs`
- [ ] `src/uflra_online.rs`
- [ ] `src/uninterpreted_bv.rs`
- [ ] `src/word_alethe.rs`
- [ ] `src/word_alethe/tests.rs`
- [ ] `src/word_reconstruct.rs`
- [ ] `src/word_reconstruct/tests.rs`
- [ ] `src/z3_backend.rs`

- [ ] `tests/abc_crosscheck.rs`
- [ ] `tests/abduct.rs`
- [ ] `tests/abv_differential_fuzz.rs`
- [ ] `tests/abv_lazy_ext.rs`
- [ ] `tests/abv_lazy_row.rs`
- [ ] `tests/ackermann_unsat_proofs.rs`
- [ ] `tests/additive_no_overflow_never_becomes_unsat.rs`
- [ ] `tests/adversarial_robustness.rs`
- [ ] `tests/api_namespaces.rs`
- [ ] `tests/arith_ite.rs`
- [ ] `tests/array_elim_unsat_proofs.rs`
- [ ] `tests/array_scenarios.rs`
- [ ] `tests/array_valued_uf_online.rs`
- [ ] `tests/arrays.rs`
- [ ] `tests/aufbv.rs`
- [ ] `tests/aufbv_online_differential_fuzz.rs`
- [ ] `tests/auto.rs`
- [ ] `tests/bitblast_miter.rs`
- [ ] `tests/bounded_completeness_fuzz.rs`
- [ ] `tests/bounded_completeness_unsat.rs`
- [ ] `tests/bounded_int_blast_proofs.rs`
- [ ] `tests/bounded_string_replace_membership_deadline.rs`
- [ ] `tests/bv2nat_blast_bounds.rs`
- [ ] `tests/bv2nat_bound.rs`
- [ ] `tests/bv_differential_fuzz.rs`
- [ ] `tests/bv_interpolant.rs`
- [ ] `tests/canonical_constraint_cache_2144.rs`
- [ ] `tests/capabilities.rs`
- [ ] `tests/carcara_crosscheck.rs`
- [ ] `tests/cardinality.rs`
- [ ] `tests/cas_bridge_routes.rs`
- [ ] `tests/cas_ideal_route.rs`
- [ ] `tests/cdclt_lia_online.rs`
- [ ] `tests/cdclt_lra_online.rs`
- [ ] `tests/cdclt_online.rs`
- [ ] `tests/certified_implies_revalidatable.rs`
- [ ] `tests/certify.rs`
- [ ] `tests/coercions.rs`
- [ ] `tests/combined.rs`
- [ ] `tests/common_bitwuzla/mod.rs`
- [ ] `tests/common_cvc5/mod.rs`
- [ ] `tests/common_string_grammar/mod.rs`
- [ ] `tests/common_z3/mod.rs`
- [ ] `tests/corpus_regression.rs`
- [ ] `tests/counterexample_minimize.rs`
- [ ] `tests/datatype_distinct_cert.rs`
- [ ] `tests/datatype_elim.rs`
- [ ] `tests/datatype_injective_cert.rs`
- [ ] `tests/datatype_int_fields.rs`
- [ ] `tests/datatype_native.rs`
- [ ] `tests/datatype_solve_path.rs`
- [ ] `tests/datatype_tester_cert.rs`
- [ ] `tests/deadline_honored.rs`
- [ ] `tests/decidable_geometry.rs`
- [ ] `tests/decision_and_evidence_routes_agree.rs`
- [ ] `tests/decline_detail_typed.rs`
- [ ] `tests/deep_nesting_no_abort.rs`
- [ ] `tests/difference_logic_differential_fuzz.rs`
- [ ] `tests/difference_logic_lean_content.rs`
- [ ] `tests/differential.rs`
- [ ] `tests/differential_qfbv_backends.rs`
- [ ] `tests/diophantine_evidence.rs`
- [ ] `tests/diophantine_lean_reconstruct.rs`
- [ ] `tests/dispatch_interpolant_certified.rs`
- [ ] `tests/dispatch_rung_refusal_declines.rs`
- [ ] `tests/distinct.rs`
- [ ] `tests/distinct_linear_soundness.rs`
- [ ] `tests/dpll_t.rs`
- [ ] `tests/dt_array_element_2135.rs`
- [ ] `tests/dt_capability_1935.rs`
- [ ] `tests/dt_constructor_arg_1942.rs`
- [ ] `tests/dt_nested_field_2128.rs`
- [ ] `tests/dt_uf_gate.rs`
- [ ] `tests/dt_valued_result_1946.rs`
- [ ] `tests/enums.rs`
- [ ] `tests/euf_egraph_diff.rs`
- [ ] `tests/euf_interpolant.rs`
- [ ] `tests/euf_online_arith_atoms.rs`
- [ ] `tests/euf_real.rs`
- [ ] `tests/evidence.rs`
- [ ] `tests/evidence_assertion_binding.rs`
- [ ] `tests/evidence_bv2nat_cert.rs`
- [ ] `tests/evidence_finite_quant_uf_cert.rs`
- [ ] `tests/evidence_lia_cert.rs`
- [ ] `tests/evidence_nra_algebraic_witness.rs`
- [ ] `tests/evidence_quant_affine_growth.rs`
- [ ] `tests/evidence_quant_bv_conjunctive_instance.rs`
- [ ] `tests/evidence_quant_bv_instance_set.rs`
- [ ] `tests/evidence_quant_bv_paired_exists.rs`
- [ ] `tests/evidence_quant_cert.rs`
- [ ] `tests/evidence_quant_closed_counterexample.rs`
- [ ] `tests/evidence_quant_eq_partition.rs`
- [ ] `tests/evidence_quant_negated_exists.rs`
- [ ] `tests/evidence_quant_nested_xor.rs`
- [ ] `tests/evidence_quant_residue_cert.rs`
- [ ] `tests/evidence_quant_vacuous_exists_counterexample.rs`
- [ ] `tests/evidence_regex_emptiness_certified.rs`
- [ ] `tests/evidence_string_front_door.rs`
- [ ] `tests/evidence_string_length_cert.rs`
- [ ] `tests/evidence_uflia_cert.rs`
- [ ] `tests/faithfulness.rs`
- [ ] `tests/farkas_over_the_integers.rs`
- [ ] `tests/finite_domain_split.rs`
- [ ] `tests/finite_modeled_proofs.rs`
- [ ] `tests/finite_review.rs`
- [ ] `tests/fp.rs`
- [ ] `tests/fp_differential_fuzz.rs`
- [ ] `tests/fp_ground_division.rs`
- [ ] `tests/fp_preprocess.rs`
- [ ] `tests/fpa2bv_trust_step.rs`
- [ ] `tests/from_code_soundness.rs`
- [ ] `tests/front_door_reaches_no_real_axiom.rs`
- [ ] `tests/function_scenarios.rs`
- [ ] `tests/functions.rs`
- [ ] `tests/horn.rs`
- [ ] `tests/horn_lia.rs`
- [ ] `tests/imc.rs`
- [ ] `tests/imc_lia.rs`
- [ ] `tests/imc_lra.rs`
- [ ] `tests/incremental.rs`
- [ ] `tests/incremental_bv.rs`
- [ ] `tests/incremental_bv_session_fuzz.rs`
- [ ] `tests/incremental_stats.rs`
- [ ] `tests/incremental_trait.rs`
- [ ] `tests/induction_obligations_reconstruct.rs`
- [ ] `tests/instantiation.rs`
- [ ] `tests/int_array_sort.rs`
- [ ] `tests/int_divmod.rs`
- [ ] `tests/int_divmod_zero_certificate.rs`
- [ ] `tests/int_inequality_lean_reconstruct.rs`
- [ ] `tests/int_pow2_evidence_decline.rs`
- [ ] `tests/integer_scenarios.rs`
- [ ] `tests/internal_symbol_aliasing.rs`
- [ ] `tests/interpolant.rs`
- [ ] `tests/interpolant_fuzz.rs`
- [ ] `tests/interpolant_robustness.rs`
- [ ] `tests/late_result_keep.rs`
- [ ] `tests/layer_stats.rs`
- [ ] `tests/lazy_bv_curated_measure.rs`
- [ ] `tests/lazy_bv_dispatch.rs`
- [ ] `tests/lean_crosscheck.rs`
- [ ] `tests/lean_module_fixtures.rs`
- [ ] `tests/lean_module_size_cap.rs`
- [ ] `tests/lex_order_front_door.rs`
- [ ] `tests/lia.rs`
- [ ] `tests/lia_dpll.rs`
- [ ] `tests/lia_gomory.rs`
- [ ] `tests/lia_interpolant.rs`
- [ ] `tests/lia_interpolant_cnf.rs`
- [ ] `tests/lia_online.rs`
- [ ] `tests/lia_simplex.rs`
- [ ] `tests/linear_algebra_rational.rs`
- [ ] `tests/live_instruments_timeout.rs`
- [ ] `tests/lra.rs`
- [ ] `tests/lra_interpolant_cnf.rs`
- [ ] `tests/lra_online.rs`
- [ ] `tests/lra_opaque_real_apps.rs`
- [ ] `tests/lra_warm_screen_2132.rs`
- [ ] `tests/math_resource_bv_routes.rs`
- [ ] `tests/math_resource_lia_routes.rs`
- [ ] `tests/math_resource_lra_routes.rs`
- [ ] `tests/math_resource_uf_routes.rs`
- [ ] `tests/maxsat.rs`
- [ ] `tests/mbp.rs`
- [ ] `tests/mbqi_mbp.rs`
- [ ] `tests/mbqi_model_finder.rs`
- [ ] `tests/memory_budget.rs`
- [ ] `tests/model_preference_2140.rs`
- [ ] `tests/nat_induction.rs`
- [ ] `tests/nat_induction_adversarial.rs`
- [ ] `tests/nat_induction_corpus.rs`
- [ ] `tests/nested_array_gate_map.rs`
- [ ] `tests/nested_array_row.rs`
- [ ] `tests/nia_algebraic_refutation.rs`
- [ ] `tests/nia_commutativity.rs`
- [ ] `tests/nia_deadline.rs`
- [ ] `tests/nia_differential_fuzz.rs`
- [ ] `tests/nia_divmod_linearize.rs`
- [ ] `tests/nia_ground_consistency.rs`
- [ ] `tests/nia_iand_bounded_blast.rs`
- [ ] `tests/nia_polynomial.rs`
- [ ] `tests/nia_quadratic.rs`
- [ ] `tests/nia_real_relaxation.rs`
- [ ] `tests/nia_square.rs`
- [ ] `tests/nia_tiny_witness.rs`
- [ ] `tests/nia_univariate_cert.rs`
- [ ] `tests/nra.rs`
- [ ] `tests/nra_algebraic_witness.rs`
- [ ] `tests/nra_census_levers.rs`
- [ ] `tests/nra_clause_cert_2131.rs`
- [ ] `tests/nra_differential_fuzz.rs`
- [ ] `tests/nra_fbbt_route.rs`
- [ ] `tests/nra_interval_refutation.rs`
- [ ] `tests/nra_no_hang.rs`
- [ ] `tests/nra_point_lemma_abstraction.rs`
- [ ] `tests/nra_real_root.rs`
- [ ] `tests/nra_sos.rs`
- [ ] `tests/nra_square_equals_negative.rs`
- [ ] `tests/online_string_front_door.rs`
- [ ] `tests/online_string_front_door_fuzz.rs`
- [ ] `tests/optimize.rs`
- [ ] `tests/optimize_bv_timeout.rs`
- [ ] `tests/optimize_robustness.rs`
- [ ] `tests/parser_desugar_soundness.rs`
- [ ] `tests/pb.rs`
- [ ] `tests/pbls.rs`
- [ ] `tests/pdr.rs`
- [ ] `tests/pdr_imc_lia_reachability_probe.rs`
- [ ] `tests/pdr_lia.rs`
- [ ] `tests/pdr_lra.rs`
- [ ] `tests/pdr_robustness.rs`
- [ ] `tests/pigeonhole_proof.rs`
- [ ] `tests/portfolio_fused_group.rs`
- [ ] `tests/preprocess.rs`
- [ ] `tests/preprocessed_timeout_carries_the_reason.rs`
- [ ] `tests/progress_frontier.rs`
- [ ] `tests/proof_export.rs`
- [ ] `tests/proof_step_grading.rs`
- [ ] `tests/prove.rs`
- [ ] `tests/qf_bvfp_budgeted_reduction_certificate.rs`
- [ ] `tests/qf_dt_differential_fuzz.rs`
- [ ] `tests/qf_dt_equality_differential_fuzz.rs`
- [ ] `tests/qf_dt_selector_differential_fuzz.rs`
- [ ] `tests/qf_lia_differential_fuzz.rs`
- [ ] `tests/qf_lra_cube_sequence_differential_fuzz.rs`
- [ ] `tests/qf_lra_differential_fuzz.rs`
- [ ] `tests/qf_nia_bounded_product_differential_fuzz.rs`
- [ ] `tests/qf_nia_divmod_const_differential_fuzz.rs`
- [ ] `tests/qf_nia_divmod_var_differential_fuzz.rs`
- [ ] `tests/qf_nia_iand_differential_fuzz.rs`
- [ ] `tests/qf_nia_pow2.rs`
- [ ] `tests/qf_nia_pow2_differential_fuzz.rs`
- [ ] `tests/qf_s_concat_membership.rs`
- [ ] `tests/qf_s_online_differential_fuzz.rs`
- [ ] `tests/qf_s_online_membership_differential_fuzz.rs`
- [ ] `tests/qf_s_replace_fold_differential_fuzz.rs`
- [ ] `tests/qf_slia_fixed_splice.rs`
- [ ] `tests/qf_slia_length_lia.rs`
- [ ] `tests/qf_slia_length_lia_differential_fuzz.rs`
- [ ] `tests/qf_slia_lex_order_differential_fuzz.rs`
- [ ] `tests/qf_slia_packed_window.rs`
- [ ] `tests/qf_uf_differential_fuzz.rs`
- [ ] `tests/qf_uflra_differential_fuzz.rs`
- [ ] `tests/qf_ufnra_differential_fuzz.rs`
- [ ] `tests/qfabv_elim_proof.rs`
- [ ] `tests/qfabv_proof.rs`
- [ ] `tests/qfbv_profile.rs`
- [ ] `tests/qfbv_self_check.rs`
- [ ] `tests/qfbv_width_frontier.rs`
- [ ] `tests/qfufbv_proof.rs`
- [ ] `tests/qinst_bounded_instance_soundness.rs`
- [ ] `tests/qinst_egraph_retry_share_row.rs`
- [ ] `tests/quant_affine_growth_lean.rs`
- [ ] `tests/quant_bool_model_sat.rs`
- [ ] `tests/quant_bv_alternation_counterexample.rs`
- [ ] `tests/quant_bv_model_sat.rs`
- [ ] `tests/quant_closed_counterexample_lean.rs`
- [ ] `tests/quant_counterexample_cover.rs`
- [ ] `tests/quant_egraph_reserve_row.rs`
- [ ] `tests/quant_eq_partition_lean.rs`
- [ ] `tests/quant_exists_witness.rs`
- [ ] `tests/quant_fourier_motzkin.rs`
- [ ] `tests/quant_generation_ladder.rs`
- [ ] `tests/quant_ground_session_soundness.rs`
- [ ] `tests/quant_guard_vacuity_sat.rs`
- [ ] `tests/quant_guarded_inner_exists.rs`
- [ ] `tests/quant_guarded_int.rs`
- [ ] `tests/quant_int_fm_closed.rs`
- [ ] `tests/quant_int_fm_valid.rs`
- [ ] `tests/quant_int_open_gap.rs`
- [ ] `tests/quant_ladder_rung_refusal_declines.rs`
- [ ] `tests/quant_macro_inline_route.rs`
- [ ] `tests/quant_nested_activation_2149.rs`
- [ ] `tests/quant_nested_xor_lean.rs`
- [ ] `tests/quant_open_disjunctive_no_hang.rs`
- [ ] `tests/quant_residue_lean.rs`
- [ ] `tests/quant_sat_certificate.rs`
- [ ] `tests/quant_session_arith_certificate.rs`
- [ ] `tests/quant_skolem_egraph_routing.rs`
- [ ] `tests/quant_unsat_universal.rs`
- [ ] `tests/quant_vacuous.rs`
- [ ] `tests/quant_valid_universal.rs`
- [ ] `tests/quant_valid_universal_reserve_row.rs`
- [ ] `tests/quantified_bv_differential_fuzz.rs`
- [ ] `tests/quantified_route_trace.rs`
- [ ] `tests/quantified_uf_fmf_differential_fuzz.rs`
- [ ] `tests/quantified_uflia_guard_model.rs`
- [ ] `tests/quantified_uflia_model_finder_differential_fuzz.rs`
- [ ] `tests/quantifier_positive_path.rs`
- [ ] `tests/quantifier_trigger_alternatives.rs`
- [ ] `tests/quantifier_user_triggers.rs`
- [ ] `tests/quantifiers.rs`
- [ ] `tests/query_planning.rs`
- [ ] `tests/rationals.rs`
- [ ] `tests/real_element_array_row.rs`
- [ ] `tests/real_scenarios.rs`
- [ ] `tests/records.rs`
- [ ] `tests/regex_emptiness_lean_reconstruct.rs`
- [ ] `tests/regex_membership_differential_fuzz.rs`
- [ ] `tests/replay_pairing_soundness.rs`
- [ ] `tests/rewrite_differential.rs`
- [ ] `tests/route_attribution.rs`
- [ ] `tests/route_trace.rs`
- [ ] `tests/rules_as_code_examples.rs`
- [ ] `tests/sat_bv.rs`
- [ ] `tests/scenarios.rs`
- [ ] `tests/seq_differential_fuzz.rs`
- [ ] `tests/simplex_lra_fallback_differential.rs`
- [ ] `tests/smtlib.rs`
- [ ] `tests/smtlib_session.rs`
- [ ] `tests/solve.rs`
- [ ] `tests/sort_alias_in_binder.rs`
- [ ] `tests/sos_evidence.rs`
- [ ] `tests/sos_lean_reconstruct.rs`
- [ ] `tests/spivak_inequalities.rs`
- [ ] `tests/stoi_len_abstraction.rs`
- [ ] `tests/strategy.rs`
- [ ] `tests/string_bound_ladder.rs`
- [ ] `tests/string_code_bridge.rs`
- [ ] `tests/string_differential_fuzz.rs`
- [ ] `tests/string_literal_unicode_escape.rs`
- [ ] `tests/string_route_parity.rs`
- [ ] `tests/string_theory_online.rs`
- [ ] `tests/string_update_reference_fuzz.rs`
- [ ] `tests/strings.rs`
- [ ] `tests/structural_array_projection_online.rs`
- [ ] `tests/sturm_roots.rs`
- [ ] `tests/support_matrix.rs`
- [ ] `tests/support_matrix_probes.rs`
- [ ] `tests/symbolic_execution.rs`
- [ ] `tests/symbolic_execution_memory.rs`
- [ ] `tests/test_only_module_labels.rs`
- [ ] `tests/top_level_conjunction_flattening.rs`
- [ ] `tests/trust_ledger.rs`
- [ ] `tests/trust_ledger_derivation.rs`
- [ ] `tests/uf_arith_dispatch_differential.rs`
- [ ] `tests/uf_arithmetic.rs`
- [ ] `tests/ufbv_online_differential_fuzz.rs`
- [ ] `tests/uflia_differential_fuzz.rs`
- [ ] `tests/uflia_interpolant.rs`
- [ ] `tests/uflia_online.rs`
- [ ] `tests/uflra_interpolant.rs`
- [ ] `tests/uflra_online.rs`
- [ ] `tests/ufnra_route.rs`
- [ ] `tests/uninterpreted_sort_euf.rs`
- [ ] `tests/unknown_reason_coverage.rs`
- [ ] `tests/warm_array_relation_flags.rs`
- [ ] `tests/warm_array_relations.rs`
- [ ] `tests/warm_array_uf_parents.rs`
- [ ] `tests/warm_facade_scopes.rs`
- [ ] `tests/warm_preprocessing.rs`
- [ ] `tests/warm_structural_array_equality.rs`
- [ ] `tests/warm_structural_array_reads.rs`
- [ ] `tests/warm_vs_cold.rs`
- [ ] `tests/wide_witness_boundary.rs`
- [ ] `tests/word_alethe.rs`
- [ ] `tests/word_equation_cvc5_crosscheck.rs`
- [ ] `tests/word_equation_differential_fuzz.rs`
- [ ] `tests/word_equation_route.rs`
- [ ] `tests/word_first_fallback.rs`
- [ ] `tests/word_int_coupling_sat.rs`
- [ ] `tests/xor_cdcl_curated_measure.rs`
- [ ] `tests/xor_cdcl_fallback.rs`
- [ ] `tests/z3.rs`

- [ ] `examples/first_smtlib_query.rs`
- [ ] `examples/front_door_carrier.rs`
- [ ] `examples/geometry_portfolio.rs`
- [ ] `examples/infeasibility_farkas_lean.rs`
- [ ] `examples/infeasibility_iis.rs`
- [ ] `examples/lean_hypothesis_binding_dump.rs`
- [ ] `examples/nra_algebraic_witness_replay.rs`
- [ ] `examples/nra_cell_check_stats.rs`
- [ ] `examples/ordered_ring_refutation.rs`
- [ ] `examples/proof_keyword_cost.rs`
- [ ] `examples/reconstruct_ceiling_probe.rs`
- [ ] `examples/reconstruct_differential_probe.rs`
- [ ] `examples/reconstruct_lean_certificate.rs`
- [ ] `examples/replay_pairing_census.rs`
- [ ] `examples/review_clausal.rs`
- [ ] `examples/review_evidence.rs`
- [ ] `examples/ring_interface_pin.rs`
- [ ] `examples/rules_check.rs`
- [ ] `examples/shared_prelude_module.rs`
- [ ] `examples/warm_session_age.rs`

- [ ] `benches/cdclt_propagate.rs`
- [ ] `benches/dl_negative_cycle.rs`
- [ ] `benches/simplex_pivot.rs`

</details>

<details>
<summary>crates/axeyum-cnf (68 files)</summary>

- [ ] `src/alethe.rs`
- [ ] `src/bve.rs`
- [ ] `src/clause_db_policy.rs`
- [ ] `src/colouring.rs`
- [ ] `src/compact.rs`
- [ ] `src/cube.rs`
- [ ] `src/decompose.rs`
- [ ] `src/drat.rs`
- [ ] `src/drat_backward.rs`
- [ ] `src/drat_resource.rs`
- [ ] `src/gf2.rs`
- [ ] `src/inprocess.rs`
- [ ] `src/interpolant.rs`
- [ ] `src/interrupt.rs`
- [ ] `src/lib.rs`
- [ ] `src/lrat.rs`
- [ ] `src/pass_work.rs`
- [ ] `src/phase_policy.rs`
- [ ] `src/proof_sat.rs`
- [ ] `src/proof_sat/incremental.rs`
- [ ] `src/proof_sat/refutation.rs`
- [ ] `src/proof_sat/theory.rs`
- [ ] `src/reduction_link.rs`
- [ ] `src/simplify.rs`
- [ ] `src/ticks.rs`
- [ ] `src/vivify.rs`
- [ ] `src/weighted.rs`
- [ ] `src/xor_cdcl.rs`
- [ ] `src/xor_dpll.rs`
- [ ] `src/xor_drat.rs`
- [ ] `src/xor_extract.rs`
- [ ] `src/xor_matrix.rs`
- [ ] `src/xor_propagate.rs`
- [ ] `src/xor_search.rs`

- [ ] `tests/carcara_checked_rules_parity.rs`
- [ ] `tests/colouring_encoding_parity.rs`
- [ ] `tests/decompose_substitution.rs`
- [ ] `tests/deterministic_work_budget.rs`
- [ ] `tests/drat_backward_file_differential.rs`
- [ ] `tests/drat_memory_model.rs`
- [ ] `tests/external_sat_referee.rs`
- [ ] `tests/inprocess_proof_path.rs`
- [ ] `tests/inprocess_tick_valve.rs`
- [ ] `tests/interpolant.rs`
- [ ] `tests/math_resource_boolean_routes.rs`
- [ ] `tests/mode_schedule.rs`
- [ ] `tests/propositional_interpolant_certified.rs`
- [ ] `tests/theory_lemma_proof_contract.rs`
- [ ] `tests/vivify.rs`

- [ ] `examples/boolean_core_profile.rs`
- [ ] `examples/check_boolean_product_cover.rs`
- [ ] `examples/check_boolean_product_leaf.rs`
- [ ] `examples/check_boolean_product_tree.rs`
- [ ] `examples/clause_db_policy_ab.rs`
- [ ] `examples/drat_memory_probe.rs`
- [ ] `examples/drat_stream_dump.rs`
- [ ] `examples/emit_boolean_product_cover.rs`
- [ ] `examples/inprocess_pass_cost.rs`
- [ ] `examples/inprocess_profile.rs`
- [ ] `examples/inprocess_proof_check.rs`
- [ ] `examples/native_core_sweep.rs`
- [ ] `examples/sat_competition_cli.rs`
- [ ] `examples/sorting_network.rs`

- [ ] `benches/proof_pipeline.rs`
- [ ] `benches/proof_sat_propagate.rs`
- [ ] `benches/proof_sat_solve.rs`
- [ ] `benches/tseitin_encode.rs`
- [ ] `benches/xor_matrix_gauss.rs`

</details>

<details>
<summary>crates/axeyum-aig (2 files)</summary>

- [ ] `src/lib.rs`

- [ ] `benches/and_unique_table.rs`

</details>

<details>
<summary>crates/axeyum-bv (3 files)</summary>

- [ ] `src/lib.rs`

- [ ] `tests/rewrite_rule_aig_neutrality.rs`

- [ ] `benches/bv_lowering.rs`

</details>

<details>
<summary>crates/axeyum-egraph (3 files)</summary>

- [ ] `src/fast_map.rs`
- [ ] `src/lib.rs`

- [ ] `benches/congruence_chain.rs`

</details>

<details>
<summary>crates/axeyum-arith (5 files)</summary>

- [ ] `src/big.rs`
- [ ] `src/hensel.rs`
- [ ] `src/lib.rs`
- [ ] `src/rational.rs`
- [ ] `src/upoly.rs`

</details>

<details>
<summary>crates/axeyum-fp (5 files)</summary>

- [ ] `src/lib.rs`

- [ ] `tests/fpa2bv_faithfulness.rs`
- [ ] `tests/fpa2bv_simple_faithfulness.rs`
- [ ] `tests/width_guard.rs`

- [ ] `examples/kernel_equivalence.rs`

</details>

<details>
<summary>crates/axeyum-strings (33 files)</summary>

- [ ] `src/arrange.rs`
- [ ] `src/check_derivation.rs`
- [ ] `src/classes.rs`
- [ ] `src/infer.rs`
- [ ] `src/lex_order.rs`
- [ ] `src/lib.rs`
- [ ] `src/normal_form.rs`
- [ ] `src/refute.rs`
- [ ] `src/regex/ast.rs`
- [ ] `src/regex/derivative.rs`
- [ ] `src/regex/matcher.rs`
- [ ] `src/regex/membership.rs`
- [ ] `src/regex/mod.rs`
- [ ] `src/regex/predicate.rs`

- [ ] `tests/arrange.rs`
- [ ] `tests/arrange_property.rs`
- [ ] `tests/check_derivation.rs`
- [ ] `tests/check_derivation_mutation.rs`
- [ ] `tests/classes.rs`
- [ ] `tests/classes_property.rs`
- [ ] `tests/common/mod.rs`
- [ ] `tests/infer.rs`
- [ ] `tests/infer_property.rs`
- [ ] `tests/membership_deadline.rs`
- [ ] `tests/normalize.rs`
- [ ] `tests/normalize_denotation_fuzz.rs`
- [ ] `tests/property.rs`
- [ ] `tests/refute_chain.rs`
- [ ] `tests/refute_congruence.rs`
- [ ] `tests/refute_property.rs`
- [ ] `tests/regex_derivative.rs`
- [ ] `tests/regex_membership_property.rs`
- [ ] `tests/regex_predicate.rs`

</details>

<details>
<summary>crates/axeyum-smtlib (19 files)</summary>

- [ ] `src/bounded_completeness.rs`
- [ ] `src/ingest_stats.rs`
- [ ] `src/lib.rs`
- [ ] `src/parse.rs`
- [ ] `src/regex.rs`
- [ ] `src/regex_membership.rs`
- [ ] `src/sexpr.rs`
- [ ] `src/write.rs`
- [ ] `src/write_admission.rs`
- [ ] `src/write_names.rs`

- [ ] `tests/distinct_linear_scope.rs`
- [ ] `tests/distinct_numeral_coercion.rs`
- [ ] `tests/distinct_packed_sort_widths.rs`
- [ ] `tests/smtlib.rs`

- [ ] `examples/array_real_gate_census.rs`
- [ ] `examples/ingest_shape_probe.rs`
- [ ] `examples/parse_rate.rs`
- [ ] `examples/proof_gap_shape_census.rs`

- [ ] `benches/smtlib_parse.rs`

</details>

<details>
<summary>crates/axeyum-ir (48 files)</summary>

- [ ] `src/algebraic_bridge.rs`
- [ ] `src/arena.rs`
- [ ] `src/bits.rs`
- [ ] `src/budget.rs`
- [ ] `src/config_lever.rs`
- [ ] `src/error.rs`
- [ ] `src/eval.rs`
- [ ] `src/eval_admission.rs`
- [ ] `src/eval_array_equality.rs`
- [ ] `src/eval_compound_equality.rs`
- [ ] `src/fast_map.rs`
- [ ] `src/fmt.rs`
- [ ] `src/int_wide.rs`
- [ ] `src/lib.rs`
- [ ] `src/poly.rs`
- [ ] `src/poly_big.rs`
- [ ] `src/poly_big/admitted.rs`
- [ ] `src/poly_big/admitted_algebraic.rs`
- [ ] `src/poly_big/admitted_decimal.rs`
- [ ] `src/poly_big/admitted_decimal_format.rs`
- [ ] `src/poly_big/admitted_determinant.rs`
- [ ] `src/poly_big/admitted_field.rs`
- [ ] `src/poly_big/admitted_value.rs`
- [ ] `src/rational.rs`
- [ ] `src/real_algebraic.rs`
- [ ] `src/sort.rs`
- [ ] `src/stats.rs`
- [ ] `src/stop.rs`
- [ ] `src/term.rs`
- [ ] `src/value.rs`
- [ ] `src/value_scalar_array.rs`
- [ ] `src/value_scalar_function.rs`
- [ ] `src/wide.rs`

- [ ] `tests/array_admitted.rs`
- [ ] `tests/array_extensional_eval.rs`
- [ ] `tests/compound_extensional_eval.rs`
- [ ] `tests/datatypes.rs`
- [ ] `tests/ir.rs`
- [ ] `tests/real_algebraic_field.rs`
- [ ] `tests/real_algebraic_field_bignum.rs`
- [ ] `tests/scalar_admitted.rs`
- [ ] `tests/scalar_function_admitted.rs`
- [ ] `tests/sylvester_determinant_diff.rs`
- [ ] `tests/sylvester_determinant_diff_bignum.rs`
- [ ] `tests/wide_int_eval_fuzz.rs`

- [ ] `benches/arena_intern.rs`
- [ ] `benches/term_eval.rs`
- [ ] `benches/value_bits.rs`

</details>

<details>
<summary>crates/axeyum-query (3 files)</summary>

- [ ] `src/lib.rs`
- [ ] `src/planning.rs`

- [ ] `tests/admitted_replay.rs`

</details>

<details>
<summary>crates/axeyum-rewrite (26 files)</summary>

- [ ] `src/alpha.rs`
- [ ] `src/arrays.rs`
- [ ] `src/canonical.rs`
- [ ] `src/datatypes.rs`
- [ ] `src/elim_unconstrained.rs`
- [ ] `src/functions.rs`
- [ ] `src/int_blast.rs`
- [ ] `src/int_divmod.rs`
- [ ] `src/inverter.rs`
- [ ] `src/lib.rs`
- [ ] `src/lower_bv.rs`
- [ ] `src/pass_stats.rs`
- [ ] `src/propagate_values.rs`
- [ ] `src/quantifiers.rs`
- [ ] `src/reconstruct.rs`
- [ ] `src/solve_eqs.rs`

- [ ] `tests/datatypes.rs`
- [ ] `tests/elim_unconstrained_exhaustive.rs`
- [ ] `tests/function_abstraction_witness.rs`
- [ ] `tests/int_divmod_witness.rs`
- [ ] `tests/precondition_fuzz.rs`
- [ ] `tests/quantifier_duality.rs`
- [ ] `tests/read_over_write_witness.rs`

- [ ] `benches/eliminate_arrays.rs`
- [ ] `benches/eliminate_int_divmod.rs`
- [ ] `benches/int_blast_ladder.rs`

</details>

<details>
<summary>crates/axeyum-search (44 files)</summary>

- [ ] `src/boolean_anf_cnf.rs`
- [ ] `src/certify.rs`
- [ ] `src/colouring.rs`
- [ ] `src/compose.rs`
- [ ] `src/cover.rs`
- [ ] `src/family.rs`
- [ ] `src/harness.rs`
- [ ] `src/job_shop.rs`
- [ ] `src/ledger.rs`
- [ ] `src/lib.rs`
- [ ] `src/multiplicative_circuit.rs`
- [ ] `src/offdiag.rs`
- [ ] `src/search.rs`
- [ ] `src/simd.rs`
- [ ] `src/simd_program_synthesis.rs`
- [ ] `src/simd_synthesis.rs`
- [ ] `src/tensor_decomposition.rs`
- [ ] `src/vdw.rs`

- [ ] `tests/encoding_parity.rs`
- [ ] `tests/offdiag_schur.rs`
- [ ] `tests/vdw.rs`

- [ ] `examples/akb2_frontier.rs`
- [ ] `examples/certify_avx2_byte_reverse.rs`
- [ ] `examples/certify_job_shop.rs`
- [ ] `examples/check_rado_palette_orbit_proof_set.rs`
- [ ] `examples/job_shop_conditional_energetic.rs`
- [ ] `examples/job_shop_conditional_energetic_scan.rs`
- [ ] `examples/job_shop_start_bound_propagation.rs`
- [ ] `examples/rado_adaptive_cover.rs`
- [ ] `examples/rado_certify_tree_cover.rs`
- [ ] `examples/rado_cover_gaps.rs`
- [ ] `examples/rado_dump_cnf.rs`
- [ ] `examples/rado_replay_tree_cover.rs`
- [ ] `examples/rado_sat_probe.rs`
- [ ] `examples/recertify_rado.rs`
- [ ] `examples/replay_multiplicative_anf_cnf_witness.rs`
- [ ] `examples/replay_multiplicative_witness.rs`
- [ ] `examples/synthesize_gf2_matrix_tensor.rs`
- [ ] `examples/synthesize_gf2_polynomial_tensor.rs`
- [ ] `examples/synthesize_multisource_avx2.rs`
- [ ] `examples/synthesize_primates_inverse.rs`
- [ ] `examples/synthesize_unary_avx2.rs`
- [ ] `examples/synthesize_weighted_unary_avx2.rs`
- [ ] `examples/verify_colouring_witness.rs`

</details>

<details>
<summary>crates/axeyum-cas (163 files)</summary>

- [ ] `src/algebraic.rs`
- [ ] `src/approx.rs`
- [ ] `src/assumptions.rs`
- [ ] `src/bin/axeyum-gf2-capell-audit.rs`
- [ ] `src/bin/axeyum-gf2-certify.rs`
- [ ] `src/bin/axeyum-gf2-check-shard.rs`
- [ ] `src/bin/axeyum-gf2-check.rs`
- [ ] `src/bin/axeyum-gf2-composition-tower.rs`
- [ ] `src/bin/axeyum-gf2-extension-trace.rs`
- [ ] `src/bin/axeyum-gf2-search.rs`
- [ ] `src/boolean.rs`
- [ ] `src/boolean_anf.rs`
- [ ] `src/boolean_circuit.rs`
- [ ] `src/bounded_poly.rs`
- [ ] `src/chartable.rs`
- [ ] `src/cofactor_ansatz.rs`
- [ ] `src/combinatorics.rs`
- [ ] `src/enclosure.rs`
- [ ] `src/enclosure_integral.rs`
- [ ] `src/enclosure_special.rs`
- [ ] `src/extremum.rs`
- [ ] `src/factor_int.rs`
- [ ] `src/fps.rs`
- [ ] `src/fps_amplitude.rs`
- [ ] `src/fps_analytic.rs`
- [ ] `src/geometry.rs`
- [ ] `src/geometry_beyond.rs`
- [ ] `src/geometry_certify.rs`
- [ ] `src/geometry_check.rs`
- [ ] `src/geometry_corpus.rs`
- [ ] `src/geometry_json.rs`
- [ ] `src/gf2.rs`
- [ ] `src/gf2_artifact.rs`
- [ ] `src/gf2_extension.rs`
- [ ] `src/gf2_independent.rs`
- [ ] `src/gf2_search.rs`
- [ ] `src/gf2_shard.rs`
- [ ] `src/gf2_tensor.rs`
- [ ] `src/gfp.rs`
- [ ] `src/gosper.rs`
- [ ] `src/groebner.rs`
- [ ] `src/groebner_cert.rs`
- [ ] `src/homology.rs`
- [ ] `src/homology_admitted.rs`
- [ ] `src/homology_admitted_engine.rs`
- [ ] `src/homology_coefficients.rs`
- [ ] `src/homology_cohomology.rs`
- [ ] `src/homology_cup_product.rs`
- [ ] `src/homology_induced.rs`
- [ ] `src/homology_persistent.rs`
- [ ] `src/homology_relative.rs`
- [ ] `src/hyperbolic.rs`
- [ ] `src/interval_arith.rs`
- [ ] `src/inverse.rs`
- [ ] `src/lib.rs`
- [ ] `src/linear_elim.rs`
- [ ] `src/matgroup.rs`
- [ ] `src/matgroup_action_admitted.rs`
- [ ] `src/matgroup_admitted.rs`
- [ ] `src/matgroup_points_admitted.rs`
- [ ] `src/matgroup_q.rs`
- [ ] `src/matrix.rs`
- [ ] `src/mvpoly.rs`
- [ ] `src/mvpoly/big.rs`
- [ ] `src/mvt.rs`
- [ ] `src/normalforms.rs`
- [ ] `src/normalforms_admitted.rs`
- [ ] `src/normalforms_admitted_engine.rs`
- [ ] `src/normalforms_admitted_search.rs`
- [ ] `src/ntheory.rs`
- [ ] `src/ntheory_advanced.rs`
- [ ] `src/ntheory_certify.rs`
- [ ] `src/ntheory_certify/ntheory_certify_tests.rs`
- [ ] `src/ntheory_more.rs`
- [ ] `src/numberfield.rs`
- [ ] `src/numberfield_classgroup.rs`
- [ ] `src/numberfield_ideals.rs`
- [ ] `src/numberfield_real.rs`
- [ ] `src/orthopoly.rs`
- [ ] `src/partial_fractions.rs`
- [ ] `src/permgroup.rs`
- [ ] `src/permgroup_abelian.rs`
- [ ] `src/permgroup_admitted.rs`
- [ ] `src/permgroup_center.rs`
- [ ] `src/permgroup_chain.rs`
- [ ] `src/permgroup_conjugacy.rs`
- [ ] `src/permgroup_conjugacy_admitted.rs`
- [ ] `src/permgroup_coset_enumeration_admitted.rs`
- [ ] `src/permgroup_derived.rs`
- [ ] `src/permgroup_distinguish_admitted.rs`
- [ ] `src/permgroup_element_order_admitted.rs`
- [ ] `src/permgroup_enumerate.rs`
- [ ] `src/permgroup_invariants_admitted.rs`
- [ ] `src/permgroup_iso.rs`
- [ ] `src/permgroup_iso_admitted.rs`
- [ ] `src/permgroup_iso_search_admitted.rs`
- [ ] `src/permgroup_iso_search_admitted_tests.rs`
- [ ] `src/permgroup_normal_closure.rs`
- [ ] `src/permgroup_normality.rs`
- [ ] `src/permgroup_orbit.rs`
- [ ] `src/permgroup_presentation_admitted.rs`
- [ ] `src/permgroup_presentation_admitted_tests.rs`
- [ ] `src/permgroup_sylow.rs`
- [ ] `src/permgroup_sylow_admitted.rs`
- [ ] `src/permgroup_sylow_count_admitted.rs`
- [ ] `src/permgroup_tables.rs`
- [ ] `src/permutation.rs`
- [ ] `src/probability.rs`
- [ ] `src/qe.rs`
- [ ] `src/qe_alt.rs`
- [ ] `src/qe_big.rs`
- [ ] `src/qe_bivariate.rs`
- [ ] `src/qe_dnf.rs`
- [ ] `src/qe_fibre.rs`
- [ ] `src/qe_lift.rs`
- [ ] `src/ratint.rs`
- [ ] `src/rationality.rs`
- [ ] `src/real_algebraic.rs`
- [ ] `src/series.rs`
- [ ] `src/sets.rs`
- [ ] `src/sos.rs`
- [ ] `src/sos/check.rs`
- [ ] `src/sos/corpus.rs`
- [ ] `src/sos/json.rs`
- [ ] `src/sos/psd.rs`
- [ ] `src/sos/psd_big.rs`
- [ ] `src/sos/theta.rs`
- [ ] `src/special.rs`
- [ ] `src/stats.rs`
- [ ] `src/stats/bounded.rs`
- [ ] `src/sturm.rs`
- [ ] `src/sturm_admitted.rs`
- [ ] `src/sturm_admitted_budget.rs`
- [ ] `src/sturm_admitted_tests.rs`
- [ ] `src/taylor.rs`
- [ ] `src/telescoping.rs`
- [ ] `src/telescoping_check.rs`
- [ ] `src/telescoping_json.rs`

- [ ] `tests/geometry_certificate_artifacts.rs`
- [ ] `tests/geometry_encoding_agreement.rs`
- [ ] `tests/gf2_artifact_cli.rs`
- [ ] `tests/real_algebraic_degree_scaling.rs`
- [ ] `tests/sos_certificate_artifacts.rs`
- [ ] `tests/telescoping_certificate_artifacts.rs`
- [ ] `tests/telescoping_identities.rs`

- [ ] `examples/cas_tour.rs`
- [ ] `examples/certified_calculus.rs`
- [ ] `examples/certify_theta_dual.rs`
- [ ] `examples/check_boolean_circuit.rs`
- [ ] `examples/check_gf2_tensor.rs`
- [ ] `examples/check_theta_dual_artifact.rs`
- [ ] `examples/emit_geometry_certificates.rs`
- [ ] `examples/emit_sos_certificates.rs`
- [ ] `examples/emit_telescoping_certificates.rs`
- [ ] `examples/geometry_cofactor_routes.rs`
- [ ] `examples/geometry_linear_route.rs`
- [ ] `examples/geometry_obstruction.rs`
- [ ] `examples/geometry_order_audit.rs`
- [ ] `examples/geometry_probe.rs`
- [ ] `examples/pappus_condition_subsets.rs`
- [ ] `examples/parity_corpus.rs`
- [ ] `examples/sos_certify.rs`
- [ ] `examples/telescoping_search_cost.rs`

</details>

<details>
<summary>crates/axeyum-bench (47 files)</summary>

- [ ] `src/bin/axeyum.rs`
- [ ] `src/bin/glaurung-ordered-trace.rs`
- [ ] `src/bin/qfbv-proof-export.rs`
- [ ] `src/certificate_process.rs`
- [ ] `src/main.rs`

- [ ] `tests/certificate_process_isolation.rs`
- [ ] `tests/qfbv_proof_export.rs`

- [ ] `examples/alethe_portability_probe.rs`
- [ ] `examples/arena_clone_cost.rs`
- [ ] `examples/audit_dominance.rs`
- [ ] `examples/axeyum_cli.rs`
- [ ] `examples/clause_estimate_attribution.rs`
- [ ] `examples/cnf_core_bench.rs`
- [ ] `examples/cnf_stream_bench.rs`
- [ ] `examples/cq_containment_certify.rs`
- [ ] `examples/curriculum_demo.rs`
- [ ] `examples/cvc5_qfbv_timeout_sweep.rs`
- [ ] `examples/cvc5_smt_stream_bench.rs`
- [ ] `examples/db_design_certify.rs`
- [ ] `examples/diagnose_evidence.rs`
- [ ] `examples/dump_dimacs.rs`
- [ ] `examples/elim_unconstrained_ablation.rs`
- [ ] `examples/explain_corpus.rs`
- [ ] `examples/gate_b_sweep.rs`
- [ ] `examples/inprocess_ab.rs`
- [ ] `examples/input_inventory.rs`
- [ ] `examples/intern_timing.rs`
- [ ] `examples/measure_corpus.rs`
- [ ] `examples/measure_graduated.rs`
- [ ] `examples/native_core_stats.rs`
- [ ] `examples/nia_estimate_census.rs`
- [ ] `examples/pbls_probe.rs`
- [ ] `examples/preprocess_timing.rs`
- [ ] `examples/probe_selected_evidence_lean.rs`
- [ ] `examples/qf_abv_probe.rs`
- [ ] `examples/qfbv_sat_attribution.rs`
- [ ] `examples/qfuf_rung_timing.rs`
- [ ] `examples/replay_refine_profile.rs`
- [ ] `examples/route_pairs.rs`
- [ ] `examples/route_solo.rs`
- [ ] `examples/scenario_pipeline_report.rs`
- [ ] `examples/scenario_scaling.rs`
- [ ] `examples/smtcomp_cli.rs`
- [ ] `examples/uf_pair_profile.rs`
- [ ] `examples/uf_unknown_probe.rs`
- [ ] `examples/uflia_online_probe.rs`
- [ ] `examples/xor_cdcl_probe.rs`

</details>

<details>
<summary>crates/axeyum-evm (25 files)</summary>

- [ ] `src/concrete.rs`
- [ ] `src/keccak.rs`
- [ ] `src/lib.rs`
- [ ] `src/opcode.rs`
- [ ] `src/reproduce.rs`
- [ ] `src/symbolic.rs`
- [ ] `src/word.rs`

- [ ] `tests/blockhash_msize.rs`
- [ ] `tests/byte_opcode.rs`
- [ ] `tests/call_returndata.rs`
- [ ] `tests/calldatacopy_opcode.rs`
- [ ] `tests/codecopy_opcode.rs`
- [ ] `tests/create_opcode.rs`
- [ ] `tests/differential_fuzz.rs`
- [ ] `tests/env_opcodes.rs`
- [ ] `tests/exp_opcode.rs`
- [ ] `tests/generated_repro.rs`
- [ ] `tests/log_opcode.rs`
- [ ] `tests/multi_tx.rs`
- [ ] `tests/phase2_examples.rs`
- [ ] `tests/reentrancy.rs`
- [ ] `tests/signextend_opcode.rs`
- [ ] `tests/warm_array.rs`
- [ ] `tests/worked_examples.rs`

- [ ] `examples/measure_evm.rs`

</details>

<details>
<summary>crates/axeyum-lean-import (145 files)</summary>

- [ ] `src/candidate_transport.rs`
- [ ] `src/checked_theorem_receipt.rs`
- [ ] `src/contract_residualization.rs`
- [ ] `src/identity.rs`
- [ ] `src/lib.rs`
- [ ] `src/nat_le_brecon_substitution.rs`
- [ ] `src/nat_no_confusion_substitution.rs`
- [ ] `src/nat_order_substitution.rs`
- [ ] `src/producers/bounded_application.rs`
- [ ] `src/producers/bounded_induction.rs`
- [ ] `src/producers/conclusion_directed_application.rs`
- [ ] `src/producers/mod.rs`
- [ ] `src/producers/modeq_family.rs`
- [ ] `src/semantic_contract_receipt.rs`
- [ ] `src/source_delta_trace.rs`
- [ ] `src/statement_goal_record.rs`
- [ ] `src/tactic_bridge.rs`
- [ ] `src/tactic_bridge/tests.rs`
- [ ] `src/theorem_composition.rs`
- [ ] `src/theorem_composition/tests.rs`
- [ ] `src/theorem_specialization.rs`
- [ ] `src/thin_adapter.rs`
- [ ] `src/trace_contract_receipt.rs`
- [ ] `src/trace_contract_theorem_receipt.rs`
- [ ] `src/trusted_substitution.rs`
- [ ] `src/type_slice.rs`
- [ ] `src/type_slice_receipt.rs`

- [ ] `tests/brecon_reduction.rs`
- [ ] `tests/checked_interchange_credited_roots.rs`
- [ ] `tests/checked_theorem_receipt.rs`
- [ ] `tests/contract_residualization.rs`
- [ ] `tests/declaration_identity.rs`
- [ ] `tests/export_round_trip.rs`
- [ ] `tests/imported_composition_footprint.rs`
- [ ] `tests/imported_fact_evidence.rs`
- [ ] `tests/lean4export_v31.rs`
- [ ] `tests/modeq_family_operation.rs`
- [ ] `tests/official_construct_matrix.rs`
- [ ] `tests/official_mutual_inductive_groups.rs`
- [ ] `tests/official_nested_inductive_groups.rs`
- [ ] `tests/official_recursive_computation.rs`
- [ ] `tests/real_lean_wire_differential.rs`
- [ ] `tests/recursor_k_flag_is_validated.rs`
- [ ] `tests/recursor_universe_params_must_be_bound.rs`
- [ ] `tests/semantic_function_contract.rs`
- [ ] `tests/source_delta_trace.rs`
- [ ] `tests/statement_adapter.rs`
- [ ] `tests/statement_goal_record.rs`
- [ ] `tests/statement_reflexivity_operation.rs`
- [ ] `tests/strict_positivity_propagation.rs`
- [ ] `tests/thin_lean_adapter_goal_pack.rs`
- [ ] `tests/trace_contract_receipt.rs`
- [ ] `tests/trace_contract_theorem_receipt.rs`
- [ ] `tests/type_slice_generalization.rs`
- [ ] `tests/wire_mutation_corpus.rs`

- [ ] `examples/auto_param_closure_probe.rs`
- [ ] `examples/axeyum_sidecar.rs`
- [ ] `examples/axeyum_tactic_probe.rs`
- [ ] `examples/bounded_induction_operation.rs`
- [ ] `examples/clean_dvd_antisymm.rs`
- [ ] `examples/conclusion_directed_transport_probe.rs`
- [ ] `examples/coprime_target_support_audit.rs`
- [ ] `examples/declaration_blocker_path_batch_audit.rs`
- [ ] `examples/declaration_dependency_path_audit.rs`
- [ ] `examples/declaration_identity_compare.rs`
- [ ] `examples/euclidean_bounded_dependency_footprint_audit.rs`
- [ ] `examples/euclidean_dependency_footprint_audit.rs`
- [ ] `examples/euclidean_public_equation_carrier_audit.rs`
- [ ] `examples/fib_addition_capsule.rs`
- [ ] `examples/imported_candidate_descriptor.rs`
- [ ] `examples/imported_candidate_statement_capsule.rs`
- [ ] `examples/imported_candidate_transport_probe.rs`
- [ ] `examples/imported_definition_descriptor.rs`
- [ ] `examples/imported_definition_reflexivity_footprint.rs`
- [ ] `examples/imported_implementation_demand.rs`
- [ ] `examples/int_add_comm_cancel_right_capsule.rs`
- [ ] `examples/int_add_neg_cancel_right_capsule.rs`
- [ ] `examples/int_even_arithmetic_composition.rs`
- [ ] `examples/int_even_decision_clean_composition.rs`
- [ ] `examples/int_even_direction_composition.rs`
- [ ] `examples/int_even_iff_exact_composition.rs`
- [ ] `examples/int_fib_add_one_composition.rs`
- [ ] `examples/int_fib_add_two_composition.rs`
- [ ] `examples/int_fib_dvd_exact.rs`
- [ ] `examples/int_fib_eq_zero_exact.rs`
- [ ] `examples/int_fib_gcd_exact.rs`
- [ ] `examples/int_fib_natabs_exact.rs`
- [ ] `examples/int_fib_neg_clean_instance_composition.rs`
- [ ] `examples/int_fib_neg_clean_outer_residual_composition.rs`
- [ ] `examples/int_fib_neg_concrete_branches_composition.rs`
- [ ] `examples/int_fib_neg_concrete_parity_composition.rs`
- [ ] `examples/int_fib_neg_exact_composition.rs`
- [ ] `examples/int_fib_neg_function_residual_clean_composition.rs`
- [ ] `examples/int_fib_neg_natcast_decision_free_exact.rs`
- [ ] `examples/int_fib_neg_target_leaf_audit.rs`
- [ ] `examples/int_fib_of_nonneg_exact.rs`
- [ ] `examples/int_fib_recurrence_corollary_composition.rs`
- [ ] `examples/int_gcd_contract_residualization.rs`
- [ ] `examples/int_gcd_contract_theorem_control.rs`
- [ ] `examples/int_gcd_fib_exact.rs`
- [ ] `examples/int_gcd_source_delta_trace.rs`
- [ ] `examples/int_gcd_trace_contract_receipt.rs`
- [ ] `examples/int_left_unit_sign_native_capsule.rs`
- [ ] `examples/int_neg_one_pow_parity_composition.rs`
- [ ] `examples/kernel_conformance_check.rs`
- [ ] `examples/lean4export_census.rs`
- [ ] `examples/lean4export_composition.rs`
- [ ] `examples/lean4export_import.rs`
- [ ] `examples/modeq_family_operation.rs`
- [ ] `examples/nat_add_reduction_probe.rs`
- [ ] `examples/nat_even_arithmetic_composition.rs`
- [ ] `examples/nat_fib_eq_zero_exact.rs`
- [ ] `examples/nat_fib_gcd_surface_audit.rs`
- [ ] `examples/nat_fib_iterate_recurrence.rs`
- [ ] `examples/nat_fib_le_fib_succ_order_recurrence.rs`
- [ ] `examples/nat_fib_native_definition_probe.rs`
- [ ] `examples/nat_fib_pos_exact.rs`
- [ ] `examples/nat_gcd_fib_add_self_exact.rs`
- [ ] `examples/nat_gcd_succ_specialization.rs`
- [ ] `examples/nat_mod_invariant_specialization.rs`
- [ ] `examples/nat_prelude_composition_probe.rs`
- [ ] `examples/native_candidate_transport_probe.rs`
- [ ] `examples/official_coprime_factor_cancellation_composition.rs`
- [ ] `examples/official_gcd_balanced_bezout_composition.rs`
- [ ] `examples/probe_bounded_iterate_recurrence_order_boundary.rs`
- [ ] `examples/proposition_compatibility_audit.rs`
- [ ] `examples/relation_goal_probe.rs`
- [ ] `examples/row4_import_probe.rs`
- [ ] `examples/semantic_abstraction_census.rs`
- [ ] `examples/semantic_contract_target_census.rs`
- [ ] `examples/statement_adapter_import.rs`
- [ ] `examples/statement_goal_record.rs`
- [ ] `examples/statement_import_census.rs`
- [ ] `examples/statement_reflexivity_coverage.rs`
- [ ] `examples/statement_reflexivity_operation.rs`
- [ ] `examples/statement_reflexivity_support/mod.rs`
- [ ] `examples/string_literal_reduction_probe.rs`
- [ ] `examples/support/fib_coprime.rs`
- [ ] `examples/support/fib_gcd_shift.rs`
- [ ] `examples/support/official_gcd_balanced_bezout.rs`
- [ ] `examples/theorem_footprint_batch_audit.rs`
- [ ] `examples/theorem_goal_identity_audit.rs`
- [ ] `examples/theorem_root_audit.rs`
- [ ] `examples/type_slice_replay.rs`
- [ ] `examples/wf_recursion_decline_probe.rs`

</details>

<details>
<summary>crates/axeyum-lean-kernel (835 files)</summary>

- [ ] `src/arith_model.rs`
- [ ] `src/arith_model/arith_model_tests.rs`
- [ ] `src/arith_prelude.rs`
- [ ] `src/arith_prelude/arith_prelude_tests.rs`
- [ ] `src/characterization.rs`
- [ ] `src/characterization/characterization_tests.rs`
- [ ] `src/characterization/int.rs`
- [ ] `src/characterization/int_categoricity.rs`
- [ ] `src/characterization/nat.rs`
- [ ] `src/characterization/ops.rs`
- [ ] `src/characterization/universal_property.rs`
- [ ] `src/complex.rs`
- [ ] `src/complex/algebra_instance.rs`
- [ ] `src/complex/cas_bridge_tests.rs`
- [ ] `src/complex/cauchy_riemann.rs`
- [ ] `src/complex/complex_tests.rs`
- [ ] `src/complex/components.rs`
- [ ] `src/complex/components_tests.rs`
- [ ] `src/complex/deriv.rs`
- [ ] `src/complex/estimates.rs`
- [ ] `src/complex/estimates_tests.rs`
- [ ] `src/complex/leibniz.rs`
- [ ] `src/complex/poly.rs`
- [ ] `src/complex/polyderiv.rs`
- [ ] `src/complex/ring.rs`
- [ ] `src/complex/uc_closure.rs`
- [ ] `src/complex/uc_closure_tests.rs`
- [ ] `src/creal.rs`
- [ ] `src/creal/algebra_instance.rs`
- [ ] `src/creal/alternating.rs`
- [ ] `src/creal/archimedean.rs`
- [ ] `src/creal/archimedean_squeeze.rs`
- [ ] `src/creal/cancellation.rs`
- [ ] `src/creal/completeness.rs`
- [ ] `src/creal/congruence.rs`
- [ ] `src/creal/convergence.rs`
- [ ] `src/creal/cos_sign.rs`
- [ ] `src/creal/cotransitivity.rs`
- [ ] `src/creal/creal_tests.rs`
- [ ] `src/creal/crossing.rs`
- [ ] `src/creal/density.rs`
- [ ] `src/creal/deriv_unique.rs`
- [ ] `src/creal/derivative.rs`
- [ ] `src/creal/evt_row1.rs`
- [ ] `src/creal/exp_fn.rs`
- [ ] `src/creal/exponential.rs`
- [ ] `src/creal/extreme_value.rs`
- [ ] `src/creal/fermat.rs`
- [ ] `src/creal/field.rs`
- [ ] `src/creal/field_setoid_instance.rs`
- [ ] `src/creal/geometric.rs`
- [ ] `src/creal/integral.rs`
- [ ] `src/creal/inventory.rs`
- [ ] `src/creal/inventory/algebra_instance.rs`
- [ ] `src/creal/inventory/alternating.rs`
- [ ] `src/creal/inventory/archimedean.rs`
- [ ] `src/creal/inventory/archimedean_squeeze.rs`
- [ ] `src/creal/inventory/base.rs`
- [ ] `src/creal/inventory/cancellation.rs`
- [ ] `src/creal/inventory/completeness.rs`
- [ ] `src/creal/inventory/congruence.rs`
- [ ] `src/creal/inventory/convergence.rs`
- [ ] `src/creal/inventory/cos_sign.rs`
- [ ] `src/creal/inventory/cotransitivity.rs`
- [ ] `src/creal/inventory/crossing.rs`
- [ ] `src/creal/inventory/density.rs`
- [ ] `src/creal/inventory/deriv_unique.rs`
- [ ] `src/creal/inventory/derivative.rs`
- [ ] `src/creal/inventory/evt_row1.rs`
- [ ] `src/creal/inventory/exp_fn.rs`
- [ ] `src/creal/inventory/exponential.rs`
- [ ] `src/creal/inventory/extreme_value.rs`
- [ ] `src/creal/inventory/fermat.rs`
- [ ] `src/creal/inventory/field.rs`
- [ ] `src/creal/inventory/field_setoid_instance.rs`
- [ ] `src/creal/inventory/geometric.rs`
- [ ] `src/creal/inventory/integral.rs`
- [ ] `src/creal/inventory/inverse.rs`
- [ ] `src/creal/inventory/inverse_fn.rs`
- [ ] `src/creal/inventory/ivt.rs`
- [ ] `src/creal/inventory/ivt_boundary.rs`
- [ ] `src/creal/inventory/lattice.rs`
- [ ] `src/creal/inventory/lub_boundary.rs`
- [ ] `src/creal/inventory/monotone.rs`
- [ ] `src/creal/inventory/mul_self_zero.rs`
- [ ] `src/creal/inventory/mvt.rs`
- [ ] `src/creal/inventory/omniscience.rs`
- [ ] `src/creal/inventory/order_extra.rs`
- [ ] `src/creal/inventory/pi.rs`
- [ ] `src/creal/inventory/polynomial.rs`
- [ ] `src/creal/inventory/power.rs`
- [ ] `src/creal/inventory/power_series.rs`
- [ ] `src/creal/inventory/product.rs`
- [ ] `src/creal/inventory/ratio_test.rs`
- [ ] `src/creal/inventory/rolle.rs`
- [ ] `src/creal/inventory/series.rs`
- [ ] `src/creal/inventory/speedup.rs`
- [ ] `src/creal/inventory/sqrt.rs`
- [ ] `src/creal/inventory/sup_laws.rs`
- [ ] `src/creal/inventory/supremum.rs`
- [ ] `src/creal/inventory/trig.rs`
- [ ] `src/creal/inventory/trig_fn.rs`
- [ ] `src/creal/inventory/uniform_continuity.rs`
- [ ] `src/creal/inventory/uniform_convergence.rs`
- [ ] `src/creal/inverse.rs`
- [ ] `src/creal/inverse_fn.rs`
- [ ] `src/creal/ivt.rs`
- [ ] `src/creal/ivt_boundary.rs`
- [ ] `src/creal/lattice.rs`
- [ ] `src/creal/linarith_bridge.rs`
- [ ] `src/creal/lub_boundary.rs`
- [ ] `src/creal/lub_boundary_tests.rs`
- [ ] `src/creal/monotone.rs`
- [ ] `src/creal/mul_self_zero.rs`
- [ ] `src/creal/mvt.rs`
- [ ] `src/creal/omniscience.rs`
- [ ] `src/creal/omniscience_tests.rs`
- [ ] `src/creal/order_extra.rs`
- [ ] `src/creal/pi.rs`
- [ ] `src/creal/polynomial.rs`
- [ ] `src/creal/power.rs`
- [ ] `src/creal/power_series.rs`
- [ ] `src/creal/power_series_tests.rs`
- [ ] `src/creal/product.rs`
- [ ] `src/creal/ratio_test.rs`
- [ ] `src/creal/ring_helpers.rs`
- [ ] `src/creal/rolle.rs`
- [ ] `src/creal/series.rs`
- [ ] `src/creal/speedup.rs`
- [ ] `src/creal/sqrt.rs`
- [ ] `src/creal/steps_generated.rs`
- [ ] `src/creal/sup_laws.rs`
- [ ] `src/creal/supremum.rs`
- [ ] `src/creal/trig.rs`
- [ ] `src/creal/trig_fn.rs`
- [ ] `src/creal/uniform_continuity.rs`
- [ ] `src/creal/uniform_convergence.rs`
- [ ] `src/creal_model.rs`
- [ ] `src/creal_model/creal_model_tests.rs`
- [ ] `src/creal_point.rs`
- [ ] `src/creal_point/angle.rs`
- [ ] `src/creal_point/conic.rs`
- [ ] `src/creal_point/creal_point_tests.rs`
- [ ] `src/creal_point/isometry.rs`
- [ ] `src/cross_prelude_collision_tests.rs`
- [ ] `src/decide.rs`
- [ ] `src/decide/cost.rs`
- [ ] `src/decide/int.rs`
- [ ] `src/decide/int/tests.rs`
- [ ] `src/decide/rat.rs`
- [ ] `src/decide/rat/tests.rs`
- [ ] `src/decide/setoid_boundary.rs`
- [ ] `src/decide/tests.rs`
- [ ] `src/env.rs`
- [ ] `src/env/env_tests.rs`
- [ ] `src/expr.rs`
- [ ] `src/fo_code.rs`
- [ ] `src/fo_code/tests.rs`
- [ ] `src/fo_decode.rs`
- [ ] `src/fo_decode/tests.rs`
- [ ] `src/fo_numbering.rs`
- [ ] `src/fo_numbering/tests.rs`
- [ ] `src/fo_order.rs`
- [ ] `src/fo_order/tests.rs`
- [ ] `src/fo_provable.rs`
- [ ] `src/fo_provable/tests.rs`
- [ ] `src/fo_robinson.rs`
- [ ] `src/fo_robinson/tests.rs`
- [ ] `src/fo_roundtrip.rs`
- [ ] `src/fo_roundtrip/tests.rs`
- [ ] `src/fo_semantics.rs`
- [ ] `src/fo_semantics/tests.rs`
- [ ] `src/fo_soundness.rs`
- [ ] `src/fo_soundness/tests.rs`
- [ ] `src/fo_substitution.rs`
- [ ] `src/fo_substitution/tests.rs`
- [ ] `src/fo_syntax.rs`
- [ ] `src/fo_syntax/tests.rs`
- [ ] `src/geo.rs`
- [ ] `src/geo/affine.rs`
- [ ] `src/geo/geo_tests.rs`
- [ ] `src/geo/qaffine.rs`
- [ ] `src/geo/qplane.rs`
- [ ] `src/geo/raffine.rs`
- [ ] `src/geo/rplane.rs`
- [ ] `src/inductive.rs`
- [ ] `src/inductive/inductive_tests.rs`
- [ ] `src/int_prelude.rs`
- [ ] `src/int_prelude/add_basics.rs`
- [ ] `src/int_prelude/algebra.rs`
- [ ] `src/int_prelude/bezout_witnesses.rs`
- [ ] `src/int_prelude/cas_crt_bridge_tests.rs`
- [ ] `src/int_prelude/cas_pratt_bridge_tests.rs`
- [ ] `src/int_prelude/crt.rs`
- [ ] `src/int_prelude/decide.rs`
- [ ] `src/int_prelude/defs.rs`
- [ ] `src/int_prelude/division.rs`
- [ ] `src/int_prelude/dvd.rs`
- [ ] `src/int_prelude/dvd_gcd_mirrors.rs`
- [ ] `src/int_prelude/dvd_mul_split.rs`
- [ ] `src/int_prelude/euclid.rs`
- [ ] `src/int_prelude/euler.rs`
- [ ] `src/int_prelude/euler_assembly.rs`
- [ ] `src/int_prelude/euler_prod_coprime.rs`
- [ ] `src/int_prelude/euler_prod_factor.rs`
- [ ] `src/int_prelude/euler_prod_modeq.rs`
- [ ] `src/int_prelude/euler_prod_pow.rs`
- [ ] `src/int_prelude/euler_theorem.rs`
- [ ] `src/int_prelude/euler_totient.rs`
- [ ] `src/int_prelude/euler_unit_preserve.rs`
- [ ] `src/int_prelude/euler_unit_range.rs`
- [ ] `src/int_prelude/exists_gcd_one.rs`
- [ ] `src/int_prelude/fermat_two_squares.rs`
- [ ] `src/int_prelude/fermat_two_squares_tests.rs`
- [ ] `src/int_prelude/fibonacci.rs`
- [ ] `src/int_prelude/first_supplementary.rs`
- [ ] `src/int_prelude/first_supplementary_residue.rs`
- [ ] `src/int_prelude/gauss_assembly.rs`
- [ ] `src/int_prelude/gauss_factorial_coprime.rs`
- [ ] `src/int_prelude/gauss_factorial_product.rs`
- [ ] `src/int_prelude/gauss_sign_product.rs`
- [ ] `src/int_prelude/gauss_term_congruence.rs`
- [ ] `src/int_prelude/gcd.rs`
- [ ] `src/int_prelude/gcd_dvd_iff.rs`
- [ ] `src/int_prelude/gcd_scaled_mirrors.rs`
- [ ] `src/int_prelude/int_prelude_tests.rs`
- [ ] `src/int_prelude/modeq.rs`
- [ ] `src/int_prelude/modeq_cancel_div_gcd.rs`
- [ ] `src/int_prelude/modeq_family.rs`
- [ ] `src/int_prelude/modinv.rs`
- [ ] `src/int_prelude/mult_order.rs`
- [ ] `src/int_prelude/mult_order_tests.rs`
- [ ] `src/int_prelude/nat_abs.rs`
- [ ] `src/int_prelude/nat_abs_mirrors.rs`
- [ ] `src/int_prelude/ops.rs`
- [ ] `src/int_prelude/order.rs`
- [ ] `src/int_prelude/order_add.rs`
- [ ] `src/int_prelude/order_coercion.rs`
- [ ] `src/int_prelude/order_squares.rs`
- [ ] `src/int_prelude/order_squares_tests.rs`
- [ ] `src/int_prelude/parity.rs`
- [ ] `src/int_prelude/prime_dvd_mul_mirrors.rs`
- [ ] `src/int_prelude/prod.rs`
- [ ] `src/int_prelude/qr_criterion.rs`
- [ ] `src/int_prelude/quadratic_reciprocity.rs`
- [ ] `src/int_prelude/quadratic_reciprocity_tests.rs`
- [ ] `src/int_prelude/rat.rs`
- [ ] `src/int_prelude/ring.rs`
- [ ] `src/int_prelude/second_supplementary.rs`
- [ ] `src/int_prelude/sign.rs`
- [ ] `src/int_prelude/sign_product.rs`
- [ ] `src/int_prelude/statements.rs`
- [ ] `src/int_prelude/sub.rs`
- [ ] `src/int_prelude/sub_nat_nat.rs`
- [ ] `src/int_prelude/sum.rs`
- [ ] `src/int_prelude/sum_maps.rs`
- [ ] `src/int_prelude/sum_maps_tests.rs`
- [ ] `src/int_prelude/two_sided_induction.rs`
- [ ] `src/int_prelude/two_squares.rs`
- [ ] `src/int_prelude/two_squares_tests.rs`
- [ ] `src/int_prelude/wilson.rs`
- [ ] `src/intspace.rs`
- [ ] `src/intspace/bundled.rs`
- [ ] `src/intspace/convergence.rs`
- [ ] `src/intspace/detachable.rs`
- [ ] `src/intspace/generic.rs`
- [ ] `src/intspace/instances.rs`
- [ ] `src/intspace/intspace_tests.rs`
- [ ] `src/intspace/l1.rs`
- [ ] `src/intspace/l1_tests.rs`
- [ ] `src/intspace/measure.rs`
- [ ] `src/intspace/probability_bridge.rs`
- [ ] `src/intspace/probability_bridge_tests.rs`
- [ ] `src/ipc_eval.rs`
- [ ] `src/ipc_heyting.rs`
- [ ] `src/ipc_provable.rs`
- [ ] `src/ipc_soundness.rs`
- [ ] `src/ipc_soundness/tests.rs`
- [ ] `src/lean_export.rs`
- [ ] `src/lean_pp.rs`
- [ ] `src/lean_read.rs`
- [ ] `src/level.rs`
- [ ] `src/lib.rs`
- [ ] `src/linarith.rs`
- [ ] `src/linarith/cost.rs`
- [ ] `src/linarith/generic.rs`
- [ ] `src/linarith/int.rs`
- [ ] `src/linarith/int_tests.rs`
- [ ] `src/linarith/nat.rs`
- [ ] `src/linarith/tests.rs`
- [ ] `src/list_prelude.rs`
- [ ] `src/list_prelude/bridge.rs`
- [ ] `src/list_prelude/bridge/bridge_tests.rs`
- [ ] `src/list_prelude/list_prelude_tests.rs`
- [ ] `src/list_prelude/ops.rs`
- [ ] `src/list_prelude/ops/ops_tests.rs`
- [ ] `src/list_prelude/perm.rs`
- [ ] `src/list_prelude/perm/perm_tests.rs`
- [ ] `src/list_prelude/theorems.rs`
- [ ] `src/metric.rs`
- [ ] `src/metric/compactness.rs`
- [ ] `src/metric/continuity.rs`
- [ ] `src/metric/interval.rs`
- [ ] `src/metric/metric_tests.rs`
- [ ] `src/metric/subspace.rs`
- [ ] `src/metric_completion.rs`
- [ ] `src/metric_completion/metric_completion_tests.rs`
- [ ] `src/metric_prod.rs`
- [ ] `src/metric_prod/metric_prod_tests.rs`
- [ ] `src/name.rs`
- [ ] `src/nat_prelude.rs`
- [ ] `src/nat_prelude/abundant_deficient.rs`
- [ ] `src/nat_prelude/abundant_deficient_lemmas.rs`
- [ ] `src/nat_prelude/abundant_deficient_tests.rs`
- [ ] `src/nat_prelude/add_basics.rs`
- [ ] `src/nat_prelude/add_choose_div.rs`
- [ ] `src/nat_prelude/add_choose_div_tests.rs`
- [ ] `src/nat_prelude/add_desc_factorial_asc_factorial.rs`
- [ ] `src/nat_prelude/add_desc_factorial_asc_factorial_tests.rs`
- [ ] `src/nat_prelude/add_factorial_le.rs`
- [ ] `src/nat_prelude/add_factorial_le_tests.rs`
- [ ] `src/nat_prelude/add_factorial_lt.rs`
- [ ] `src/nat_prelude/add_pos.rs`
- [ ] `src/nat_prelude/algebra.rs`
- [ ] `src/nat_prelude/and_or_distrib.rs`
- [ ] `src/nat_prelude/arith_functions.rs`
- [ ] `src/nat_prelude/arith_functions_family.rs`
- [ ] `src/nat_prelude/arith_functions_family_tests.rs`
- [ ] `src/nat_prelude/arith_functions_tests.rs`
- [ ] `src/nat_prelude/asc_factorial.rs`
- [ ] `src/nat_prelude/asc_factorial_div.rs`
- [ ] `src/nat_prelude/asc_factorial_div_tests.rs`
- [ ] `src/nat_prelude/avg_pair.rs`
- [ ] `src/nat_prelude/avg_pair_tests.rs`
- [ ] `src/nat_prelude/base_induction.rs`
- [ ] `src/nat_prelude/bezout.rs`
- [ ] `src/nat_prelude/binary.rs`
- [ ] `src/nat_prelude/binary_rec.rs`
- [ ] `src/nat_prelude/binomial.rs`
- [ ] `src/nat_prelude/bit_decode.rs`
- [ ] `src/nat_prelude/bit_extra.rs`
- [ ] `src/nat_prelude/bit_extra_tests.rs`
- [ ] `src/nat_prelude/bit_order.rs`
- [ ] `src/nat_prelude/bits.rs`
- [ ] `src/nat_prelude/bitwise.rs`
- [ ] `src/nat_prelude/ble.rs`
- [ ] `src/nat_prelude/cantor.rs`
- [ ] `src/nat_prelude/cardinality.rs`
- [ ] `src/nat_prelude/catalan.rs`
- [ ] `src/nat_prelude/category_setoid.rs`
- [ ] `src/nat_prelude/category_setoid/groups.rs`
- [ ] `src/nat_prelude/category_setoid/groups/groups_tests.rs`
- [ ] `src/nat_prelude/category_setoid/products.rs`
- [ ] `src/nat_prelude/category_setoid/products/products_tests.rs`
- [ ] `src/nat_prelude/central_binomial.rs`
- [ ] `src/nat_prelude/central_binomial_tests.rs`
- [ ] `src/nat_prelude/choose.rs`
- [ ] `src/nat_prelude/choose_factorial_add.rs`
- [ ] `src/nat_prelude/choose_factorial_add_tests.rs`
- [ ] `src/nat_prelude/clog.rs`
- [ ] `src/nat_prelude/computability.rs`
- [ ] `src/nat_prelude/computability_tests.rs`
- [ ] `src/nat_prelude/coprime_lemmas.rs`
- [ ] `src/nat_prelude/coprime_mul_add_mul_ne_mul.rs`
- [ ] `src/nat_prelude/count_and_div_max_pow.rs`
- [ ] `src/nat_prelude/count_range_bij.rs`
- [ ] `src/nat_prelude/count_range_bij_tests.rs`
- [ ] `src/nat_prelude/count_range_permute.rs`
- [ ] `src/nat_prelude/count_range_reversal.rs`
- [ ] `src/nat_prelude/crt.rs`
- [ ] `src/nat_prelude/defs.rs`
- [ ] `src/nat_prelude/desc_factorial.rs`
- [ ] `src/nat_prelude/diagonal.rs`
- [ ] `src/nat_prelude/dist.rs`
- [ ] `src/nat_prelude/dist_more2.rs`
- [ ] `src/nat_prelude/div_mod_lemmas.rs`
- [ ] `src/nat_prelude/divisibility.rs`
- [ ] `src/nat_prelude/division.rs`
- [ ] `src/nat_prelude/divisor_sum_scale.rs`
- [ ] `src/nat_prelude/divisor_valuation.rs`
- [ ] `src/nat_prelude/divisor_valuation_tests.rs`
- [ ] `src/nat_prelude/draw11_mirrors.rs`
- [ ] `src/nat_prelude/dvd_add_iff_left.rs`
- [ ] `src/nat_prelude/dvd_mul_split.rs`
- [ ] `src/nat_prelude/eisenstein_floor_min_free.rs`
- [ ] `src/nat_prelude/eisenstein_floor_min_free_tests.rs`
- [ ] `src/nat_prelude/eisenstein_lattice.rs`
- [ ] `src/nat_prelude/eisenstein_lattice_tests.rs`
- [ ] `src/nat_prelude/eisenstein_lemma.rs`
- [ ] `src/nat_prelude/eisenstein_lemma_tests.rs`
- [ ] `src/nat_prelude/eisenstein_side.rs`
- [ ] `src/nat_prelude/eisenstein_side_tests.rs`
- [ ] `src/nat_prelude/euler.rs`
- [ ] `src/nat_prelude/even_add_family.rs`
- [ ] `src/nat_prelude/even_div.rs`
- [ ] `src/nat_prelude/factorization.rs`
- [ ] `src/nat_prelude/factorization_lcm.rs`
- [ ] `src/nat_prelude/factorization_multiset.rs`
- [ ] `src/nat_prelude/factorization_multiset_tests.rs`
- [ ] `src/nat_prelude/factorization_root.rs`
- [ ] `src/nat_prelude/factorization_root_tests.rs`
- [ ] `src/nat_prelude/fermat.rs`
- [ ] `src/nat_prelude/fermat_number.rs`
- [ ] `src/nat_prelude/fermat_number_mirrors.rs`
- [ ] `src/nat_prelude/fermat_witness.rs`
- [ ] `src/nat_prelude/fib_extra.rs`
- [ ] `src/nat_prelude/fib_extra_tests.rs`
- [ ] `src/nat_prelude/fibonacci.rs`
- [ ] `src/nat_prelude/field_setoid.rs`
- [ ] `src/nat_prelude/field_setoid_tests.rs`
- [ ] `src/nat_prelude/find_greatest.rs`
- [ ] `src/nat_prelude/find_greatest_tests.rs`
- [ ] `src/nat_prelude/finite.rs`
- [ ] `src/nat_prelude/finite_set.rs`
- [ ] `src/nat_prelude/finset.rs`
- [ ] `src/nat_prelude/finset_pigeonhole_tests.rs`
- [ ] `src/nat_prelude/finset_singleton.rs`
- [ ] `src/nat_prelude/finset_singleton_tests.rs`
- [ ] `src/nat_prelude/finset_tests.rs`
- [ ] `src/nat_prelude/floor_count.rs`
- [ ] `src/nat_prelude/floor_count_tests.rs`
- [ ] `src/nat_prelude/gauss_fold_sum.rs`
- [ ] `src/nat_prelude/gauss_fold_sum_tests.rs`
- [ ] `src/nat_prelude/gauss_lemma.rs`
- [ ] `src/nat_prelude/gauss_residue_reconcile.rs`
- [ ] `src/nat_prelude/gauss_residue_reconcile_tests.rs`
- [ ] `src/nat_prelude/gcd.rs`
- [ ] `src/nat_prelude/gcd_dvd_mirrors.rs`
- [ ] `src/nat_prelude/gcd_mul_right.rs`
- [ ] `src/nat_prelude/gcd_mul_right_mirrors.rs`
- [ ] `src/nat_prelude/graph.rs`
- [ ] `src/nat_prelude/graph_tests.rs`
- [ ] `src/nat_prelude/group.rs`
- [ ] `src/nat_prelude/half_ceil_parity.rs`
- [ ] `src/nat_prelude/hall.rs`
- [ ] `src/nat_prelude/hall_descent.rs`
- [ ] `src/nat_prelude/hall_descent_tests.rs`
- [ ] `src/nat_prelude/hall_marriage.rs`
- [ ] `src/nat_prelude/hall_marriage_tests.rs`
- [ ] `src/nat_prelude/hall_sufficiency.rs`
- [ ] `src/nat_prelude/hall_sufficiency_tests.rs`
- [ ] `src/nat_prelude/hall_tests.rs`
- [ ] `src/nat_prelude/hall_theorem.rs`
- [ ] `src/nat_prelude/hall_theorem_tests.rs`
- [ ] `src/nat_prelude/helpers.rs`
- [ ] `src/nat_prelude/ideal_setoid.rs`
- [ ] `src/nat_prelude/image_group.rs`
- [ ] `src/nat_prelude/inclusion_exclusion.rs`
- [ ] `src/nat_prelude/inclusion_exclusion_tests.rs`
- [ ] `src/nat_prelude/injective_decide.rs`
- [ ] `src/nat_prelude/irrational.rs`
- [ ] `src/nat_prelude/land.rs`
- [ ] `src/nat_prelude/land_div_two.rs`
- [ ] `src/nat_prelude/land_low_bit.rs`
- [ ] `src/nat_prelude/land_self.rs`
- [ ] `src/nat_prelude/lattice_count.rs`
- [ ] `src/nat_prelude/lcm.rs`
- [ ] `src/nat_prelude/lcm_gcd_lemmas.rs`
- [ ] `src/nat_prelude/ldiff.rs`
- [ ] `src/nat_prelude/least_number.rs`
- [ ] `src/nat_prelude/log.rs`
- [ ] `src/nat_prelude/log2.rs`
- [ ] `src/nat_prelude/log_clog_mirrors.rs`
- [ ] `src/nat_prelude/log_clog_order.rs`
- [ ] `src/nat_prelude/lor.rs`
- [ ] `src/nat_prelude/min_fac.rs`
- [ ] `src/nat_prelude/min_fac_dvd.rs`
- [ ] `src/nat_prelude/min_fac_dvd_tests.rs`
- [ ] `src/nat_prelude/minmax.rs`
- [ ] `src/nat_prelude/minmax_lemmas.rs`
- [ ] `src/nat_prelude/minmax_lemmas_tests.rs`
- [ ] `src/nat_prelude/minmax_tests.rs`
- [ ] `src/nat_prelude/mod_mul_lemmas.rs`
- [ ] `src/nat_prelude/modeq_add_cancel.rs`
- [ ] `src/nat_prelude/modeq_add_le_of_lt.rs`
- [ ] `src/nat_prelude/modeq_cancel_div_gcd.rs`
- [ ] `src/nat_prelude/modular.rs`
- [ ] `src/nat_prelude/module_setoid.rs`
- [ ] `src/nat_prelude/mul_order_lemmas.rs`
- [ ] `src/nat_prelude/multichoose.rs`
- [ ] `src/nat_prelude/multiset.rs`
- [ ] `src/nat_prelude/multiset_prod.rs`
- [ ] `src/nat_prelude/multiset_prod_tests.rs`
- [ ] `src/nat_prelude/multiset_select.rs`
- [ ] `src/nat_prelude/multiset_select_tests.rs`
- [ ] `src/nat_prelude/multiset_tests.rs`
- [ ] `src/nat_prelude/nat_prelude_tests.rs`
- [ ] `src/nat_prelude/no_confusion.rs`
- [ ] `src/nat_prelude/nth.rs`
- [ ] `src/nat_prelude/nth_root.rs`
- [ ] `src/nat_prelude/omniscience.rs`
- [ ] `src/nat_prelude/omniscience_tests.rs`
- [ ] `src/nat_prelude/ops.rs`
- [ ] `src/nat_prelude/order.rs`
- [ ] `src/nat_prelude/order_extra.rs`
- [ ] `src/nat_prelude/order_more.rs`
- [ ] `src/nat_prelude/parity.rs`
- [ ] `src/nat_prelude/parity_div.rs`
- [ ] `src/nat_prelude/perfect.rs`
- [ ] `src/nat_prelude/permutation.rs`
- [ ] `src/nat_prelude/polynomial_setoid.rs`
- [ ] `src/nat_prelude/pow_add_prime.rs`
- [ ] `src/nat_prelude/powsq.rs`
- [ ] `src/nat_prelude/prime_char.rs`
- [ ] `src/nat_prelude/prime_counting.rs`
- [ ] `src/nat_prelude/prime_counting_bounds.rs`
- [ ] `src/nat_prelude/prime_counting_bounds_tests.rs`
- [ ] `src/nat_prelude/prime_dvd_factorial_lcm.rs`
- [ ] `src/nat_prelude/prime_dvd_mirrors.rs`
- [ ] `src/nat_prelude/primes.rs`
- [ ] `src/nat_prelude/primorial.rs`
- [ ] `src/nat_prelude/primorial_tests.rs`
- [ ] `src/nat_prelude/primrec.rs`
- [ ] `src/nat_prelude/primrec_tests.rs`
- [ ] `src/nat_prelude/quadratic_reciprocity_count.rs`
- [ ] `src/nat_prelude/quadratic_reciprocity_count_tests.rs`
- [ ] `src/nat_prelude/rado.rs`
- [ ] `src/nat_prelude/rado_tests.rs`
- [ ] `src/nat_prelude/ramsey.rs`
- [ ] `src/nat_prelude/ramsey_tests.rs`
- [ ] `src/nat_prelude/rec_agreement.rs`
- [ ] `src/nat_prelude/rectangle.rs`
- [ ] `src/nat_prelude/rel_prime.rs`
- [ ] `src/nat_prelude/relation.rs`
- [ ] `src/nat_prelude/restrict_pair.rs`
- [ ] `src/nat_prelude/size_extra.rs`
- [ ] `src/nat_prelude/size_extra_tests.rs`
- [ ] `src/nat_prelude/size_order.rs`
- [ ] `src/nat_prelude/size_order_tests.rs`
- [ ] `src/nat_prelude/sqrt.rs`
- [ ] `src/nat_prelude/squarefree.rs`
- [ ] `src/nat_prelude/steps.rs`
- [ ] `src/nat_prelude/stirling.rs`
- [ ] `src/nat_prelude/stirling_lemmas.rs`
- [ ] `src/nat_prelude/stirling_lemmas_tests.rs`
- [ ] `src/nat_prelude/stirling_tests.rs`
- [ ] `src/nat_prelude/strong_induction.rs`
- [ ] `src/nat_prelude/structures.rs`
- [ ] `src/nat_prelude/structures_setoid.rs`
- [ ] `src/nat_prelude/subgroup_setoid.rs`
- [ ] `src/nat_prelude/subset_product.rs`
- [ ] `src/nat_prelude/subset_search.rs`
- [ ] `src/nat_prelude/subset_search_tests.rs`
- [ ] `src/nat_prelude/subset_sum.rs`
- [ ] `src/nat_prelude/subset_sum_tests.rs`
- [ ] `src/nat_prelude/subset_sums.rs`
- [ ] `src/nat_prelude/subset_sums_masked.rs`
- [ ] `src/nat_prelude/subset_sums_masked_tests.rs`
- [ ] `src/nat_prelude/subset_sums_tests.rs`
- [ ] `src/nat_prelude/sum_range_permute.rs`
- [ ] `src/nat_prelude/sum_range_permute_tests.rs`
- [ ] `src/nat_prelude/testbit_bitwise.rs`
- [ ] `src/nat_prelude/totient.rs`
- [ ] `src/nat_prelude/totient_dvd_chain.rs`
- [ ] `src/nat_prelude/totient_gcd_mul.rs`
- [ ] `src/nat_prelude/totient_lemmas.rs`
- [ ] `src/nat_prelude/totient_mul.rs`
- [ ] `src/nat_prelude/totient_mul_coprime.rs`
- [ ] `src/nat_prelude/totient_multiplicative.rs`
- [ ] `src/nat_prelude/totient_prime_pow.rs`
- [ ] `src/nat_prelude/transposition.rs`
- [ ] `src/nat_prelude/unpair.rs`
- [ ] `src/nat_prelude/unpair_tests.rs`
- [ ] `src/nat_prelude/vandermonde.rs`
- [ ] `src/nat_prelude/vector_space.rs`
- [ ] `src/nat_prelude/vector_space_exchange.rs`
- [ ] `src/nat_prelude/vector_space_exchange_tests.rs`
- [ ] `src/nat_prelude/vector_space_steinitz.rs`
- [ ] `src/nat_prelude/vector_space_steinitz_tests.rs`
- [ ] `src/nat_prelude/vector_space_tests.rs`
- [ ] `src/nat_prelude/xor.rs`
- [ ] `src/nat_prelude/xor_algebra.rs`
- [ ] `src/nat_prelude/xor_order.rs`
- [ ] `src/nat_prelude/xor_parity.rs`
- [ ] `src/nat_prelude/xor_trichotomy.rs`
- [ ] `src/prelude.rs`
- [ ] `src/prelude/prelude_tests.rs`
- [ ] `src/prelude_cache.rs`
- [ ] `src/prelude_cache/prelude_cache_tests.rs`
- [ ] `src/proof_plan.rs`
- [ ] `src/psatz.rs`
- [ ] `src/psatz/rat.rs`
- [ ] `src/psatz/rat/tests.rs`
- [ ] `src/psatz/tests.rs`
- [ ] `src/quotient.rs`
- [ ] `src/rat_prelude.rs`
- [ ] `src/rat_prelude/abs.rs`
- [ ] `src/rat_prelude/algebra_ext.rs`
- [ ] `src/rat_prelude/algebra_instances.rs`
- [ ] `src/rat_prelude/archimedean.rs`
- [ ] `src/rat_prelude/bernoulli.rs`
- [ ] `src/rat_prelude/binomial_rat.rs`
- [ ] `src/rat_prelude/binomial_rat_tests.rs`
- [ ] `src/rat_prelude/binomial_s.rs`
- [ ] `src/rat_prelude/binomial_s_tests.rs`
- [ ] `src/rat_prelude/cas_evt_bridge_tests.rs`
- [ ] `src/rat_prelude/cas_extremum_deriv_bridge_tests.rs`
- [ ] `src/rat_prelude/cas_geometry_bridge_tests.rs`
- [ ] `src/rat_prelude/cas_geometry_frac_bridge_tests.rs`
- [ ] `src/rat_prelude/cas_geometry_mul_bridge_tests.rs`
- [ ] `src/rat_prelude/cas_geometry_pair_bridge_tests.rs`
- [ ] `src/rat_prelude/cas_ivt_bridge_tests.rs`
- [ ] `src/rat_prelude/cas_mvt_secant_bridge_tests.rs`
- [ ] `src/rat_prelude/cas_partial_fractions_bridge_tests.rs`
- [ ] `src/rat_prelude/cas_taylor_remainder_bridge_tests.rs`
- [ ] `src/rat_prelude/clear_below.rs`
- [ ] `src/rat_prelude/clear_below_tests.rs`
- [ ] `src/rat_prelude/core.rs`
- [ ] `src/rat_prelude/decidable.rs`
- [ ] `src/rat_prelude/decide.rs`
- [ ] `src/rat_prelude/defs.rs`
- [ ] `src/rat_prelude/det_mul.rs`
- [ ] `src/rat_prelude/det_mul_tests.rs`
- [ ] `src/rat_prelude/diagonal.rs`
- [ ] `src/rat_prelude/echelon.rs`
- [ ] `src/rat_prelude/echelon_invariant.rs`
- [ ] `src/rat_prelude/echelon_invariant_tests.rs`
- [ ] `src/rat_prelude/echelon_section.rs`
- [ ] `src/rat_prelude/echelon_section_tests.rs`
- [ ] `src/rat_prelude/echelon_tests.rs`
- [ ] `src/rat_prelude/field.rs`
- [ ] `src/rat_prelude/field_setoid_instance.rs`
- [ ] `src/rat_prelude/field_setoid_instance_tests.rs`
- [ ] `src/rat_prelude/fourth_moment.rs`
- [ ] `src/rat_prelude/fourth_moment_tests.rs`
- [ ] `src/rat_prelude/group.rs`
- [ ] `src/rat_prelude/lattice.rs`
- [ ] `src/rat_prelude/laws.rs`
- [ ] `src/rat_prelude/leading_index.rs`
- [ ] `src/rat_prelude/leading_index_tests.rs`
- [ ] `src/rat_prelude/matrix.rs`
- [ ] `src/rat_prelude/matrix_det.rs`
- [ ] `src/rat_prelude/matrix_det_mul.rs`
- [ ] `src/rat_prelude/matrix_det_selection.rs`
- [ ] `src/rat_prelude/matrix_invertible.rs`
- [ ] `src/rat_prelude/matrix_invertible_tests.rs`
- [ ] `src/rat_prelude/matrix_n.rs`
- [ ] `src/rat_prelude/matrix_transpose.rs`
- [ ] `src/rat_prelude/model.rs`
- [ ] `src/rat_prelude/nullity.rs`
- [ ] `src/rat_prelude/nullity_tests.rs`
- [ ] `src/rat_prelude/ops.rs`
- [ ] `src/rat_prelude/ordered_ring_ext.rs`
- [ ] `src/rat_prelude/ordered_ring_ext_s.rs`
- [ ] `src/rat_prelude/pivot_bound.rs`
- [ ] `src/rat_prelude/pivot_content.rs`
- [ ] `src/rat_prelude/pivot_content_tests.rs`
- [ ] `src/rat_prelude/polynomial.rs`
- [ ] `src/rat_prelude/pow_bridge.rs`
- [ ] `src/rat_prelude/probability.rs`
- [ ] `src/rat_prelude/probability_s.rs`
- [ ] `src/rat_prelude/probability_s_tests.rs`
- [ ] `src/rat_prelude/product.rs`
- [ ] `src/rat_prelude/product_space.rs`
- [ ] `src/rat_prelude/product_space_tests.rs`
- [ ] `src/rat_prelude/psatz_inequalities.rs`
- [ ] `src/rat_prelude/rank.rs`
- [ ] `src/rat_prelude/rank_bridge.rs`
- [ ] `src/rat_prelude/rank_bridge_tests.rs`
- [ ] `src/rat_prelude/rank_tests.rs`
- [ ] `src/rat_prelude/rat_prelude_tests.rs`
- [ ] `src/rat_prelude/scaling.rs`
- [ ] `src/rat_prelude/statements.rs`
- [ ] `src/rat_prelude/sum.rs`
- [ ] `src/rat_prelude/sum_maps.rs`
- [ ] `src/rat_prelude/sum_maps_tests.rs`
- [ ] `src/rat_prelude/taylor.rs`
- [ ] `src/rat_prelude/vector.rs`
- [ ] `src/rat_prelude/vector_space_instance.rs`
- [ ] `src/rat_prelude/vector_space_instance_tests.rs`
- [ ] `src/ring.rs`
- [ ] `src/ring/cost.rs`
- [ ] `src/ring/generic.rs`
- [ ] `src/ring/int.rs`
- [ ] `src/ring/int/tests.rs`
- [ ] `src/ring/nat.rs`
- [ ] `src/ring/rat.rs`
- [ ] `src/ring/rat/tests.rs`
- [ ] `src/ring/tests.rs`
- [ ] `src/rn.rs`
- [ ] `src/rn/rn_tests.rs`
- [ ] `src/shape_index.rs`
- [ ] `src/shape_index/shape_index_tests.rs`
- [ ] `src/sigma_prelude.rs`
- [ ] `src/sigma_prelude/sigma_prelude_tests.rs`
- [ ] `src/simp.rs`
- [ ] `src/simp/cost.rs`
- [ ] `src/simp/int.rs`
- [ ] `src/simp/int_tests.rs`
- [ ] `src/simp/list.rs`
- [ ] `src/simp/list/tests.rs`
- [ ] `src/simp/nat.rs`
- [ ] `src/simp/tests.rs`
- [ ] `src/stack.rs`
- [ ] `src/string_prelude.rs`
- [ ] `src/string_prelude/all.rs`
- [ ] `src/string_prelude/all_bool.rs`
- [ ] `src/string_prelude/bool_predicates.rs`
- [ ] `src/string_prelude/cancel.rs`
- [ ] `src/string_prelude/char_beq.rs`
- [ ] `src/string_prelude/decidable.rs`
- [ ] `src/string_prelude/foldr.rs`
- [ ] `src/string_prelude/length.rs`
- [ ] `src/string_prelude/length_append.rs`
- [ ] `src/string_prelude/map.rs`
- [ ] `src/string_prelude/monoid.rs`
- [ ] `src/string_prelude/predicates.rs`
- [ ] `src/string_prelude/reverse.rs`
- [ ] `src/string_prelude/str_beq.rs`
- [ ] `src/string_prelude/substr.rs`
- [ ] `src/string_prelude/substr_arithmetic.rs`
- [ ] `src/string_prelude/take_drop.rs`
- [ ] `src/string_prelude/tests.rs`
- [ ] `src/tactic.rs`
- [ ] `src/tactic/int.rs`
- [ ] `src/tactic/int/tests.rs`
- [ ] `src/tactic/rat.rs`
- [ ] `src/tactic/rat/tests.rs`
- [ ] `src/tactic/tests.rs`
- [ ] `src/tc.rs`
- [ ] `src/tc/tc_tests.rs`
- [ ] `src/tests.rs`
- [ ] `src/top_frame.rs`
- [ ] `src/top_frame/top_frame_tests.rs`

- [ ] `tests/axiom_footprint.rs`
- [ ] `tests/declaration_universe_params_must_be_bound.rs`
- [ ] `tests/declaration_universe_params_must_be_distinct.rs`
- [ ] `tests/induction_arrow.rs`
- [ ] `tests/k_like_reduction.rs`
- [ ] `tests/kernel_differential.rs`
- [ ] `tests/kernel_differential_probe.rs`
- [ ] `tests/kernel_seam_fuzz.rs`
- [ ] `tests/lambda_binder_domain_must_be_a_type.rs`
- [ ] `tests/lean_read_round_trip.rs`
- [ ] `tests/local_let_zeta_reduction.rs`
- [ ] `tests/module_banner_pin.rs`
- [ ] `tests/mutual_inductive_group_grammar.rs`
- [ ] `tests/mutual_inductive_groups.rs`
- [ ] `tests/nat_literal_arithmetic.rs`
- [ ] `tests/nat_literal_bignum.rs`
- [ ] `tests/nat_literal_semantics.rs`
- [ ] `tests/nested_inductive_elimination.rs`
- [ ] `tests/nested_inductive_grammar.rs`
- [ ] `tests/nested_phantom_parameter_soundness.rs`
- [ ] `tests/poly_comm_ring_concrete.rs`
- [ ] `tests/prelude_composition.rs`
- [ ] `tests/proj_representation.rs`
- [ ] `tests/projection_congruence.rs`
- [ ] `tests/projection_inference.rs`
- [ ] `tests/projection_reduction.rs`
- [ ] `tests/proof_keyword_render_option.rs`
- [ ] `tests/prop_large_elim_derives_false.rs`
- [ ] `tests/prop_large_elim_soundness.rs`
- [ ] `tests/rado_sharp_factorization.rs`
- [ ] `tests/rado_shell_arithmetic.rs`
- [ ] `tests/real_lean_compact_share_crosscheck.rs`
- [ ] `tests/real_lean_creal_carrier_kernel_replay.rs`
- [ ] `tests/real_lean_inductive_crosscheck.rs`
- [ ] `tests/real_lean_kernel_replay.rs`
- [ ] `tests/real_lean_local_let_zeta_crosscheck.rs`
- [ ] `tests/real_lean_nat_arithmetic_crosscheck.rs`
- [ ] `tests/real_lean_nat_literal_crosscheck.rs`
- [ ] `tests/real_lean_parametric_inductive_crosscheck.rs`
- [ ] `tests/real_lean_replay_census.rs`
- [ ] `tests/real_lean_replay_census_all.rs`
- [ ] `tests/real_lean_shared_prelude_crosscheck.rs`
- [ ] `tests/real_lean_strict_positivity_crosscheck.rs`
- [ ] `tests/real_lean_string_literal_crosscheck.rs`
- [ ] `tests/real_lean_string_monoid_crosscheck.rs`
- [ ] `tests/real_lean_structure_eta_crosscheck.rs`
- [ ] `tests/real_lean_structure_eta_recursor_crosscheck.rs`
- [ ] `tests/real_lean_wellfounded_elaborator_divergence.rs`
- [ ] `tests/recursive_induction_hypotheses.rs`
- [ ] `tests/shape_search_index_coverage.rs`
- [ ] `tests/strict_positivity.rs`
- [ ] `tests/string_literal_semantics.rs`
- [ ] `tests/structure_eta.rs`
- [ ] `tests/structure_eta_recursor_major.rs`
- [ ] `tests/support/creal_representability.rs`
- [ ] `tests/support/lean_golden.rs`
- [ ] `tests/support/lean_probe.rs`
- [ ] `tests/support/lean_shaped_string.rs`
- [ ] `tests/support/replay_census.rs`

- [ ] `examples/arith_model_witness.rs`
- [ ] `examples/autogenesis_apply_plan_check.rs`
- [ ] `examples/autogenesis_induction_plan_check.rs`
- [ ] `examples/autogenesis_support/mod.rs`
- [ ] `examples/bundled_structure_probe.rs`
- [ ] `examples/characterization_status.rs`
- [ ] `examples/complex_ring_witness.rs`
- [ ] `examples/cpoint_theorem_inventory.rs`
- [ ] `examples/creal_eval_cost.rs`
- [ ] `examples/creal_model_witness.rs`
- [ ] `examples/creal_setoid_witness.rs`
- [ ] `examples/creal_shape_probe.rs`
- [ ] `examples/decide_and_tactic_cost.rs`
- [ ] `examples/declaration_spec_pilot.rs`
- [ ] `examples/fo_code_inventory.rs`
- [ ] `examples/fo_order_inventory.rs`
- [ ] `examples/fo_robinson_inventory.rs`
- [ ] `examples/fo_soundness_inventory.rs`
- [ ] `examples/footprint_closure_audit.rs`
- [ ] `examples/g4_pilot_generic_assoc_probe.rs`
- [ ] `examples/g4_pilot_generic_congr_probe.rs`
- [ ] `examples/inductive_universe_probe.rs`
- [ ] `examples/int_theorem_inventory.rs`
- [ ] `examples/ipc_soundness_inventory.rs`
- [ ] `examples/ivt_evt_vacuity_probe.rs`
- [ ] `examples/kernel_declaration_projection.rs`
- [ ] `examples/kernel_stack_envelope.rs`
- [ ] `examples/level_conformance_probe.rs`
- [ ] `examples/linarith_cost.rs`
- [ ] `examples/list_int_rat_cost.rs`
- [ ] `examples/list_theorem_inventory.rs`
- [ ] `examples/metric_prod_theorem_inventory.rs`
- [ ] `examples/module_over_field_probe.rs`
- [ ] `examples/nat_axiom_inventory.rs`
- [ ] `examples/nat_numeral_whnf_probe.rs`
- [ ] `examples/nat_testbit_bool_bridge.rs`
- [ ] `examples/nat_theorem_inventory.rs`
- [ ] `examples/prelude_axiom_inventory.rs`
- [ ] `examples/prelude_build_timing.rs`
- [ ] `examples/prelude_theorem_inventory.rs`
- [ ] `examples/probe_add_structure.rs`
- [ ] `examples/proof_plan_digest_probe.rs`
- [ ] `examples/rat_theorem_inventory.rs`
- [ ] `examples/render_creal_library.rs`
- [ ] `examples/ring_cost.rs`
- [ ] `examples/shape_search.rs`
- [ ] `examples/simp_cost.rs`
- [ ] `examples/structural_index_extract.rs`
- [ ] `examples/theorem_axiom_footprint.rs`
- [ ] `examples/theorem_dependency_inventory.rs`
- [ ] `examples/theorem_knowledge_audit.rs`
- [ ] `examples/top_frame_theorem_inventory.rs`

</details>

<details>
<summary>crates/axeyum-machine (12 files)</summary>

- [ ] `src/a0.rs`
- [ ] `src/a0_error.rs`
- [ ] `src/cross_isa.rs`
- [ ] `src/lib.rs`
- [ ] `src/rv64.rs`
- [ ] `src/x64.rs`
- [ ] `src/xor_reduction.rs`

- [ ] `tests/a0.rs`
- [ ] `tests/cross_isa.rs`
- [ ] `tests/rv64.rs`
- [ ] `tests/x64.rs`
- [ ] `tests/xor_reduction.rs`

</details>

<details>
<summary>crates/axeyum-machine-evidence (22 files)</summary>

- [ ] `src/a0_equivalence.rs`
- [ ] `src/a0_minimality.rs`
- [ ] `src/cross_isa.rs`
- [ ] `src/lib.rs`
- [ ] `src/main.rs`
- [ ] `src/rv64.rs`
- [ ] `src/symbolic_addition.rs`
- [ ] `src/symbolic_memory.rs`
- [ ] `src/three_machine_xor.rs`
- [ ] `src/x64.rs`

- [ ] `tests/a0_equivalence.rs`
- [ ] `tests/a0_minimality.rs`
- [ ] `tests/cross_isa.rs`
- [ ] `tests/flagship.rs`
- [ ] `tests/observation.rs`
- [ ] `tests/rv64.rs`
- [ ] `tests/state_codec.rs`
- [ ] `tests/symbolic_memory.rs`
- [ ] `tests/three_machine_xor.rs`
- [ ] `tests/word_package.rs`
- [ ] `tests/word_roundtrip.rs`
- [ ] `tests/x64.rs`

</details>

<details>
<summary>crates/axeyum-property (6 files)</summary>

- [ ] `src/lib.rs`
- [ ] `src/reproduce.rs`

- [ ] `tests/corpus.rs`
- [ ] `tests/property.rs`
- [ ] `tests/support/corpus_cases.rs`

- [ ] `examples/property_corpus_scoreboard.rs`

</details>

<details>
<summary>crates/axeyum-property-macros (1 files)</summary>

- [ ] `src/lib.rs`

</details>

<details>
<summary>crates/axeyum-py (51 files)</summary>

- [ ] `src/bin/stub_gen.rs`
- [ ] `src/cas/algebraic.rs`
- [ ] `src/cas/boolean.rs`
- [ ] `src/cas/certify/ansatz.rs`
- [ ] `src/cas/certify/geometry.rs`
- [ ] `src/cas/certify/gf2.rs`
- [ ] `src/cas/certify/groebner.rs`
- [ ] `src/cas/certify/mod.rs`
- [ ] `src/cas/certify/moments.rs`
- [ ] `src/cas/certify/sos.rs`
- [ ] `src/cas/certify/sturm.rs`
- [ ] `src/cas/certify/telescoping.rs`
- [ ] `src/cas/combinatorics.rs`
- [ ] `src/cas/expr.rs`
- [ ] `src/cas/functions.rs`
- [ ] `src/cas/gf.rs`
- [ ] `src/cas/mod.rs`
- [ ] `src/cas/normal_forms.rs`
- [ ] `src/cas/ntheory.rs`
- [ ] `src/cas/poly.rs`
- [ ] `src/cas/rational.rs`
- [ ] `src/cas/special.rs`
- [ ] `src/cas/stats.rs`
- [ ] `src/cas/transforms.rs`
- [ ] `src/convert.rs`
- [ ] `src/error.rs`
- [ ] `src/ir/arena.rs`
- [ ] `src/ir/bits.rs`
- [ ] `src/ir/evaluate.rs`
- [ ] `src/ir/floats.rs`
- [ ] `src/ir/lowering.rs`
- [ ] `src/ir/mod.rs`
- [ ] `src/ir/query.rs`
- [ ] `src/ir/types.rs`
- [ ] `src/kernel.rs`
- [ ] `src/kernel/prelude_fields.rs`
- [ ] `src/lib.rs`
- [ ] `src/machine/a0.rs`
- [ ] `src/machine/mod.rs`
- [ ] `src/machine/rv64.rs`
- [ ] `src/machine/x64.rs`
- [ ] `src/producers.rs`
- [ ] `src/smt.rs`
- [ ] `src/solver/cnf.rs`
- [ ] `src/solver/core.rs`
- [ ] `src/solver/ledgers.rs`
- [ ] `src/solver/mod.rs`
- [ ] `src/solver/proofs.rs`
- [ ] `src/solver/results.rs`
- [ ] `src/stub_info.rs`
- [ ] `src/stub_types.rs`

</details>

<details>
<summary>crates/axeyum-scenarios (38 files)</summary>

- [ ] `src/algebra.rs`
- [ ] `src/arithmetic.rs`
- [ ] `src/concept.rs`
- [ ] `src/counting.rs`
- [ ] `src/coverage.rs`
- [ ] `src/dbdesign/armstrong.rs`
- [ ] `src/dbdesign/cq.rs`
- [ ] `src/dbdesign/decomposition.rs`
- [ ] `src/dbdesign/encode.rs`
- [ ] `src/dbdesign/mod.rs`
- [ ] `src/dbdesign/normal_forms.rs`
- [ ] `src/dbdesign/parse.rs`
- [ ] `src/exercise.rs`
- [ ] `src/functions.rs`
- [ ] `src/identities.rs`
- [ ] `src/induction.rs`
- [ ] `src/integers.rs`
- [ ] `src/lib.rs`
- [ ] `src/linear_algebra.rs`
- [ ] `src/logic.rs`
- [ ] `src/machine.rs`
- [ ] `src/mathtour.rs`
- [ ] `src/memory.rs`
- [ ] `src/misconception.rs`
- [ ] `src/mixing.rs`
- [ ] `src/number_system.rs`
- [ ] `src/number_theory.rs`
- [ ] `src/polynomial.rs`
- [ ] `src/predicate.rs`
- [ ] `src/proof_methods.rs`
- [ ] `src/rationals.rs`
- [ ] `src/real_algebra.rs`
- [ ] `src/reals.rs`
- [ ] `src/relations.rs`
- [ ] `src/render.rs`
- [ ] `src/rng.rs`
- [ ] `src/sets.rs`
- [ ] `src/verification.rs`

</details>

<details>
<summary>crates/axeyum-verify (90 files)</summary>

- [ ] `src/ast.rs`
- [ ] `src/bin/axeyum-llvm-loop-classify.rs`
- [ ] `src/bin/axeyum-llvm-scalar-admit.rs`
- [ ] `src/bin/axeyum-mir-build.rs`
- [ ] `src/bin/axeyum_mir_build/args.rs`
- [ ] `src/bin/axeyum_mir_build/execute.rs`
- [ ] `src/bin/axeyum_mir_build/json.rs`
- [ ] `src/bmc.rs`
- [ ] `src/directed_fuzz.rs`
- [ ] `src/lib.rs`
- [ ] `src/loop_system.rs`
- [ ] `src/lower.rs`
- [ ] `src/reflect/contracts.rs`
- [ ] `src/reflect/hyper.rs`
- [ ] `src/reflect/llvm.rs`
- [ ] `src/reflect/llvm/checked.rs`
- [ ] `src/reflect/llvm/loops.rs`
- [ ] `src/reflect/llvm/loops/contracts.rs`
- [ ] `src/reflect/llvm/syntax.rs`
- [ ] `src/reflect/llvm/syntax/cfg.rs`
- [ ] `src/reflect/llvm/syntax/instruction.rs`
- [ ] `src/reflect/llvm/syntax/print.rs`
- [ ] `src/reflect/mir.rs`
- [ ] `src/reflect/mir/checked.rs`
- [ ] `src/reflect/mir/syntax.rs`
- [ ] `src/reflect/mod.rs`
- [ ] `src/reflect/oracle.rs`
- [ ] `src/reproduce.rs`
- [ ] `src/verify.rs`
- [ ] `src/witness_corpus.rs`

- [ ] `tests/abs_examples.rs`
- [ ] `tests/ast_loop.rs`
- [ ] `tests/bmc_loop.rs`
- [ ] `tests/cargo_mir_build.rs`
- [ ] `tests/cert_coverage.rs`
- [ ] `tests/checked_bounds.rs`
- [ ] `tests/checked_division.rs`
- [ ] `tests/checked_examples.rs`
- [ ] `tests/checked_reflection.rs`
- [ ] `tests/checksum_module.rs`
- [ ] `tests/constant_time.rs`
- [ ] `tests/cross_ir_equivalence.rs`
- [ ] `tests/cross_ir_refutation.rs`
- [ ] `tests/differential_fuzz.rs`
- [ ] `tests/directed_fuzz.rs`
- [ ] `tests/fixtures/mir-contract-target/src/lib.rs`
- [ ] `tests/fixtures/mir-fsm-target/src/lib.rs`
- [ ] `tests/fixtures/mir-target-crate/src/lib.rs`
- [ ] `tests/fixtures/mir/source.rs`
- [ ] `tests/fixtures/witness-seed-corpus/generated.rs`
- [ ] `tests/if_merge.rs`
- [ ] `tests/llvm_cfg_render.rs`
- [ ] `tests/llvm_checked_cfg.rs`
- [ ] `tests/llvm_checked_loop.rs`
- [ ] `tests/llvm_checked_memory.rs`
- [ ] `tests/llvm_ctlz.rs`
- [ ] `tests/llvm_direct_calls.rs`
- [ ] `tests/llvm_reflection.rs`
- [ ] `tests/llvm_syntax.rs`
- [ ] `tests/llvm_typed_cfg.rs`
- [ ] `tests/llvm_typed_scalar.rs`
- [ ] `tests/macro_examples.rs`
- [ ] `tests/match_examples.rs`
- [ ] `tests/match_option_examples.rs`
- [ ] `tests/mir_checked_memory.rs`
- [ ] `tests/mir_fixture_capture.rs`
- [ ] `tests/mir_fsm_refinement.rs`
- [ ] `tests/mir_page_table.rs`
- [ ] `tests/mir_reflection.rs`
- [ ] `tests/mir_scope_metadata.rs`
- [ ] `tests/network_examples.rs`
- [ ] `tests/pow_examples.rs`
- [ ] `tests/program_loop.rs`
- [ ] `tests/protocol_fsm_examples.rs`
- [ ] `tests/protocol_toolkit.rs`
- [ ] `tests/protocol_unbounded.rs`
- [ ] `tests/reflection_semantics_gate.rs`
- [ ] `tests/reproduce_render.rs`
- [ ] `tests/rotate_examples.rs`
- [ ] `tests/runtime.rs`
- [ ] `tests/scalar_loop.rs`
- [ ] `tests/source_contract_bridge.rs`
- [ ] `tests/source_contracts.rs`
- [ ] `tests/spec_oracle_gradient.rs`
- [ ] `tests/systems_examples.rs`
- [ ] `tests/tock_log2_external.rs`
- [ ] `tests/unwrap_or_examples.rs`
- [ ] `tests/witness_corpus.rs`
- [ ] `tests/wrapping_examples.rs`

- [ ] `examples/measure_verify.rs`

</details>

<details>
<summary>crates/axeyum-verify-macros (2 files)</summary>

- [ ] `src/lib.rs`
- [ ] `src/parse.rs`

</details>

<details>
<summary>crates/axeyum-wasm (40 files)</summary>

- [ ] `src/cas.rs`
- [ ] `src/cas_boolean.rs`
- [ ] `src/cas_finite_field.rs`
- [ ] `src/cas_fps.rs`
- [ ] `src/cas_fps_analytic.rs`
- [ ] `src/cas_fps_sequences.rs`
- [ ] `src/cas_gf2.rs`
- [ ] `src/cas_group.rs`
- [ ] `src/cas_group_invariants.rs`
- [ ] `src/cas_group_iso.rs`
- [ ] `src/cas_group_matrix.rs`
- [ ] `src/cas_homology.rs`
- [ ] `src/cas_matrix.rs`
- [ ] `src/cas_matrix_clone.rs`
- [ ] `src/cas_normalforms.rs`
- [ ] `src/cas_number_theory.rs`
- [ ] `src/cas_permutation.rs`
- [ ] `src/cas_resources.rs`
- [ ] `src/cas_roots.rs`
- [ ] `src/cas_statistics.rs`
- [ ] `src/cnf.rs`
- [ ] `src/cnf_budget.rs`
- [ ] `src/cnf_session.rs`
- [ ] `src/configuration.rs`
- [ ] `src/evidence.rs`
- [ ] `src/geometry.rs`
- [ ] `src/ir.rs`
- [ ] `src/ir_admission.rs`
- [ ] `src/ir_arrays.rs`
- [ ] `src/ir_fp.rs`
- [ ] `src/ir_fp_arithmetic.rs`
- [ ] `src/ir_query.rs`
- [ ] `src/ir_query_algebraic.rs`
- [ ] `src/ir_query_export.rs`
- [ ] `src/ir_query_function.rs`
- [ ] `src/ir_query_solve.rs`
- [ ] `src/ir_sequences.rs`
- [ ] `src/ir_strings.rs`
- [ ] `src/lean.rs`
- [ ] `src/lib.rs`

</details>
