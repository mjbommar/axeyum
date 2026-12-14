# Axeyum plan, status, and next actions

> **Generated; do not edit by hand.** Sources: project-wide sections in
> [`docs/plan/global/`](docs/plan/global/README.md), one file per lane in
> [`docs/plan/status/`](docs/plan/status/README.md). Edit **your lane's file**
> and run `python3 scripts/gen-plan.py`; `--check` is a gate. This file was
> touched 67 times in 24 hours by concurrent lanes on 2026-08-13/14 and one
> lane's edit was swept into another's commit — that is what the split fixes.

**Canonical project tracker.** This is the repository's single mutable source
for current project status, ordered work, blockers, and resume guidance. Read it
first; a lane updates its own file under `docs/plan/status/`, never this one.

- The October 2026 consolidation archived the August and September campaign
  lanes against `main` at `a38d5f5da`.
- Current work is tracked by the lane status blocks below. The solver review
  coordinates lanes A, B and C through the [lane assignments](docs/plan/notes/solver-review-lanes.md)
  and [combined review record](docs/plan/notes/solver-review-record.md).
- Status vocabulary: `TODO` · `WIP` · `BLOCKED` · `DONE` · `PAUSED`.
- History moved out of this file. The 770 lane files of the August–September
  campaigns are in [`docs/plan/archive/lanes/`](docs/plan/archive/README.md);
  the global sections this rewrite replaced (A1–A13, L0–L4) are preserved
  verbatim in `docs/plan/archive/global-2026-09-17/`; the index of every dated
  plan note and what superseded it is [`docs/plan/CATALOG.md`](docs/plan/CATALOG.md).

`STATUS.md` is a compatibility pointer and there is no root `TODO.md`. Dated
notes under [`docs/plan/`](docs/plan/README.md),
[`docs/research/`](docs/research/README.md) and
[`bench-results/`](bench-results/README.md) are evidence and task detail; they
do not set order or current state. This file does.

## Status

Axeyum is a working research-grade reasoning stack: a pure-Rust default path,
replay-checked SAT models, several independently checked UNSAT evidence routes,
broad but uneven theory support, an independent Lean-core checker and importer,
a kernel-checked fact library, a CAS, and three external consumers. It is not
yet a drop-in Z3 replacement or a replacement for Lean.

Every number below names its source. "(not re-run)" means it was copied from
the cited file on 2026-10-05, not re-measured.

### Solver — the parity ledger

Latest entry per division by **solver commit** in
[`bench-results/PARITY.md`](bench-results/PARITY.md): all sixteen were taken on
2026-09-11, fifteen at `c1d6db6fe` against cvc5 1.3.4 (Bitwuzla 0.9.1 for QF_ABV, QF_BV and QF_FP), QF_UFLRA at
`14712b1f4` against z3 4.13.3. **0 disagreements in every division.** Axeyum /
reference on identical 200-file lists, 24 s:

| ≥ 95 % | 85–95 % | < 85 % |
|---|---|---|
| QF_UF 200/200 · QF_FP 199/200 · QF_SLIA 193/194 · QF_RDL 152/154 · UF 90/93 · QF_BV 186/194 | QF_ABV 186/197 · QF_S 186/197 · QF_IDL 113/123 · QF_UFLIA 161/180 · QF_LIA 119/139 | QF_LRA 107/145 · QF_UFLRA 142/198 · QF_NRA 117/186 · QF_DT 114/192 · QF_NIA 41/87 |

The ledger frame is old: `c1d6db6fe` is 976 commits behind `a38d5f5da`. Gains
measured after it are **not ledger entries** and are listed separately:

- **2026-09-17 board A/B** ([README](bench-results/board-ab-20260917-adr2142/README.md)):
  Axeyum alone, 16 × 200 files, `60e23fa39` decides **2,432 of 3,200** (+8 over
  its parent, 0 losses, 0 of 4,380 `:status` disagreements). Where that board
  differs most from the ledger: QF_NIA **87** (ledger 41), QF_DT **171** (114),
  QF_NRA 124 (117), QF_UFLIA 167 (161), QF_UFLRA 149 (142). No reference ran.
- **Shipped after that board** (ADR A/Bs, pinned lists;
  [coordinator record](docs/plan/archive/lanes/coordinator-three-repos-2026-09-16.md)):
  QF_LRA 107 → 113 ([ADR-2147](docs/research/09-decisions/adr-2147-a-violated-disequality-is-a-case-split-not-an-unknown.md)),
  QF_UFLRA 148 → 150, UFNIA 54 → 61
  ([ADR-2148](docs/research/09-decisions/adr-2148-nia-lemmas-versus-slice-versus-iteration.md)).
- The five weakest divisions each have a mechanism named at `file:line`
  ([stock-take, 2026-09-16](docs/plan/five-divisions-stock-take-2026-09-16.md)).

### Library, CAS, Lean

- **Facts** (counted 2026-10-05 over `artifacts/facts/*.json`): **2,971** —
  proved 2,692 · open 267 · computed 5 · refuted 4 · conjectured 3.
- **Trusted surface** (`docs/plan/lean-axiom-ledger-v1.json`, population as of
  2026-08-17, not re-run — `gen-lean-axiom-ledger.py --check` builds Rust):
  30 declared axioms, all in the `axreal` package; every other prelude 0.
  **Declared is not reached**
  ([ADR-0509](docs/research/09-decisions/adr-0509-the-trusted-surface-is-measured-as-reached-not-only-declared.md)):
  both are published, and the 30 are reached by no shipped route — the package
  is kept as the negative control those measurements are read against.
- **CAS** (`scripts/check-cas-trust-registry.py`, run 2026-10-05): 1,280 public
  functions — 151 certified, 110 checker, 1,019 uncertified; floor 151 held.
- **Lean replay** ([ADR-1661](docs/research/09-decisions/adr-1661-the-replay-census-covers-every-carrier-and-type-valued-theorems-are-a-named-class.md),
  2026-09-10, not re-run): of 4,478 proved declarations pinned Lean accepts
  4,394; 50 are `Type`-valued theorems Lean refuses; 34 are blocked behind them.
  What "Lean compatible" means is fixed in
  [`14-lean-lang.md`](docs/math-department/14-lean-lang.md) (ADR-1668).

### Evidence

- **QF_BV certification** (`PARITY.md` evidence entry, 2026-08-17,
  `c799be2f7`, not re-run): 93/130 UNSAT certified (71.5 %), 79/130 re-checked
  from serialized text alone, 0 certificates failed. The other 37 are bare UNSAT.
- **SAT engine**: the native core is the only engine
  ([ADR-1908](docs/research/09-decisions/adr-1908-the-native-core-is-the-one-cdclt-driver-cdclt-is-demoted-to-an-oracle.md));
  BatSat is removed and the referee is an external CaDiCaL/Kissat binary on
  our DIMACS text
  ([ADR-1910](docs/research/09-decisions/adr-1910-the-sat-referee-is-an-external-binary-reading-dimacs-text-and-batsat-is-removed.md)).

### Recent landed changes that set the next direction

| Date | Commit | Result |
|---|---|---|
| 2026-12-14 | `a9ab91e93` | Rechecked all 104 provisions against GovInfo and passed all 18 USLM tests. |
| 2026-12-14 | `a9ab91e93` | Integrated the arithmetic changes with iterative search and deadline handling. All 95 rules tests passed. |
| 2026-12-14 | `a9ab91e93` | Retained assertion checks from main and propagated deadlines through LRA verification. All seven binding tests passed. |
| 2026-12-13 | `b9afe7998` | Publish and verify the combined A/B/C checkpoint. |
| 2026-12-13 | Lazy UF refinement deadline | Share one deadline across preparation checkpoints, pair scanning and arithmetic fallbacks. |
| 2026-12-13 | Over-cap UF probe control | Verify dispatch and refutation independently of scheduler contention. |
| 2026-12-13 | Shared CDCL(T) interface | Move the common protocol out of EUF and measure the resulting dependency cycle. |
| 2026-12-13 | Session scope acknowledgements | Acknowledge three successful scope commands and preserve the atomic underflow error. |
| 2026-12-13 | Cross-runtime session and set controls | Recheck the six active queries, pin Python transcript changes and enumerate small finite-set semantics in Wasm. |
| 2026-12-13 | Rust 1.88 sequence parsing | Preserve contextual empty sequence handling without a match guard that requires a newer compiler. |
| 2026-12-13 | Wasm clock compatibility | Share the target clock across ingress and evidence deadline boundaries. |
| 2026-12-13 | Set-cardinality comparison | Preserve operand order and check the lowered result against explicit source truth values. |
| 2026-12-13 | Iterative finite-set prepasses | Remove recursion from operator validation and cardinality sizing and verify deep syntax with the existing ingest clock. |
| 2026-12-13 | Deadline-aware syntax discovery | Poll the ingest budget during finite-set and constant-array scans. |
| 2026-12-13 | Sequence self-update congruence | Recheck both read operands over the original opaque sort. |
| 2026-12-13 | Nested Boolean suffixes | Check source nesting and the active length-one premise. |
| 2026-12-13 | Symbolic code points | Check exact decimal observation, guarded packed conversion and scope rollback. |
| 2026-12-13 | Fixed replacement matches | Replay the original symbolic replacement witness and whole-word self-replacement refutation. |
| 2026-12-13 | Regex search from an index | Check earliest eligible matches and both original fixtures. |
| 2026-12-13 | String case and reversal | Implement the cvc5 word transformations and replay both original witnesses. |
| 2026-12-13 | Left-associative regex difference | Check the packed, nullable, interval and source membership routes. |
| 2026-12-13 | Explicit sequence extraction | Preserve local index bindings and decide the typed empty comparison. |
| 2026-12-13 | Contextual empty sequence | Resolve the empty literal from a typed peer and check both Boolean access polarities. |
| 2026-12-13 | Session source verdict | Reuse the exact active-prefix decision and check the proof and scope responses. |
| 2026-12-13 | Sequence update semantics | Check an in-bounds singleton overwrite from source and retain satisfiable controls. |
| 2026-12-13 | Sequence length spelling | Preserve declaration provenance and run the original sequence update and two controls. |
| 2026-12-13 | Wasm and session proof deadlines | Verify the platform-clock repair in Node and Chromium and apply the effective session timeout to get-proof. |
| 2026-12-13 | Wasm deadline compatibility | Use the same clock at the evidence producers and callers, and retain the 110 native proof controls. |
| 2026-12-13 | SMT-LIB export deadline | Bind ingest and proof-stage admission to one deadline and retain the residual overrun measurement. |
| 2026-12-13 | LRAT interruption | Poll inside clause scans and retain a reproduction of the remaining export overrun. |
| 2026-12-13 | Feedback timing reconciliation | Join same-revision solve and proof reports, validate stage costs, and preserve the historical replay path. |
| 2026-12-13 | Historical and instrumented evidence replay | Verify both archive formats and archive the pre-solve deadline coverage repeat. |
| 2026-12-13 | Pre-solve proof budgets | Archive the instrumented audits and remove repeated symbol walks while enforcing two pre-solve deadlines. |
| 2026-12-13 | Evidence dispatch attribution | Retain the dispatch artifact, budget its grade, and record solver failure reasons separately from worker exits and replay time. |
| 2026-12-13 | Portable quantifier proof admission | Skip matching on an initial ground set that the source-bound instance certificate cannot replay. |
| 2026-12-13 | Matched LRA evidence release | Retain all 221 solve records and 110 replay controls, and gate deadline plus BV/FP certification suites. |
| 2026-12-13 | Pinned proof failure controls | Carry the report deadline across LRA refinement and self-check, preserve the quantified BV verdict, and archive all three original reruns. |
| 2026-12-13 | Store-value trust ledger | Register the checked array reduction and gate both ledger suites. |
| 2026-12-13 | Published source evidence | Recheck and join the 110 UNSAT reports at the published solver revision. |
| 2026-12-13 | Feedback deadline accounting | Preserve replay evidence and flag late decisions before counting stable routes. |
| 2026-12-13 | Quantified e-graph admission budget | Charge input preparation against the instantiation deadline and report admission timeout separately. |
| 2026-12-13 | Source-only proof availability | Preserve verified source evidence and report absence through the Alethe API. |
| 2026-12-13 | Nested suffix source evidence | Check the source premises and reject incompatible or missing lengths. |
| 2026-12-13 | Replacement corpus audit | Retain 106 verified refutations with changed-subject controls. |
| 2026-12-13 | Regex-search corpus audit | Verify the 105-source evidence population and compare the prior 104 subjects. |
| 2026-12-13 | Regex start source evidence | Verify the active result equality and contradictory start bounds. |
| 2026-12-13 | Regex difference corpus evidence | Verify fresh and retained evidence on all 104 UNSAT sources. |
| 2026-12-13 | Extraction corpus evidence | Retain all verdict and replay records for the pinned source cohort. |
| 2026-12-13 | Extraction evidence | Replay the exact result from the original explicit sequence and index parameters. |
| 2026-12-13 | Sequence replay audit | Verify all 102 source reports and check parity on the prior 101. |
| 2026-12-13 | Sequence update evidence | Cite and check the original length and equality conjuncts without bounded packing. |
| 2026-12-13 | Small array source evidence | Recheck all three remaining array subjects and verify all 101 reports in the pinned audit. |
| 2026-12-13 | Exact source string evidence | Check typed string rewrite contradictions and literal containment implications on the seven original subjects. |
| 2026-12-13 | Literal sequence replacement evidence | Lower the explicit comparison exactly and verify the original UNSAT source and changed SAT control. |
| 2026-12-13 | Native induction evidence | Emit two checked ground refutations, rederive the guarded source obligations, and verify the original four induction subjects. |
| 2026-12-13 | Parity obligation replay and artifact grading | Validate both source-derived obligations, reject mismatched proofs, and count only emitted DRAT closures. |
| 2026-12-13 | Fresh arithmetic evidence replay | Isolate speculative Alethe lowering and recheck the two parity obligations against freshly parsed source. |
| 2026-12-13 | Induction obligation budget | Charge base and step to the same deadline and measure the earlier quantified handoff. |
| 2026-12-12 | `5c43770c6`, `9cd1b4803`, `23ccdb3b2`, `20c0cbec1` | Preserve trace ownership and resource causes, remove duplicate declines, check Unicode witnesses, and assign three parallel review lanes. |
| 2026-12-12 | `8c61e42d5`, `4d50aacd0`, `eb25251fb` | Preserve query deadlines when selecting models, isolate watchdog tests and separate solver policies in benchmark identities. |
| 2026-12-12 | `40b60457b`, `7ececf464`, `eca90acab`, `d64785e36`, `14a0c4355`, `a7b375acb`, `6e7da3b1d` | Check quantified proof routing and size, remove quadratic full-operand demand, reject unsupported leaves and keep rewrite variables fresh. |
| 2026-12-12 | `ddf6f1955`, `164aabe9e`, `4f8be1e1d`, `a69e7167e`, `6cb28de15`, `645fc1d7d` | Validate feedback sequences and execution receipts, share portfolio deadlines and decline interrupted integer relaxations. |
| 2026-12-12 | `11462083a`, `c263c6cbb` | Bind string and scoped evidence to the checked query, compare isolated certification and validate 5,304 feedback observations. |
| 2026-12-12 | `5d06c2eac`, `00fb4e49b`, `bfa93790a`, `069bfeae4` | Preserve lazy and array witnesses, remove recursive substitution, classify benchmark errors and compare six BV cases three times. |
| 2026-12-12 | `590e037d4`, `4b3ed3f51`, `5583cd2d2` | Bound real abstraction stack use and audit repeated route observations by source digest. |
| 2026-12-12 | `ab56a6f54`, `d7a5beb56` | Check Gaussian clause inclusion and typed Alethe premises, including negative query and symbol controls. |
| 2026-12-12 | `39464860b`, `a8cc7f86b`, `8d4abeb10`, `c4a0cdbf6`, `a6790224b` | Share UF budgets, exercise browser controls, limit witness scoring and bind six proof checks to source assertions. |
| 2026-12-12 | `fe71e9f5d`, `187afe5f0`, `36c60bbab` | Recover isolated integer witnesses, retain deadline causes and measure route coverage and timing bias. |
| 2026-12-12 | `34847d327` | Guard string optimization and attribution, check declared logic names and reconcile all assurance tiers. |
| 2026-12-12 | `3f8c149c3`, `3cf8b76da` | Compress bulk scopes, keep invalid pops atomic and trace typed command roots over 8,618 input paths. |
| 2026-12-12 | `3380ecf4b`, `dc59142ce`, `c9665a176` | Isolate macro bodies, bound repeated work, sample deadlines during term conversion and compare three admission runs. |
| 2026-12-12 | `5330aae0e`, `4628ddfa9` | Check source decision attribution, reconcile memberships and expose duplicate hashes for data splitting. |
| 2026-12-12 | `9f6e6581d`, `e53f459e5` | Lift pure UF models after quantified reductions and preserve certified replay across SMT-LIB and Python. |
| 2026-12-12 | `ed728b291`, `32d782873`, `74e193ff8` | Enforce direct explained resource limits, search shared conjunctions once and report actual finite finder attempts. |
| 2026-12-12 | Nested array scaling | Measure insertion and typed admission through depth 16,384 and verify the shared solver feature scan. |
| 2026-12-12 | Nested array sort admission | Cache component validity and reject malformed nested IDs through declarations and UF signatures. |
| 2026-12-12 | SMT-LIB float reinterpretation | Reuse checked IR validation at the textual cast entry point and run the parser integration suite. |
| 2026-12-12 | Floating-point format admission | Reject malformed IR sort widths consistently across builders and validate valid boundary formats. |
| 2026-12-12 | `3fbdfbbb9`, `c304e8f42`, `6811b822b`, `beacdcd42` | Reject overflowing DIMACS numbers, compare native BV routes with source controls, preserve symbol namespaces in query keys and honor caller limits across XOR fallback. |
| 2026-12-12 | `5c6f9ee1d`, `53a6a0c5c`, `17d0f8061`, `d353b1c94` | Check objective rays and remaining budgets, cardinality sorts and MaxSAT witnesses. Require original Horn clauses for multi-predicate refutations. |
| 2026-12-12 | `49b88464b`, `10da56954`, `837a50d60` | Check interpolant syntax, scan shared sort components once and replay offline cover proofs even for rows marked passed. |
| 2026-12-12 | `4da8fc5a6` | Compare four native linear arithmetic paths over 1,296 formulas and retain 496 ground regression outcomes. |
| 2026-12-12 | Replacement length refutation | Confirm an original UNSAT verdict with a source-bound certificate and pinned Lean arithmetic replay. |
| 2026-12-12 | Nonexpanding symbolic string replacement | Recheck three original SAT models on source strings and preserve two incomplete verdicts at the unbounded gate. |
| 2026-12-12 | Composite symbolic regex intervals | Share bounded substring predicates across membership and nonexpanding ground replacement, then reconcile the remaining source diagnostics. |
| 2026-12-12 | Symbolic regex nullability | Match the empty word through symbolic singleton and Boolean regex structure and replay the original SAT binding. |
| 2026-12-12 | Symbolic sequence replace-all replay | Check nonexpanding replacement and replay the last original packed-length refusal on decoded source sequences. |
| 2026-12-12 | First-replacement comparison replay | Verify the original SAT witness, check empty and absent patterns, and retain the growth cap for materialized replacements. |
| 2026-12-12 | Concatenated equality replay | Verify the original SAT witness and check that bounded exhaustion retains a structured unknown for an eight-element source witness. |
| 2026-12-12 | Concatenated suffix replay | Check split matching on 343 concrete triples and replay the new SAT model on the original source operations. |
| 2026-12-12 | Length-only sequence concatenation | Sum operand lengths and verify held packing limits, parser allocation and the original regression diagnostics. |
| 2026-12-12 | Sequence access capacity audit | Use proven intermediate lengths in concat and verify the original large-index input remains unknown after bounded exhaustion. |
| 2026-12-12 | Regression error census | Reconcile all 43 diagnostic errors and repeat all six checks in the three original multi-check scripts. |
| 2026-12-12 | Literal sequence evidence comparison | Verify both clausal traces and audit matched verdict, replay and route telemetry across 221 sources. |
| 2026-12-12 | Literal sequence proofs | Fold typed literal containment before clausal lowering and check DRAT and LRAT on the original assertions. |
| 2026-12-12 | Explicit sequence evidence | Compare all 221 regression subjects and recheck both newly admitted refutations on retained and fresh source queries. |
| 2026-12-12 | Explicit sequence containment | Lower source constructor trees to exact scalar comparisons and guard packed unit element sorts. |
| 2026-12-12 | Original-input session CLI | Check ten new source admissions and distinguish three session-capable multi-check scripts from single-result errors. |
| 2026-12-12 | Bit-vector source comparison | Verify all ten newly admitted source refutations and reconcile the 221-input diagnostic by source hash. |
| 2026-12-12 | Native bit-vector conditional syntax | Lower the cvc5 source conditional at the shared parser boundary and exercise scoped value queries. |
| 2026-12-12 | Python and Wasm reason parity | Preserve structured SMT-LIB unknown causes in both bindings and record actual Wasm runtime checks. |
| 2026-12-12 | Wasm unknown reason telemetry | Share the route wire vocabulary across model-facing solve, session and optimization responses. |
| 2026-12-12 | Wasm session parity | Verify scope and model responses in the compiled Node and browser runtime suite. |
| 2026-12-12 | Function value queries | Evaluate requested applications using the defaults printed by the model accessors. |
| 2026-12-12 | Complete unused functions | Fill visible unused function models from a typed default and refuse missing referenced interpretations. |
| 2026-12-12 | Specialized scope matrix | Retain three release comparisons for scope and packed-string rendering and run Python replay checks. |
| 2026-12-12 | Wide packed string model output | Decode wide declaration values and update incremental controls to state their declaration scope. |
| 2026-12-12 | Sort and datatype lifetime | Retire lookup names and operators with their scope, preserve earlier terms and acknowledge explicit local mode. |
| 2026-12-12 | Constant and function lifetime | Retire active name bindings and filter historical model declarations at each query. |
| 2026-12-12 | Constant-array declaration guard | Preserve malformed source bindings for type checking and keep retired declarations visible to lifetime validation. |
| 2026-12-12 | Declaration identity groundwork | Test ID-preserving unbinding and document parser and model projection dependencies before adoption. |
| 2026-12-12 | Declaration scope matrix | Record 60 release observations across declaration kinds, stack transitions, options and model requests. |
| 2026-12-12 | `d68ac35c8` | Reuse leaf decompositions and poll model search. Compare 400 release pairs and 48 deadline probes. |
| 2026-12-12 | `6fccd241d` | Replay fallback membership models with active declaration IDs. Verify all 71 flipped proxies fail and compare 400 paired inputs. |
| 2026-12-12 | `c563ed481`, `b080f93fb` | Reject lexical capture by named subterms. Check 25 invalid and 24 legal scripts and measure bindings to depth 8,000. |
| 2026-12-12 | `8229af1d8` | Reject ambiguous assertion labels. Verify 20 direct and ordered core responses across two release wheels. |
| 2026-12-12 | `ef4413d5e`, `609146b52`, `08d5576b6`, `8549f9e4d` | Preserve array scopes at large depth, retract parser definitions, acknowledge global lifetime and drop whole definition levels. Compare 46,656 traces with full snapshots. |
| 2026-12-12 | `12dd15c07` | Confirm string cores independently of packing and refuse proofs after assumptions. Compare production to 20 prototype fixtures. |
| 2026-12-12 | `ab360f7e6` | Limit model completion and requests to declarations at the active check. Verify named and raw outputs and measure returned binding counts. |
| 2026-12-12 | `ebc27f46a` | Validate the full command sequence and declaration order on word recovery. Record 621 paired parses and 3320 timed fallback parses. |
| 2026-12-12 | `6691ee697` | Keep Python replay tied to the first SAT assignment and check Boolean membership definitions. |
| 2026-12-12 | `62a93a5cb`, `d66540f51` | Replay active string assertions on the returned words and distinguish source coverage from flat coverage in the benchmark and audit. |
| 2026-12-12 | Timed Diophantine evidence | Retain independent replay, avoid cold optional Lean initialization and compare the 101-source audit. |
| 2026-12-12 | Evidence timing without reconstruction scan | Measure cold source replay independently of optional fragment classification, compare all 101 outcomes and stabilize the typed timeout conversion control. |
| 2026-12-12 | Pinned UNSAT population | Reuse the certificate audit against a specified regression archive, with source hashes and an explicit population count. |
| 2026-12-12 | Cold string evidence budget | Verify arithmetic replay on cold requests, optional Lean replay on warm requests and matched cold production latency. |
| 2026-12-12 | External Lean memory comparison | Check 78 representative modules and measure acceptance and axiom footprint of a diagnostic positive-instance variant. |
| 2026-12-12 | Computational BV export | Emit the measured Lean layout and finite checker budget. Verify exact NUM878 and ari118 exports from both entry points. |
| 2026-12-12 | External Lean phase audit | Isolate source declaration costs, verify two reformatted corpus proofs, and gate 14 native quantitative reconstruction tests. |
| 2026-12-12 | External Lean validation | Check 16 committed fixture modules and one of five corpus exports on the pinned Lean. Record four external deadlines and a mutation control. |
| 2026-12-12 | Frontier accounting | Unify typed and text sweep stopping rules and verify later on-budget LIA decisions. |
| 2026-12-12 | Frontier worker isolation | Kill and reap overdue solves before continuing the curve, with a process-level regression gate. |
| 2026-12-12 | Release Lean export stress | Execute all three ignored quantified replay reconstruction tests in release and retain raw results. |
| 2026-12-12 | Quantified certificate gate | Execute 74 evidence tests and add twelve native suites with 65 tests to pre-push. |
| 2026-12-12 | Frontier telemetry | Separate late verdicts from on-budget decisions, surface worker panics and compare calibrated sweeps. |
| 2026-12-12 | Active-query evidence gate | Fix a local-reset fixture and gate dispatch, quantified UF, regex and source evidence controls. |
| 2026-12-12 | Cross-lane regression gate | Run and gate 33 incremental solving, statistics, proof export and grading tests. Record the single-maintainer integration and publication protocol. |
| 2026-12-12 | Solver gate execution | Run five previously uncovered suites, repair global reset fixtures, and share attribution corpus observations. |
| 2026-12-12 | Solver suite gate coverage | Count executable hook targets and add the full-feature SMT-LIB session suite to the nonempty gate. |
| 2026-12-12 | Cargo build surfaces | Record 923 targets, five standalone manifests and five resolved dependency profiles. |
| 2026-12-12 | Evidence retry coverage | Verify all 88 report subjects after sharing the deadline, with identical proof coverage. |
| 2026-12-12 | Release retry comparison | Verify matched induction outcomes and measure deadline reuse at 250, 1,000 and 3,000 ms. |
| 2026-12-12 | Quantified evidence retry budget | Use the original evidence deadline and confirm an expired retry cannot extend the arena. |
| 2026-12-12 | Evidence budget comparison | Rerun five production overruns at three solver settings and separate direct verdict latency from evidence production. |
| 2026-12-12 | Report worker timing | Reconcile classifier, production, checking and residual wall time across all 88 integrated proof report workers. |
| 2026-12-12 | Cold proof classification | Attribute LRA report outliers using reversed process order and validate the reconstructed proof terms. |
| 2026-12-12 | Integrated proof replay | Recheck all 88 report subjects and 33 clausal controls on the integrated release, with raw timings and per-family counts. |
| 2026-12-12 | Integrated release evidence | Compare 221 ABBA blocks against the previous archive and verify all 221 peak RSS repeats. |
| 2026-12-12 | Directional diagnostic comparison | Report consistent endpoint decision gains and losses without promoting telemetry to preferences. |
| 2026-12-12 | `f5af35925`, `32bfcbae0`, `207c4f73e`, `e1b02b30c` | Reject foreign array indices and stabilize DL, LIA and LRA replay on fresh arenas. |
| 2026-12-12 | `64e5bb3ea`, `0c092ef21`, `a7082e65e` | Bound expanded multiplier folds and timed BV proof work, then repeat the 88-source sweep under process limits. |
| 2026-12-12 | `ee75bd092`, `c5b683572`, `dd7c98191` | Reconcile the finite review suite and guard lowered multipliers before building projected proof terms. |
| 2026-12-12 | `bd221d038`, `592bc8ba5` | Check arithmetic universals on original assignments and combine the declaration, core and evidence changes. |
| 2026-12-12 | `416d809a7`, `706db44c6` | Publish joint evidence, integrate session controls and reconcile variant coverage in the [combined record](docs/plan/notes/solver-review-record.md). |
| 2026-11-27 | `94f9d37ee` | USLM lifter (`scripts/uscode_uslm.py`): § 1030 v2 lift and GovInfo diff, Title 2 summary, 18 tests, 14 mutation guards. |
| 2026-11-27 | `aa4fc941c` | Typed rules IR v2 (ADR-2160): dates, units, money, unknown; six Title 2 regression packs decided with checked evidence. |
| 2026-11-27 | `d33ec68a4` | LIA: top-level `and` flattening, unit-equality elimination, extended Gomory, bounded minimization trials (s6314 31 s to 0.17 s). |
| 2026-11-27 | `a50579397` | Lazy-SMT unsat evidence bound to the checked assertions (ADR-2170): a refutation of P no longer certifies Q. |
| 2026-11-09 | `d0db9a442` | Real-statute rules-as-code: § 1030 lift, provision-keyed rule IR, CFAA pack with 8 checked obligations. |

Rows come from active lane files; with none active the table is empty. The
2026-09-17 results above are the last landings.

## Next Actions

**P0 preempts every track:** a wrong verdict, a crash, data loss, or a gate that
cannot fail (or is red) is reproduced, root-caused, regressed and repaired
first. Otherwise work runs in five tracks; within a track, take the first
unblocked item. Tracks may run in parallel, one lane per item.

**Solver architecture (`WIP`, solver-architecture, 2026-12-12).** The earlier review was selective. The [complete review checklist](docs/plan/notes/solver-review-checklist.md) inventories the remaining audit, including both route registries and all workspace Rust files. Review status is open. The freshness checker now reads the complete ledger and reports 16 stale divisions. Full walks on 20 pinned QF_UFLRA inputs took 12.7–12.8 ms versus 36.7–38.5 ms previously. Word-only fallback now shares the prepared forms and all 378 SMT-LIB library and integration tests pass. A typed-parse sample reached 80/80 across four datatype divisions. Second review reproduced a wrong string verdict after check-sat, found quadratic equality preprocessing and profiled quantified dispatch on 80 datatype inputs. Single checks now use their active assertions and plain long-string sessions return one answer per check. Single-check source-only sessions now preserve echoes and explicitly decline unavailable outputs. Word skeletons reuse source facts. Online UFBV tracks shared DAG cost across pop and commits only accepted terms. Estimating 2,048 successive roots took 0.20 ms versus 71 ms in isolation. All 63 UFBV tests passed. All 60 checks in 36 generated string sessions agreed with cvc5 after fixing two more capacity refusals. Offline QF_UF now keeps one incremental SAT solver for pure Boolean refinement. The pigeonhole fixture went from a debug timeout at 600 s to 1.95 s. All 37 e-graph tests pass in both builds. All 2,012 release solver library tests and 12 progress-frontier tests passed. The earlier workspace run terminated with exit 143 in the Lean kernel and predates the final two code changes. Integration with the Wasm handoff passed workspace all-target compilation, the Wasm target build and 768 native tests. The checklist now covers 2,351 Rust files. Full workspace and browser runtime validation and a paired board refresh remain open. See the [implementation plan](docs/plan/notes/solver-architecture.md).

**Solver review (`WIP`, solver-review, 2026-12-12).** See the [review record](docs/plan/notes/solver-review-record.md) and [open checklist](docs/plan/notes/solver-review-checklist.md). Direct explained dispatch respects the memory limit. Quantified UF replay recovered 83 missing source checks over 150 seeds. All 136 SAT models now pass Axeyum replay. The paired diagnostic distinguishes missing evidence from a failed check. Lexical scoping corrected wrong SAT and UNSAT results. Indexed bindings and scalar call reuse reduced observed 12-second ingestion timeouts from 30 to two across 8,618 paths. Two digests cross populations. Failed source replay no longer credits the residual solver in the tested quantified handoff. Bulk scopes preserve assertions on invalid pop. The command matrix covers 32 keywords and the typed census observed 76 of 82 IR operators. Bounded optimization now declines uncertified results. The release sweep now replays 57 of 64 SAT files. Seven string cases lack flat witnesses. A second timing block exposed startup bias. Quantified deadlines preserve the expiring stage. Clausal, arithmetic and Alethe controls reject mismatched premises. The frontier repeat passed 12 tests with BV timing advisory. Local debug and release Node and Chromium runtime cases passed at 11462083a. Shared deadlines and local scoring reduced two measured overruns with no new decision. Real DPLL abstraction handles 20,000 shared levels on 256 KiB. Ten regression sweeps yield 52 unflagged SAT replay diagnostics and zero preferences. Lazy BV preserves prefixed user symbols across projection and reuses definitions. Array acceptance now runs one reduction. Scalar replay alarms surface and timeout causes survive refinement. Text evidence checks active assertions and string premises. Isolated and in-process certificates agree on the five tested subjects. Sequential and raced portfolios now charge setup, surface worker failures and preserve cancellation. Three quantified BV stress cases pass the Rust kernel. Pinned Lean checked the 61 MB module in 1,271 seconds with an increased heartbeat limit and four reported dependencies. All three bit lowering and three model preference modes are recorded. Benchmark v40 hashes solver defaults. Synthetic memory pressure is isolated from parallel proof tests. Follow the [A, B and C assignments](docs/plan/notes/solver-review-lanes.md). All three RouteOutcome modes are recorded. Parser limits and inactive retries now have distinct accounting. Two malformed string escapes no longer produce false SAT. Time-limited attribution, mixed theories, broad workspace and final release gates remain open.

The combined A/B/C checkpoint `b9afe7998` passed the configured pre-push gate and was confirmed on remote `main` and all three lane refs. That gate includes the host workspace lint, corpus and solver unit sweeps, focused dispatch and incremental controls, and evidence and parser suites. The module graph ratchet and the full review checklist remain open. The exact release replay repeat and the post-checkpoint lazy UF deadline follow-up are in progress.

The cold integer LP probe now carries the online theory deadline into its collector and simplex. Four relaxation controls and 31 online LIA tests pass. All 16 paired deadline outcomes remain unknown. The largest arith_prp excess is 14.14 ms before and 11.52 ms after. Node and Chromium each pass 32,937 Wasm checks.

The cold LIA equality fallback reuses cached strict branches in its owned arena. Both directions still require independent LP refutation before equality propagation. All 31 online LIA and 11 counter tests pass. The 11-input release regression slice preserves verdicts and replays all six SAT models. The largest observed arith_prp excess falls from 15.52 to 11.66 ms. Node and Chromium each pass 32,937 checks. The cold LP collector and simplex still need the inherited deadline.

Native CDCL(T) polls the deadline at theory callback boundaries and within long theory assertion batches. The focused controls verify an expired solve invokes no theory callbacks and an incremental retry can still decide. All 77 native SAT tests and 32,937 runtime checks each in Node and Chromium pass. The four-input release repeat keeps all 16 unknown outcomes. Largest arith_prp caller-wall excess is 14.07 ms before and 19.06 ms after.

The oversized LIA probe uses its active deadline for difference-shape admission. Shape classification no longer adds the model's internal zero symbol. The optional pre-SAT rescue inherits the same deadline. The prior release wheel returns unknown slightly beyond the 3 s caller budget on arith_prp. All 54 difference-logic and 54 arithmetic DPLL unit tests pass. The four-input release repeat preserves all 16 unknown outcomes. The largest arith_prp excess remains about 13 ms.

**Solver review A (`WIP`, solver-finite, 2026-12-12).** The [lane record](docs/plan/notes/solver-review-a.md) compares direct, eager, lazy, automatic and incremental finite solving. The 50-input fixed matrix now admits the ten original `bvite` files and rechecks their DRAT proofs. Verdicts, DAG sizes and CNF sizes match the former translated matrix. Earlier controls covered DIMACS overflow, structural-key collisions, zero-conflict fallback, checked optimization rays, offline covers and interpolation vocabulary. All 5,184 linear arithmetic calls agreed with independent expectations in the recorded run. Remaining work includes full ground-engine records, broader finite and arithmetic workloads, CAS, distributed search and source derivations for Horn refutations.

The dispatcher reuses its lifted feature scan to avoid a redundant difference-logic walk on queries with no numeric term. The direct entry counter is the focused check. The first 221-input parity sweep matched all solve categories and replay dispositions. A follow-up defers allocating the difference-logic zero symbol until admission succeeds. All 53 focused difference-logic tests and both decision/evidence integration tests passed at the deferred-allocation revision.

A checked modular distributivity identity resolves the three original multiplication timeouts. All 101 prior UNSAT replays and all 221 solve categories match the pinned baseline.

Linear-arithmetic admission, the online probe and legacy search now share one caller deadline. An expired admission returns a structured timeout before search, and the same query decides without a time limit. All 53 arithmetic DPLL unit tests pass.

The 221-input admission replay run preserves all 884 paired verdict and model replay fields. The largest arithmetic overshoot falls from 44.55 to 12.35 ms. Total over-budget trials increase from 12 to 13.

Online integer CDCL(T) now charges atom collection, Boolean encoding and theory initialization to the same deadline as search. A zero-budget control times out during collection and the untimed control returns a replayed model.

The exact online LIA sweep preserves all 884 trial verdicts and replay fields. Across the full diagnostic set, deadline overruns rise from 13 to 16 trials. All 102 targeted tests and full-feature library Clippy pass.

Incremental arithmetic now classifies clock expiry as timeout at SAT-round entry. The expired control starts zero rounds.

The shared CDCL(T) interface extraction passes nine focused unit tests and full-feature library Clippy. The [production module scan](bench-results/solver-review-c/joint/small-array-source-replay/cdclt-interface-graph.json) reduces the largest strongly connected component from 43 modules and 141,526 lines to 31 modules and 97,137 lines. The repository graph ratchet still reports inherited debt above its 58,215-line baseline.

The over-cap UF pre-LIA unit control now checks route selection and the refutation without a wall clock. The separate budget-inversion control still verifies the timed slice. Both pass on the same full-feature test build.

Lazy UF refinement now checks its inherited deadline before abstraction, pre-seeding and refinement, and samples it during the congruence-pair scan. Unsupported arithmetic attempts recalculate the remaining budget before falling back. The expired-deadline control and strict library Clippy passed. Individual abstraction and replay calls can still overrun their surrounding checks.

Constant-array validation stops after typed command lowering. It skips execution-only route construction and records final ingest counts once per script. All 304 parser integration tests pass, including the new ingest counter regression. Release Python and Wasm preserve the source typing controls. In the three-build repeat, the four non-BV inputs take 11.65 microseconds of median parse CPU per call, down from 12.52 with full preflight and up from 7.27 before validation.

The constant-array front door checks source operands before a rewrite can erase them. All 303 parser integration tests and 61 native session tests pass. The rebuilt Python wheel rejects all four malformed controls and preserves eight tracked input outcomes. Node and Chromium each pass 32,937 Wasm checks. The four non-BV inputs take 23.41 microseconds of median parse CPU time per call, up from 13.09.

A constant-array alias rewrite reversed SAT and UNSAT when a let shadowed a free name in the substituted definition. The parser now keeps aliases mentioned beneath binders for typed array solving. All 61 native session tests pass, including both wrong-answer reproducers and a fresh-name control. Both verdicts also correct in the rebuilt Python wheel. Eight tracked constant-array inputs retain their response categories. Node and Chromium each pass 32,936 runtime checks and the local playground passes 430.

Full sessions acknowledge typed assertions and newly registered term declarations while print-success is enabled. Array lowering preserves acknowledgement positions for eliminated commands. All 60 native session tests pass, and the release Python wheel reports 21 remaining contract gaps. The identical Wasm binary passes 32,935 checks in Node and Chromium and 430 local playground checks.

The Python session audit now emits each observed archive delta and every prototype gap with its fixture and command index. The rebuilt option wheel reproduces all 15 expected deltas and 32 unresolved gaps. Strict mode still exits 1.

Full sessions expose seven effective option values at the command point. All 59 native session tests pass. The rebuilt Python audit checks 107 prefixes and 48 string cores, and its strict comparison identifies 32 remaining category gaps. Node and Chromium each pass 32,934 Wasm runtime checks, and the local playground passes 430 checks.

Full sessions acknowledge successful push, pop and reset-assertions when print-success is enabled. All 58 native session tests pass. The Python repeat checks all 107 prefixes and 48 cores, leaving 34 strict contract gaps. Node and Chromium each pass 32,933 runtime checks.

The release session rerun returns four replayed SAT and two checked UNSAT results in six active checks. The rebuilt Python wheel checks 107 prefixes and 48 cores. It records three newer batch refusals for discarded declarations, with 42 prototype category gaps still open. Independent ground set enumeration contributes 2,520 matching checks to the Node and Chromium suites.

**Solver review B (`WIP`, solver-sessions, 2026-12-12).** The [lane record](docs/plan/notes/solver-review-b.md) covers scoped declarations, model completion, string witnesses, session behavior and structured unknown reasons in Python and Wasm. The latest 221-input single-result diagnostic reports 31 errors and 17 unknowns. The unchanged source length of a literal replacement now certifies an original contradiction. The five original packed-length refusals now yield four replayed SAT models and one structured unknown. The remaining first diagnostics include three single-result API refusals, ten unsupported sequence element sorts and symbolic replacement consumers. Interval matching now clears the former symbolic-regex conversion diagnostics for the four outstanding fixtures. Nonexpanding symbolic replacement admits three original SAT inputs with independent source replay and moves two errors to structured unknown. The four new sequence models replay on the flat assertions and on independently decoded source sequences. It has 65 flat SAT and seven source-word SAT replay passes. Ten original `bvite` inputs and two explicit-sequence containment inputs now decide. The session CLI decided all six checks in three scripts declined by the single-result API. Full and verdict-only execution agree, and all six isolated assertion prefixes pass fresh and retained evidence replay. Both sequence refutations now pass direct DRAT and LRAT checking. The S-expression reader now polls a supplied deadline by byte progress, including within long lexemes. The release Ridecore repeat returns a structured parser deadline under 8 GiB, with 1.43 s of return-time spill after the configured parser deadline. On the capped Ridecore cleanup repeat, both iterator runs returned a structured timeout and one of two original cleanup runs aborted. Next review the remaining sequence sorts, symbolic regex operations, timeout spill and unavailable source replay, keeping session outcomes separate from the batch error count.

The packed finite-set parser now declines coupled cardinality arithmetic before allocating slots. The 447 SMT-LIB tests and doctest pass. The finite-domain defect also affects pointwise constraints. Five pairwise distinct Boolean sets falsely return SAT with flat replay. Source sort checks, finite-domain realization, and exact arithmetic over cardinalities remain open.

Finite-set discovery now indexes canonical literals in first-appearance order, caps the table during discovery, and detects cardinality in the same walk. Declaration and witness sizing scans poll the ingest deadline. The recursive rewrite and source-domain correctness gaps remain open.

The pinned release returns false UNSAT for five distinct integer sets after simultaneous let-binding. The direct assertion returns SAT with flat replay. The interim witness estimator now budgets for the local names and gives both forms equal width. Exact operand sorts remain open.

The homogeneous Bool and small BV set fragment now uses exactly the source domain cardinality, up to 128 slots for BV7. The exact route recognizes explicit domains through zero-argument function declarations and simultaneous lets within its restricted term vocabulary. Full typing, mixed sorts, aliases and wider domains remain open.

Set operations now require their packed operand width before lowering membership, relations and popcounts. The 26-test verdict suite covers malformed raw words of different widths. Same-width source values and mixed element sorts still need source typing.

Known direct source operands are now checked before set packing, including scoped declarations and simple sort aliases. Mixed set equality and wrong member sorts are rejected. The check now follows simultaneous let bindings and explicit quantified binders. Simple compound set results now carry their element sorts through constructors, conditionals, annotations and lets. Function applications, arrays and pattern bindings still need source elaboration.

The packed parser now honors the cvc5 sequence length spelling on declared sequences. The original update-equality case reaches the solver and returns unknown. Both satisfiable controls decide, and the same-width bit-vector control is rejected.

The original integer sequence update contradiction now decides from the asserted length and distinct singleton writes. The rule declines scoped or non-conjunctive premises.

The session now uses the exact source contradiction on an eligible active check. All 55 session tests pass, including post-check and retracted-premise controls. The 221-input single-result sweep retained all baseline verdict and replay fields except the newly decided update fixture.

The original Boolean sequence empty-access fixture now has a replayed SAT model. Binary comparisons resolve the bare empty sequence from declaration provenance. The opposite access polarity also replays.

The pinned 221-input contextual-empty sweep recovered one SAT input and preserved the other 220 verdicts and replay fields. Explicit extraction compared with empty now resolves the vendored negative-length case through exact typed lowering.

The extraction sweep preserved 220 prior outcomes and resolved the original negative-length input. All regular language difference routes now accept the standard left-associative form.

The original cvc5 case-conversion and reversal fixtures now return SAT, and both models replay on the original source. The exact regex difference sweep keeps the prior 220 outcomes and leaves 27 errors.

The pinned case and reversal sweep recovered two SAT models and preserved the other 219 verdict and replay results. The two regex-search fixtures now decide, with checked start, end and empty-language behavior.

The regex-search sweep recovered two original inputs while preserving the other 219 results. Fixed match schedules now admit symbolic replacement on literal inputs. Whole-word regex self-replacement has a checked source refutation.

The replacement sweep recovered two inputs with the prior 219 verdict and replay results preserved. The original symbolic code-point inputs now return replayed SAT models, and the scoped packed guard preserves a Unicode-only query as undecided.

The Unicode sweep recovered two SAT fixtures with 219 prior outcomes preserved. The original nested Boolean suffix contradiction now reaches a source-only session verdict.

The nested suffix sweep recovered one source UNSAT outcome and preserved the other 220 records. The self-update fixture now also decides through typed source admission.

The original singleton-read fixture now decides from typed source premises with a checked function signature and index. The out-of-bounds Boolean control remains satisfiable.

The pinned singleton-read sweep changed only the original fixture, leaving 16 errors and 17 unknowns. The 83-test full-feature evidence suite passed.

The singleton-prefix source rule handles the original nested sequence of strings, including its Boolean suffix premise and negated prefix.

The pinned singleton-prefix run resolves only its target fixture. The remaining population has 15 errors and 17 unknowns.

The Rust and Python length-route replay paths evaluate original string and integer expressions using the witness from the same solve. The packed view remains reserved for faithful packed assignments.

The rebuilt Python SMT suite passes 47 tests, with 28 CLI differential cases skipped. The over-cap parse control now asserts the word-only fallback and withheld flat view.

Finite-set and constant-array syntax discovery now polls by S-expression node count, including within one command. The phase-specific timeout controls pass, as do 444 SMT-LIB tests, one doctest and strict all-target parser Clippy. The theory rewrites after discovery and the cost of reclaiming the partial tree still need measurement.

Finite-set operator validation and cardinality sizing now use iterative scans with the ingest deadline. A 32,768-level synthetic tree preserves the expected cardinality count and both scans return distinct timeout phases when expired. The finite-set rewrite and constant-array rewrites retain separate depth and deadline risks.

The pure-BV set-cardinality lowering now preserves the source order when a literal precedes the cardinality expression. The regression demonstrated a wrong ground result before the fix and checks all five comparisons in both orders afterward. All 446 SMT-LIB tests and one doctest pass. The solver front door returns UNSAT for the false literal-first comparison and SAT for the true comparison on the same singleton.

The published checkpoint's Wasm build exposed deadline type mismatches at the S-expression reader, finite-array enumeration and natural induction. The reader now shares the parser's platform clock, and both solver routes use the existing solver clock alias. All 446 native parser tests and one doctest pass. The same Wasm binary passed 30,408 checks in both Node and Chromium, including both literal-first cardinality cases. See the [runtime receipt](docs/plan/evidence/wasm-2026-12-12/solver-clock-runtime-receipt.json).

Contextual `seq.empty` now performs its pattern check inside the list arm, where Rust 1.88 supports it. The locked workspace check, all 446 SMT-LIB tests and one doctest pass on Rust 1.88. The focused peer-sort regression also passes on the local nightly toolchain. The regression covers both operand positions, local shadowing and an invalid same-width bit-vector comparison.

The release wheel decides 19 of 22 nonempty controls for 11 catalog gaps, with all nine SAT models replayed and three Alethe exports. Both QF_EIA controls report unsupported binary exponentiation. The quantified SAT UFLRA control returns incomplete. Python session outcomes and typed reasons agree on all 22 controls.

The historical SMT-LIB comparison uses September 11 and December 13 release builds and the ledger’s pinned QF_BV, QF_SLIA, and QF_LIA lists. QF_BV finished with 187 versus 186 decisions, zero SAT/UNSAT disagreements, and 11.1% lower strict wall PAR-2. QF_SLIA completed with one extra uncertified UNSAT and no opposing verdicts. QF_LIA finished with 118 decisions in each arm, one SAT gain and one SAT loss, and no opposite verdicts. Strict wall PAR-2 fell from 20.6308 to 20.5827 seconds and caller-wall overruns from 70 to 38. Peak RSS increased. The first QF_BV recovery is a source-replayed SAT on Sage2 bench 10451. The tracked capture command reproduces the September limits and saves each revision, source digest, binary digest, stdout, stderr, exit code and caller-wall duration. The verifier requires full input coverage and rejects conflicting SAT and UNSAT decisions.

The 200-pair QF_SLIA source-budget intervention lowered strict PAR-2 but lost two in-budget UNSAT decisions. The experimental cap does not qualify for shipment. The retry variant retained all verdicts and recovered four timing slots in 200 pairs. The instrumented 50-pair retry retained all decisions, logged source entry on both arms for every input, and improved strict PAR-2 from 11.2910 to 10.6334 seconds. The source-string entry event survives a real watchdog; all 29 route-trace tests pass. The scoped follow-up kept all seven control decisions and replayed each of the four SAT models in both builds. The scheduling patch remains experimental.

Rust solved scripts can now check a packed string model against the retained source with bounded stack and string work. The 121 parser tests and 28 focused solver tests passed, including wrong-layout, wrong-model and missing-binding controls. The source-string ladder now shares one deadline across its stages. The expired-budget witness control passed with all 122 parser tests and 28 focused solver tests. The opt-in release sweep covers 221 inputs with four blocks each. Packed replay passed on 13 SAT inputs and the sweep retained 15 front-door refusals.

The SMT-LIB front door skips a deterministic concrete string witness retry after the source-first ladder already ran it. All 27 focused full-feature tests passed.

The SMT-LIB catalog census covers 25 published logic definitions, nine theory names and 1,702 tracked input files. The release session accepts all 25 catalog logic names on empty queries. Seven catalog names have no tracked declaration and seven have no matching pinned population. The cross-logic family screen remains a lead for held-out selection.

The combined record reconciles 2,358 Rust paths and 17 session command variants. Its denominator check rejects stale or missing rows. The release command matrix verifies 96 observations with two pinned get-option changes. Strict route replay of the 221-input presolve archive observes 30 registered labels and 20 unregistered labels. Producer and consumer review remains open.

The repaired Wasm release passes 30,408 runtime checks in both Node and Chromium and 430 local playground checks. A targeted Wasm session proof hit a 12-second watchdog. Session get-proof now uses the shared bounded Alethe emitter, and 14 native session and standalone proof tests pass. The targeted Wasm repeat now returns UNSAT and a proof timeout response in 3.24 seconds. The three new runtime controls pass in Node and Chromium.

All 110 release reports retain their replay and export controls after SMT-LIB proof budget sharing. A stable Wasm check exposed six new clock-type errors across three proof modules. The modules now use the platform clock and the Wasm compile check passes.

The LRAT release audit preserves all 110 replay and export controls. SMT-LIB proof export shares its ingest deadline and declines late emitter starts. The targeted BV export no longer reaches the array/EUF emitter after expiry, while its wall time stays near 3.2 seconds.

LRAT elaboration checks the deadline within RUP and RAT clause scans. All 26 LRAT tests pass. The matched BV proof export still returns absent with similar wall time in the targeted repeat. The end-to-end overrun remains open.

The exact 221-input release join preserves all classifications and replay records, with no disagreements in 756 joint decisions. The feedback report reconciles evidence-stage timing for all 110 instrumented reports and retains the separate export worker cost. Legacy archives still validate without attributing unmeasured stages.

The post-fix audit keeps all 110 release replay controls and 26 checked refutations in the 66 pinned reports. The longest pinned report takes 3.165 seconds. The archive validator accepts legacy and instrumented records, with strict checks against mixed or partial telemetry. The string and nonlinear integer deadline controls now enter the named integration gate.

The instrumented release passes all 110 replay controls. In 66 pinned reports, 26 checked refutations persist and 15 solver timeouts are distinct from four incomplete results. Two pre-solve overruns are addressed. The BV/UF subject now returns uncertified UNSAT in 0.319 seconds, and the closed-universal subject returns unknown in 3.008 seconds.

Evidence diagnostics now record the report's producer, typed unknown reason and fresh and changed-source replay times. The bare UNSAT fallback captures its native artifact before optional proofs can change the thread-local channel. Propositional grades use the remaining report budget and theory-dependent grades remain uncertified.

The portable instance retry now declines when extraction inserts a ground assertion absent from its source anchor. On the pinned UF input, an ABBA repeat reduces median report production from 2.978 to 2.300 seconds. One of six candidate reports is unknown. The 110 release replay controls and 26 checked refutations in the pinned audit persist. The pinned audit records zero worker alarms. Four uncertified reports gain dispatch trust annotations.

The 221-input matched release repeat preserves all classification, proof and trust records, and all 110 UNSAT reports pass retained, fresh and changed-source controls. Deadline and BV/FP evidence suites now enter the integration gate. The full sweep caught two integer-probe registry rows out of order and the rows are now sorted.

Three pinned release controls confirm that RDL returns unknown in 3.01 seconds under a 3-second deadline. The former quantified BV and AUFLIRA worker errors now return uncertified UNSAT in 25 and 59 ms. The 66-input repeat preserves all 26 checked refutations with zero worker alarms. One earlier uncertified UNSAT returns unknown under the shared budget. Certificate coverage follow-up remains open.

The pinned proof diagnostic returns 26 checked refutations, six with uncertified steps, plus 20 bare UNSAT, 17 unknown, two errors and one watchdog. Integer blast helper freshness and combined replay sharing address two observed failures; quantified BV lowering is still open.

The final RC release returns six solver timeouts with zero watchdog exits. A frozen pinned proof diagnostic adds 66 subjects across 34 existing lists for fresh replay and trust measurement.

RC-15 now returns a simplex deadline in release. RC-09 still hit the watchdog after bound proving. A stack capture located the late polynomial fallback. The fallback now shares the deadline, with an early capped identity probe preserving the nonlinear regression.

Integer-box bound proving and Diophantine row reduction now poll the existing deadline. Verdict-only row reduction omits certificate provenance. RC-09 and RC-11 return solver timeouts. RC-15 exposed a second deadline omission in simplex, now addressed inside each branch-and-bound node. The previous revision passes all 110 release evidence controls.

The 27-input historical LIA comparison, with three matched watchdog exits, shows higher peak RSS in 20 of 24 completed pairs. Restored the earlier admission-state lifetime. New phase breadcrumbs locate the three deadline overruns in integer-box bound proving and Diophantine elimination.

All 110 arithmetic-reuse release evidence reports pass retained and fresh replay plus changed-query controls at the documentation descendant. Evidence kinds, trust records and Alethe availability match the prior release.

Arithmetic fallback reuses the admitted Boolean skeleton. The phase control requires one build and one fallback solve. All 55 arithmetic DPLL tests pass. The 221-input release sweep preserves verdicts. Widened large LIA peak RSS rises from about 60 to 73–74 MiB. Exact-revision Wasm Node and Chromium runtime checks and the Chromium playground pass.

Widening arithmetic admission for the large LIA regression leaves all 16 paired trials unknown. The oversized-arithmetic trace now preserves the bounded probe outcome alongside the initial admission refusal.

The Gauss release matches all 221 ordinary solve classifications and all 110 prior replay controls. Two of the 17 ordinary unknowns have checked source refutations through the evidence API. The remaining 15 evidence reports are unknown.

The shared-deadline release passes all 110 prior replay controls. Gauss now has checked induction evidence using an exact affine difference between consecutive products, with a changed-recurrence rejection control.

The arithmetic probe and automatic evidence fallback now share the original deadline. Gauss remains unknown with up to 99 ms of overshoot in the paired release control. Factorial-bound release replay verifies independently in both modes.

The induction reserve diagnostic changes one verdict across the 12 fixtures. Factorial-bound reaches induction in both reserve arms. A deterministic ground product relaxation now enables retained and fresh certificate replay on the original source under the default report configuration. Gauss remains unknown and its reserve-arm evidence runs overrun the report deadline.

The 12 remaining single-query errors match ten unsupported, one syntax and one term-sort result in the typed input scan. All 17 unknowns remained unknown in four trials each at 10 seconds. Three still time out and 14 report incompleteness.

The exact-cancellation release verifies all 110 retained and fresh UNSAT reports, rejects all changed-query controls and records zero uncertified trust steps in the 221-input population. The matched solve comparison found zero disagreements over 756 joint decisions. The feedback join records zero alarms and zero human preferences. The 60-second input rescan completed all 8,618 records and produced the 1,312-cell typed coverage matrix. Three single-query refusals were rerun through the session CLI, yielding four SAT and two UNSAT verdicts. Per-check active-query model and certificate replay passed for all six; the session proof export remains unsupported on the two BV checks.

The miter independently checks Float-carrier canonicalization and reinterpretation. The release rerun verifies all 110 reports and leaves three Fpa2Bv steps. A source proof of the original negative absolute-value query bypasses FP translation, and its release sweep passes all 110 controls with two remaining Fpa2Bv steps. The round-to-integral release passes all 110 controls with one remaining Fpa2Bv step. The original exact-cancellation case now has a source proof with changed-mode, magnitude and infinity controls.

The evidence-only miter estimate now admits the explicitly zero-padded 65-bit multiplication. Its retained and fresh controls pass and a changed satisfiable query is rejected. The production memory estimate still charges full widths.

End-to-end benchmark replay now regenerates both CNFs for the active query and rejects independently valid proofs substituted from a different query. The plain BV DRAT fallback now retains a query-bound miter when the bounded attempt succeeds. The plain-BV release rerun upgrades two reports while retaining all 110 replay controls. The store-value route also attaches a miter to its re-derived equality, with targeted source and mutation replay passing on both original inputs.

Hosted Wasm and MSRV passed on `cfbe2df4f`. An isolated historical-byte control restored the Lean U2 contract check and all 12 dependency tests. The live runner differs from the frozen contract and remains unqualified by it.

**Solver review C (`WIP`, solver-evidence, 2026-12-13).** The [combined record](docs/plan/notes/solver-review-record.md) tracks certificate production, independent replay, external Lean checking and trace quality. The original 88-subject proof audit verified 73 with timed production and two more offline. Later runs verify exact Lean exports for NUM878 and ari118 and separate 38 theory reconstructions from 40 structural attestations in the 78-module representative check. The conjunctive BV corpus proof remains externally unverified. The frontier harness now reaps overdue workers and uses one on-budget accounting rule across typed and text entry points. The named gate covers 83 of 358 solver suites, including focused subsets, with 274 unreviewed entries. An original replacement-length contradiction now has source-bound evidence and a pinned Lean arithmetic replay. Timed cold reports now preserve the checked source certificate without initializing the optional Lean template. Two matched cold controls measured 5.0 to 12.9 ms for the new arithmetic reports, with warm and untimed reconstruction still verified. The source audit now accepts a pinned regression archive with an explicit expected UNSAT count. The latest 101-subject population includes all 88 historical subjects plus ten BV, two sequence and one string input. The initial 101-subject audit verified 86, including all 13 additions. Direct DRAT and LRAT checks passed on all 43 QF_BV subjects. A second source audit omitted optional fragment scanning and matched all 101 replay outcomes and trust entries. Timed Diophantine evidence now defers cold optional Lean reconstruction. All 101 source outcomes matched again, and paired cold measurements on two Diophantine inputs fell from 3.283–3.573 seconds to 3.676–6.442 ms. The earlier guarded parity report took about three seconds, including 4 ms in induction itself. The route now shares one budget across its obligations and scans shared terms iteratively. Fresh replay of both parity ground controls now passes after isolating Alethe staging allocations. Native induction evidence replays source-derived obligations and rejects changed premises and swapped proofs. All four formerly uncertified induction subjects in the 101-source audit now verify, and exact scalar lowering verifies the original literal sequence replacement. Exact string rewrite and containment evidence closes the seven previously unfaithful source checks. The latest audit verifies all 101 original UNSAT reports. Exhaustive Boolean-array replay and clausal checks of forced last-write values close the three remaining gaps in this audit. The exact final array revision repeats all 101 retained and fresh checks and rejects all 101 changed-query controls. Arithmetic DPLL reports an external DRAT artifact only when it carries one. The feedback evidence join matches 101 UNSAT source reports with a same-revision solve sweep and rejects cross-revision and failed controls. The pinned replay audit observes nine of 15 trust IDs across 24 evidence kinds and preserves uncertified lowering flags. The 442-trial timing audit finds different final and costliest routes in 261 of 346 traced decisions. Feedback remains diagnostic, with zero human preference labels. The [hardware routing registration](docs/plan/notes/solver-review-hardware-routing.md) freezes 24 source digests and a paired eager versus lazy protocol. Historical cross-logic hardware variants make this cohort diagnostic. The runner records cold per-arm resource and trial data for all frozen inputs. The [generated routing evaluation](bench-results/solver-review-c/joint/generated-routing-holdout/README.md) compares eager and lazy routing on four frozen mathematical families. Lazy fails the registered criterion. Both arms time out on all three raw multiplication identities. The SMT-LIB evidence producer now supplies its ingest deadline and records blocked ingest as an unknown without a faithful replay subject. Next reconcile the observed proof and budget gaps and validate policy comparisons on held-out workloads.

The interleaved finite-set release comparison matched all 884 verdict and replay observations across 221 archived inputs. Nine focused probes confirm the targeted changes. The repaired revision then repeated all 884 observations and all 110 UNSAT replay controls with zero join alarms. Eight reports still contain nine uncertified steps. The isolated miter certifies all three pure-BV subjects on the clausal fallback. The FP subject remains uncertified. The local stable trust-closure gate passed with zero guard failures.

The source rewrite certificate now verifies the original cvc5 sequence update contradiction and an in-bounds nonzero-index control. Fresh and retained replay agree.

The pinned source audit now verifies 102 refutations and rejects every changed-query control. All 101 prior evidence kinds, outcomes and trust fields match the baseline.

Retained and fresh replay verify the original explicit extraction contradiction, including negative and out-of-bounds controls. A positive in-bounds extraction returns SAT and rejects the certificate.

The pinned extraction audit verifies 103 source refutations and rejects all changed-query controls. All 102 prior evidence kinds, outcomes and trust fields match.

The left-associated regex difference replay raises the pinned verified population to 104. The audit matches all 103 prior evidence kinds, outcomes and trust fields.

The case and reversal revision retains all 104 verified source refutations. The new regex-search contradiction now also has fresh and retained source replay with satisfiable boundary controls.

The regex-search replay audit verifies all 105 original UNSAT sources and rejects every changed query. All 104 prior evidence kinds, verdicts and trust fields match.

The replacement sweep now verifies 106 original UNSAT reports in retained and fresh replay. All 105 prior evidence kinds and trust fields match, and all changed subjects are rejected.

The Unicode replay audit preserves all 106 refutations. The nested Boolean suffix fixture passes retained and fresh replay through the same source fallback on both timed and untimed ingestion.

The nested suffix audit verified 107 source refutations. Its Alethe availability control found a packed-view error, now handled as an absent Alethe proof. All 81 full-feature evidence tests passed at the suffix revision.

The exact self-update audit verifies 108 retained and fresh refutations, rejects all changed-query controls, and records absent Alethe for both source-only sequence cases. The singleton-read fixture also passes retained and fresh source replay.

The self-update feedback join records Alethe export availability separately for all 108 checked UNSAT cases. It retains eight uncertified trust entries and zero preferences. The repeat timing audit locates six over-budget trials across three inputs.

The singleton-read audit verifies 109 UNSAT refutations with 19 Alethe exports, 90 absent exports, eight reports with an uncertified trust step and zero preferences. All 108 prior replay and export results match.

The paired sweep comparator validates matched sources and schedules and records by-family verdict, replay, deadline and PAR-2 metrics. Corrupted digest, budget and population controls fail.

The singleton-prefix witness cites two typed source conjuncts and checks equality of the singleton elements before refuting their negated prefix.

The online LIA audit preserves all 109 checked UNSAT records. The singleton-prefix audit verifies 110 with 19 Alethe exports, 91 absent exports, eight reports with an uncertified trust step and zero human preferences.

Quantified e-matching clock exits now report a typed timeout. The final ground check retains its cause alongside the loop stop, and the outer timeout keeps the refuter detail when the shared clock expires. Both focused controls pass.

The 221-input repeat preserves all verdict and replay fields and confirms distinct interleaved and final ground-check timeouts in six traced trials. The singleton-prefix census observes 30 of 45 registered labels, and three more appear in focused SMT-LIB controls.

Ground refutation retries preserve operational errors when a quantified conjunction has a quantifier-free subset. Only an unsupported-fragment error takes the subset retry.

The feedback audit excludes a copied trial block or a source absent from a compared run from its stable replay diagnostic. Three verified archives yield 68 diagnostics and zero human preferences. The single-block copy control is flagged.

The evidence join checks each observed trust ID against the registry at the pinned solver revision. An injected unregistered reduction fails the join and all genuine archived trust records still validate.

The paired sweep can record source replay for a retained length-route model, including long strings and integer bindings. Wrong values fail replay and ill-typed bindings are unavailable.

Supported length-route SAT evidence now carries the original query and symbol mapping. The text evidence checker binds the certificate to retained or fresh source premises and evaluates the current model.

The module-graph comparison identifies an inherited 43-module theory cycle and one added length evidence edge. The attachment now uses the existing model interface. The local error-type move reduces the reconstruction cycle but increases layer fan-out, so it remains an experiment.

The exact length evidence revision preserves all 884 paired observations and passes all 110 source refutations. Its eight length evidence tests pass, including fresh SAT replay and mutated models or subjects.

The quantified e-graph route now starts its deadline before assertion splitting or nested-universal extraction and carries that deadline into the instantiation loop. The new zero-budget control reports an admission timeout, and the untimed control refutes the same assertion. All 135 focused e-graph tests pass. Deadline polling within individual admission traversals remains open.

Feedback diagnostics now flag a verdict that arrives after its solve budget. Independently replayed SAT remains visible, while a late trial excludes the source from the stable-route count. The two archived length-route runs still give 69 stable flat-replay subjects and contain no late decisions. A mutation test distinguishes the deadline boundary from a one-nanosecond overrun.

The published `b9afe7998` release sweep and same-revision evidence join verify all 110 UNSAT subjects with both retained and fresh replay. All changed-query controls fail. Eight verified reports carry an uncertified trust step. The join records 19 returned Alethe exports, 91 absent exports, and zero alarms or human preferences.

The trust-ledger derivation test exposed a missing entry for the store-value array evidence route. The ledger now records checked array elimination for that route and partial coverage for the reduction overall. Both ledger suites pass and are named in the integration gate.

**Rules-as-code (`WIP`, rules-as-code, 2026-11-09).** 18 U.S.C. § 1030 is lifted
from GovInfo (`scripts/uscode_lift.py`: 104 provisions, 49 resolved reference
targets) and compiled through the provision-keyed rule IR (`scripts/rules_ir.py`:
anchor, literal, dependency, and reference gates). The CFAA pack has 8 checked
obligations in `rules_as_code_examples` (4 certified `unsat-arith-dpll`, 4
replayed `sat` findings) and a 221,184-row three-way validator sweep. Next, in
order: lift the OLRC USLM XML for Title 18 and diff it against the GovInfo lift;
model § 1030(b) and the attempt clauses; model the (g) limitations period as date
arithmetic; lift § 1029 and check a rule spanning both sections. Detail:
[`docs/rules-as-code/ROADMAP.md`](docs/rules-as-code/ROADMAP.md).

**USLM lift (`WIP`, uscode-lift-uslm, 2026-12-14).** `scripts/uscode_uslm.py`
lifts USLM sections and whole titles into `axeyum.uscode.lifted/v2` from markup
only (status and transfer redirects, tables, footnote anchors, typed notes,
source credit, enacting Act, linked references). 18 U.S.C. § 1030 agrees with
the GovInfo lift on all 104 provisions (15 texts differ in quote style only);
Title 2 at release point 119-142 is summarized (1,612 sections). Gates: 18
tests, 14 mutation guards, two check.sh freshness steps. Next: resolve
Act-relative words ("this title", "this Act") to the recorded enacting Act's
unit. Not covered: the 29 internal references v1 resolves from prose carry no
USLM markup, so v1 stays their source. Detail:
[`docs/rules-as-code/uscode/README.md`](docs/rules-as-code/uscode/README.md#lifting-from-uslm-olrc-release-points).

**Typed rules IR (`WIP`, rules-ir-typed, 2026-12-14).** `scripts/rules_ir.py`
compiles `axeyum.rules-ir/v2` (ADR-2160, proposed): dates, durations with units,
money in cents and exact rationals lowered exactly to QF_LIA, Kleene
three-valued rules with a known/value dual rail, and code and semantic gates
settled by a witness or a checked `unsat`. Six Title 2 regression packs and
three vacuous packs are committed; `rules_as_code_examples` decides every
emitted obligation with checked evidence. Solver work those obligations needed:
top-level `and` flattening in preprocessing, unit-equality elimination and an
extended Gomory pass in integer decisions, and a 2,000-node budget for
deletion-minimization trials. Still open: the 3 s evidence on 357 comes from
arith-DPLL search (10,412 lemmas), not preprocessing; 4579 Diophantine evidence
takes 5 s; unbounded slabs still spend the full 50k-node budget first. Detail:
[`docs/rules-as-code/typed-ir.md`](docs/rules-as-code/typed-ir.md).

**Evidence binding (`WIP`, evidence-verify, 2026-12-14).** `Evidence::check`
for `UnsatArithDpll` and `UnsatLraDpll` now runs `verify_for`: the carried
skeleton must equal the rebuilt abstraction of the checked assertions, and every
lemma literal must be its own proposition's atom (term, polarity, theory).
Before, a refutation of P was accepted for any satisfiable Q in the same arena
(ADR-2170, proposed; 7 tests in `tests/evidence_assertion_binding.rs`, 5 failed
before). Main also checks Farkas certificates against the assertions and
rechecks Boolean DRAT proofs against reconstructed terms. Next, audit the
remaining proof formats for assertion binding and add negative controls for
each distinct replay path. Detail:
[ADR-2170](docs/research/09-decisions/adr-2170-lazy-smt-evidence-is-bound-to-the-checked-assertions.md).

### WASM — all relevant Rust workflows (`PAUSED`, 2026-12-12)

Implementation is paused explicitly by the user. The handoff contains all27
workspace crates and standalone capability reviews and preserves the full objective,not a narrower
coverage target. Latest implementation:`d50c8f5f2`;measured portable array
frame:`d3cb28ac9`. The latter passed30383Node/Chromium and430UI per profile;
the later compound repair has325IR tests and Clippy passed,with broader gates
pending. No full workspace/aggregate pass,migration percentage or deployment
is claimed. Historical WASM component lanes are archived.

On user-directed resume: **WSM-1** close source-qualified validation and diagnose
workspace memory failures;**WSM-2** finish admitted typed sorts/models;
**WSM-3** expose transformations/planning/lowering and lifting;**WSM-4** complete
evidence/kernel workflows;**WSM-5** census and complete CAS families;
**WSM-6** implement verification/property/EVM/machine/search/scenario consumers;
**WSM-7** audit the complete package and final integration. Each route needs
exact values,owning sorts,cumulative admission,source binding and replay.
[Current state,module table and exit criteria](docs/plan/notes/wasm-roadmap-2026-12-12.md).

### SOL — Solver parity

Close the measured gap to the named reference division by division, never
trading a verdict for speed. Every lever ships only under the ship criterion
(0 stable losses, 0 flips, ≥ 1 stable gain on pinned **and** held-out); a lever
that fails it stays OFF with its A/B in an ADR. Detail:
[families](docs/plan/families/README.md),
[stock-take 2026-09-16](docs/plan/five-divisions-stock-take-2026-09-16.md),
[CDCL consolidation plan](docs/solver-comparison-2026-09/12-cdcl-consolidation-plan.md).

1. **SOL-1 Re-measure the board on head.** The ledger frame `c1d6db6fe` is 976
   commits behind `a38d5f5da`; the A13 frame `db31113fa` is 425 behind; and the
   ledger is badly stale for QF_NIA (41 ledger vs 87 on the 09-17 board) and
   QF_DT (114 vs 171). Run all 16 lists through `scripts/parity-run.sh` at one
   commit, plus a same-day z3/cvc5 reference board on the identical lists.
   *Exit:* 16 ledger entries at one solver commit, 0 disagreements, and
   `scripts/check-parity-freshness.py` exits 0 (it exits 2 today — ENG-1).
2. **SOL-2 Finish CDCL(T) consolidation (phase B4).** ADR-1908 made the native
   core the one CDCL(T) driver, but `ufbv_online.rs:1468` and `:3498` still
   build `CdclT`; ADR-1913 scopes it as a swap gated on one probe. *Exit:* no shipping path
   constructs `CdclT`; board verdict-invariant against SOL-1.
3. **SOL-3 Linear arithmetic depth** (QF_LRA 107/145, QF_UFLRA 142/198,
   QF_IDL 113/123 on the ledger). In order: budget hand-back from a
   non-converging online search (the `ecoliMILP` shape) and the `sc-19…25`
   search cost; the 7 files stopped at a pivot-0 deadline poll
   (`simplex.rs:1441`); the 49 `cilled`/`minepump` QF_UFLRA files that land at
   ~25 s; `dl-online` as a portfolio arm and QF_IDL's 19 early declines.
   *Exit per lever:* ship criterion, plus the five LRA/DL/LIA z3 fuzzes green.
4. **SOL-4 Nonlinear and quantified** (QF_NIA, QF_NRA, UF/UFNIA/UFLIA).
   67 of 116 undecided QF_NIA rows timed out inside the linear relaxation
   (stock-take, before ADR-2148 shipped); S12's
   coefficient-width rung was never built; ADR-2149 (nested-binder activation)
   is registered OFF with no A/B run; ADR-2134 (+4 pinned QF_NRA, 0 held-out
   movers) stays OFF. *Exit:* one shipped lever per division under the ship
   criterion, or an ADR recording why the named mechanism is not the block.
5. **SOL-5 Dispatch cost and cause coverage.** `int-real-relax` decides 0 of
   198 rows while costing 754 s (ADR-2106); QF_RDL's last 2 files have no
   census; the families tree has no files for QF_DT, QF_S, QF_UFLRA and calls
   QF_FP "not entered". *Exit:* the rung is budgeted or removed by A/B; every
   ledger division has a family file with a cause or an explicit "no".

### LIB — Library and the flywheel

Make the flywheel automatic: the system should establish theorems nobody wrote
proofs for, through the one trust anchor (ADR-0601), as graded statement
families (ADR-0603). The metric is the trusted base and unassisted results, not
volume. The L0–L4 programme (ADR-0717) is done through S6, C3, G5 and D5;
what remains is below. Detail:
[throughput](docs/formalized-math-2026-08/05-throughput.md),
[CAS](docs/math-department/13-computer-algebra.md).

1. **LIB-1 Closed-loop batch discovery (D6).** *Exit:* a batch establishes a
   theorem whose checked proof consumes a theorem an earlier batch established,
   with no human-written target proof and an empty axiom footprint.
2. **LIB-2 Statement families, MOS-0.** None of the MOS files exist yet
   (`artifacts/statement-families/`, `scripts/check-statement-families.py`).
   *Exit:* every family row resolves to its declaration and receipt, and the
   targeted negative controls fail.
3. **LIB-3 CAS remainders.** Seven items of `13-computer-algebra.md` are `[~]`
   (1, 3–7, 9), e.g. moving four of five CAS arithmetic copies onto
   `axeyum-arith`, Galois groups, multivariate factorization. *Exit:* each item's
   own remainder, and the certified floor in `check-cas-trust-registry.py`
   rises above 151.
4. **LIB-4 Library artifact compatibility C4/C5.** C4's first demand-gated
   feature measured +0 population survival (ADR-1667). *Exit:* a C4 feature with
   nonzero survival, or C4 closed by ADR; C5 stays conditional on adapter use.

### EVD — Evidence and Lean

Every unsat/valid carries a machine-checkable proof, and every claim names
which check it passed. Detail: [evidence family](docs/plan/families/evidence/README.md),
[Lean](docs/math-department/14-lean-lang.md),
[proof-gap matrix](docs/plan/generated/proof-gap-matrix.md).

1. **EVD-1 Re-measure QF_BV evidence on head** (last: 93/130 certified,
   2026-08-17) and split the bare-UNSAT rows by route provenance; re-check
   whether the two QF_NIA `IntPow2` proof-production errors recorded in August
   still reproduce. *Exit:* a fresh evidence-mode ledger entry; zero production
   errors; certified, text-rechecked, arena-checked and bare counts kept apart.
2. **EVD-2 Delete the SOS reconstruction fallback.** ADR-1673 relabelled it and left
   deletion open; `reconstruct_sos_certificate_wrapper_to_lean_module` is still
   in `axeyum-solver/src/reconstruct.rs`.
   *Exit:* the wrapper is gone and no reconstruction emits a statement-only shim.
3. **EVD-3 Lean residuals.** ℤ and an LRAT route for `by axeyum` (ADR-1666 is
   ℕ only); the 50 `Type`-valued theorems and 34 blocked declarations
   (ADR-1661); the unfinished 1,077-command audit (107 excluded). *Exit:*
   each closes with its own run and regenerated Lean matrices
   (`gen-lean-compatibility.py --check`, `gen-lean-complete-parity.py --check`).
4. **EVD-4 Propositional SAT entry.** RAT in the backward elaborator, the last
   piece after ADR-1722. *Exit:* RAT proofs elaborate to LRAT checked by
   `check_lrat`.

### CON — Consumers

Real users drive the product surface: the Python bindings, cindergraph (C
source graphs) and Glaurung (binary analysis) consume Axeyum; the SMT-LIB front
door serves everyone else. Foreign repositories are pushed only by the user.

1. **CON-1 Glaurung's default-backend decision.** Its ADR-0272 timing
   campaign was inconclusive; re-register it with a work-bounded budget.
   *Exit:* a registered campaign result that decides the default.
2. **CON-2 The defects pipeline over a real C library** (cindergraph → QF_BV
   → `axeyum_cli` → sanitizer replay; `python/examples/cindergraph_defects/`).
   *Exit:* findings on an unmodified upstream library, each replayed.
3. **CON-3 cindergraph's `for (;;)` empty-body policy.** Needs a Joern run.
   *Exit:* the policy pinned by a test against recorded Joern output.
4. **CON-4 SMT-LIB session semantics.** ADR-0342 is still `proposed`:
   scoped declarations under `push`/`pop`, reset epochs, atomic continued
   errors; then `define-fun-rec`, full `(reset)`, parametric `declare-sort`.
   *Exit:* accepted ADR; textual fixtures compare ordered outputs; a malformed
   command cannot partially mutate session state.

### ENG — Engineering hygiene

Gates that cannot fail, stale labels and abandoned state are how false claims
ship. Detail: [architecture review](docs/research/11-design-review/2026-08-27-architecture-review.md),
[gate divergence](docs/refactor-2026-08/gate-divergence-2026-08-14.md).

1. **ENG-1 Red gates.** On `a38d5f5da`, 25 `check.sh` steps fail when run
   alone, including `check-parity-freshness.py` (exit 2: the `PARITY.md:1972`
   "Budget curve" header), `shape-duplicates`, `proposition-duplication`,
   `merge-hygiene`, `carcara-gate` and `kernel-stack-envelope`; 79 more failed
   only in a parallel sweep and are unconfirmed. The consolidation fixed three
   (`plan-authority`, `example-inventory-count`, its controls). List and method:
   [gate sweep 2026-10-05](docs/plan/gate-sweep-2026-10-05.md); the `just`-only
   `check-parity-docs.py` adds 104 errors (92 of them undocumented examples). *Exit:* every step
   exits 0 alone on main (or is removed by an ADR), the unconfirmed 79 are
   classified, and each repaired guard has a control that kills exactly one test.
2. **ENG-2 Worktrees and branches.** `git worktree list` showed 201 entries on
   2026-10-05 before this consolidation (198 under `.claude/worktrees/`); 14 branches are unmerged into `main` (13 dated
   2026-08-22…31, one 2026-09-01). *Exit:* a read-only inventory classifies
   each (dirty/merged/unmerged/target size); unmerged work is merged or
   recorded abandoned; then exact-target removal.
3. **ENG-3 ADR status sweep.** 81 of 1,003 ADRs read `proposed` (counted 2026-10-05 from each file's first status line), including
   shipped decisions (ADR-2121, ADR-2126, ADR-2142). *Exit:* every decision on
   `main` reads `accepted`; every OFF lever reads `proposed` or `deferred` with
   its A/B.
4. **ENG-4 Split `creal.rs`.** It fuses name registry, field struct, build
   order and dispatch (441 fields at the review; 11,595 lines on 2026-10-05, after a partial split — topological order and the generated `STEPS` table landed, ADR-1512/1530). *Exit:* the review's split
   lands with prelude projection byte-identical and the kernel suites green.

## Families and divisions

The per-division source of truth for **state, cause, lever and exit criterion**
is [`docs/plan/families/`](docs/plan/families/README.md); measurements live in
the [ledger](bench-results/PARITY.md). This table is the index.

| Family | On the board | State, 2026-10-05 |
|---|---|---|
| [SMT, quantifier-free](docs/plan/families/smt-quantifier-free/README.md) | 15 divisions | QF_UF closed at 200/200; every other gap has a named cause except QF_RDL's last 2 (not re-censused since S1). The family tree has no files yet for QF_DT, QF_S and QF_UFLRA, and still lists QF_FP and QF_UFLRA as "not entered" although both have ledger rows (SOL-5). |
| [SMT, quantified](docs/plan/families/smt-quantified/README.md) | UF (90/93) | cause measured ([uf.md](docs/plan/families/smt-quantified/uf.md)); nested-binder activation measured and OFF (ADR-2149, proposed). UFNIA, UFLIA, AUFDTLIRA are scored on A13 lists, not the board. |
| [Certificate chain](docs/plan/families/evidence/README.md) | none, by construction | a division can reach parity with empty certificates and no board row shows it — hence EVD. |
| [Propositional SAT](docs/plan/families/sat/README.md) | not entered | CNF entry point and binary DRAT landed (ADR-1722); RAT in the backward elaborator is the piece left. |
| [SMT-COMP other tracks](docs/plan/families/smt-comp-tracks/README.md) | not entered | model validation is the cheap entry. |
| [Hardware model checking](docs/plan/families/model-checking/README.md) | not entered | best architectural fit (AIGER in, AIG certificate out); unscoped. |
| [Boolean optimization / counting](docs/plan/families/boolean-optimization/README.md) | not entered | no input formats. |

Two standing cautions. **Our reference is not the frontier** in several
divisions — OpenSMT, Yices2 and SMTInterpol lead some logics we score against
cvc5, so "parity" means parity with the named reference
([survey](docs/research/02-ecosystems/competition-landscape-2026-09/README.md)).
And **a division without an established cause gets a census, not a slice.**

## Workstream state

All tracks except ENG are `PAUSED` since `a38d5f5da` (2026-09-17) with nothing in flight;
the state column is what a resuming lane inherits.

| Track | State | Boundary |
|---|---|---|
| SOL — solver parity | `PAUSED`; A13 queue closed 2026-09-17 (ADR-2147 and ADR-2148 shipped, ADR-2134 and ADR-2149 OFF) | Every measured number is on an old frame; SOL-1 re-measure gates any new scoring. |
| LIB — library / flywheel | `PAUSED`; L0–L4 phases done through S6, C3, G5, D5 (2026-08-30/31) | The loop has closed by hand, never automatically (LIB-1); statement families not started (LIB-2). |
| EVD — evidence and Lean | `PAUSED`; Lean chair's Next Ten all ticked; BatSat removed (ADR-1910) | QF_BV evidence last measured 2026-08-17; SOS fallback still present. |
| CON — consumers | `PAUSED`; the 2026-09-16 improvement lists closed for Axeyum (16/16) | Glaurung's default-backend decision is open (CON-1); cindergraph and Glaurung are pushed by the user only. |
| ENG — hygiene | `TODO`; planning consolidated 2026-10-05 (lanes archived, size gate fixed) | 25 gates red when run alone on `a38d5f5da` (ENG-1); 198 agent worktrees and 14 unmerged branches (ENG-2). |

Public documentation is guarded rather than tracked: all 261 Cargo examples and
the consumer 48-case aggregate are checked by `scripts/check-parity-docs.py`
and `scripts/gen-example-inventory.py`.

## Resume protocol

1. Read this file first. Do not reconstruct priority from dated notes, archived
   lane files, branch names, or worktree age.
2. Verify live state (`git status --short --branch`, `git fetch origin`,
   `git rev-parse HEAD origin/main`, `git worktree list`). Re-derive any
   baseline you will score against; the boards quoted in Status are snapshots.
3. Pick the first unblocked item of the relevant track in **Next Actions**
   (P0 work preempts). Read its linked detail and the
   [foundational DAG](docs/research/08-planning/foundational-dag.md) before
   editing.
4. Open a lane file `docs/plan/status/<lane>.md` naming the item ID (e.g.
   `SOL-2`), with a `lane-status` block and landed rows
   ([format](docs/plan/status/README.md)). Work in an isolated worktree; one
   writer per branch.
5. Iterate on the narrowest relevant tests; run the aggregate gate once on the
   finished branch and confirm nonzero test counts. Commit with
   `scripts/lane-commit.sh`; merge and push per
   [multi-agent-operations](docs/contributor-guide/multi-agent-operations.md).
6. When the item meets its exit criterion (or is refuted), mark the lane `DONE`,
   **move the file to `docs/plan/archive/lanes/`**, update the item's line in
   the track here if its state changed, and run `python3 scripts/gen-plan.py`.
   Keep at most ~25 active lane files.

## Planning rules

- **One mutable tracker.** `PLAN.md`, generated from `docs/plan/global/` and
  active lane files. `STATUS.md` is a pointer; no root `TODO.md`; no other
  document may claim project-wide priority.
- **Dated notes are evidence, not queue.** A note under `docs/plan/` (stock-takes,
  gap logs, "what to build", improvement lists, roadmaps) records what was
  measured and proposed on its date. Anything still open from it is either an
  item here or not scheduled.
- **Labels.** Items are `SOL-n`, `LIB-n`, `EVD-n`, `CON-n`, `ENG-n`. Older
  labels (A1–A13, L0–L4, S1–S12, C/D/G phases, MOS-, W-, chair "Next Ten") are
  historical; resolve them through [`docs/plan/CATALOG.md`](docs/plan/CATALOG.md) and the archive.
- **Lane lifecycle.** A lane file exists only while its item is active. On
  `DONE` it moves to `docs/plan/archive/lanes/`; at most ~25 are active.
- **Evidence outranks prose.** Benchmark TSV/JSON, generated matrices, test
  output, Git objects and remote refs decide status; correct prose that disagrees.
- **Wrong verdicts preempt everything (P0):** a wrong sat/unsat, a crash, data
  loss, or a gate that cannot fail is reproduced, root-caused, regressed and
  repaired before any breadth or performance item.
- **No false green.** A focused pass is not a full gate; a running job is not a
  pass; a local commit is not integration; a pinned-list gain alone ships nothing
  (the ship criterion is 0 stable losses, 0 flips, ≥ 1 stable gain on pinned
  and held-out).
- **No journal growth.** Global sections carry state, order and exits; detail
  goes in a dated note or artifact. `scripts/check-plan-authority.py` caps
  `global/` at 32,000 bytes and each lane file at 3,000.
- **Decisions require ADRs** for public operators, rewrites, encodings,
  backends, evidence artifacts, logic fragments, and priority-changing
  architecture.
- **Determinism and replay are promises:** stable order, explicit seeds and
  limits, original-term SAT replay, independent UNSAT checking.
- **Graph rank is advisory.** Degree, centrality and cost estimates never bypass
  fact-frontier legality, held-out isolation, or the theorem-credit contract.
- **Proof data does not leak into autonomous discovery:** proof/value edges may
  sequence work but are excluded from producer inputs and autonomous credit.

## Durable detail map

- **History:** [`docs/plan/CATALOG.md`](docs/plan/CATALOG.md) (every dated plan note, its date, what
  superseded it); [`docs/plan/archive/`](docs/plan/archive/README.md) (lane files
  under `lanes/`, the replaced global sections under `global-2026-09-17/`).
- **Measurements:** [`PARITY.md`](bench-results/PARITY.md) (read the latest
  entry per division by solver commit), [`SCOREBOARD.md`](bench-results/SCOREBOARD.md),
  [families](docs/plan/families/README.md),
  [proof-gap matrix](docs/plan/generated/proof-gap-matrix.md),
  [capability matrix](docs/research/08-planning/capability-matrix.md).
- **Foundations:** [roadmap](docs/research/08-planning/roadmap.md),
  [foundational DAG](docs/research/08-planning/foundational-dag.md),
  [research questions](docs/research/08-planning/research-questions.md),
  [ADR index](docs/research/09-decisions/README.md),
  [2026-08-27 architecture review](docs/research/11-design-review/2026-08-27-architecture-review.md).
- **Mathematics and Lean:** [math department](docs/math-department/README.md)
  (chairs, [CAS](docs/math-department/13-computer-algebra.md),
  [Lean](docs/math-department/14-lean-lang.md)); fact ledger `artifacts/facts/`
  (`scripts/validate-facts.py`).
- **Strategy, frozen history:** `docs/refactor-2026-08/`,
  `docs/mathematics-2026-08/`, [`docs/formalized-math-2026-08/`](docs/formalized-math-2026-08/05-throughput.md)
  — read for reasoning, not for queue.
- **Working practice:** [contributor guide](docs/contributor-guide/README.md),
  [multi-agent operations](docs/contributor-guide/multi-agent-operations.md),
  public summary [`PROJECT-STATE.md`](docs/PROJECT-STATE.md).

## Consolidation record

### 2026-10-05

`PLAN.md` had grown to 75,717 lines and its global sections were three to seven
weeks stale. The 770 lane files moved to `docs/plan/archive/lanes/`; the replaced
sections are kept verbatim in `docs/plan/archive/global-2026-09-17/`; A1–A13
and L0–L4 became five tracks. Stale claims corrected, each checked against the
tree at `a38d5f5da`:

- The header said "last consolidated 2026-08-13" and cited A5-era SHAs.
- Status and Workstream quoted 2026-08-21 and 2026-09-05 parity numbers; every
  division has a 2026-09-11 ledger entry, and the 09-17 board is newer still.
- A13 read `PAUSED` with items 1–4 open; all four closed on 2026-09-17
  (`f7cd4195f`, `aa4ea0b6b`, `aab5d2db7`, `4d7c61ad5`). Its item 5 said the
  frame was 313 commits behind; it is now 425.
- A12 asked for a `CdclT` ADR and BatSat retirement; ADR-1908 and ADR-1910 are
  both accepted, and BatSat is out of `Cargo.lock`. Only phase B4 is left.
- L0–L4 read `TODO`; the phase lane files report S0–S6, C0–C3, G0–G5, D0–D5
  done on 2026-08-30/31. Only D6, C4 and C5 remain.
- A9 listed four open Lean items; `14-lean-lang.md` ticks all ten.
- Families said QF_RDL had "fourteen" unexplained files; the ledger gap is 2.
- The math chair's "Next Five" landed on 2026-09-06 and was never ticked.

### 2026-08-05

Removed two conflicting append-only root journals and one subsidiary live
tracker, made this file the only project-level authority, and corrected five
stale claims (CAS wave 24, an August-1 resume block, seven-vs-eleven divisions,
T3.5 ordering, PLAN-vs-STATUS authority). Detail is in Git history.
