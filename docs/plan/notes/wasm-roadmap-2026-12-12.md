# WASM handoff and remaining roadmap — 2026-12-12

Implementation is **paused at the user's request**. This handoff records the
completed work and the remaining full objective: carefully and comprehensively
implement all relevant Axeyum functionality in `axeyum-wasm`. Publication to
`main` does not mean that objective is complete or that a site was deployed.
The root Cargo manifest lists **27 workspace packages**. Two additional
non-fixture Rust packages are standalone: `axeyum-render` and
`cas-capability-corpus`. All relevant native capabilities remain in scope. No project-wide migration
percentage has been measured; linking a crate is not exposing every operation.

## Current source and verification frames

| Frame | What is established | What remains unverified |
|---|---|---|
| `d50c8f5f2` — latest implementation | Native compound equality follows owning sorts; exact Real and extensional array equality survive sequence/datatype construction. All **325 IR tests** across 13 nonempty binaries, IR all-target Clippy and the Rust1.88 WASM target check passed. | Final-source bindings, full solver/workspace, isolated controls and portable runtime checks were pending at handoff. |
| `d3cb28ac9` — typed flat arrays | Variables, constants, select/store, equality/ITE, exact model import/export, ordered overrides and original-query replay. **351 binding tests**, native all-target Clippy and Rust 1.88 WASM target check passed. Debug and release each passed **30,383 Node + 30,383 Chromium + 430 UI checks**. | Four boundary controls were still running; the first two guards had completed their baseline/build/mutant calls. This frame does not validate the later compound-equality repair. |
| `fa4bd4028` — admitted native arrays | All 36 scalar component-sort pairs; **316 IR tests**, 345 binding tests, Clippy/MSRV checks and **six isolated guards**, each building and killing exactly one test. The 24 control calls were independently audited. | Datatype, opaque and nested array components remain outside this admitted flat-array contract. |
| `8f7503831` — native array repair | Finite-domain extensional comparison, owning FP/RMode sorts and wide keys. Both portable profiles passed 30,154 Node/Chromium + 430 UI checks; seven native guard controls were independently audited. | These are historical source-qualified results, not final-source aggregate gates. |

The combined `d3cb28ac9` audit checked **2,501 selected product files**, 41 runtime
inputs, aggregate source hash, raw WASM and generated glue hashes, controller and
stage logs, exact populations, package contents and parser controls. Debug raw
SHA256: `486bc02e31f45ea06fae937cd6030ea355f89aa52b11fbac50cec020c3ac0799`.
Release raw SHA256: `ce5f971a56fb1bdbad99e7f94fab9a8aa8e2eacb055f4dde21f4a2455e36784f`.
The measured release package is local and ignored by Git; rebuilding generated
JS, WASM and both TypeScript declaration files remains part of publication and
runtime validation. No hosted deployment is claimed.

The compound repair began with **one passing scalar control and three failing
native congruence tests**. Equal algebraic Real representations compared unequal
inside sequences/datatypes; extensionally equal finite arrays compared unequal
inside datatype fields. The repaired suite covers owning FP NaN/signed-zero and
RMode semantics, recursive fields, malformed arities/constructors and admitted
numeric comparison quotas. **No wrong solver verdict was observed.** Datatype
admission and typed declaration/model formats are still separate work.

Durable audit summaries and selected logs are under
[the evidence bundle](../evidence/wasm-2026-12-12/README.md). Detailed prior
checkpoints remain in [the implementation notes](wasm-topdown.md). Historical
component lanes are archived, not live work assignments.

## Outstanding gates and resource findings

- Finish and inspect the final-source compatibility, binding, solver and isolated
  control jobs. A live job, queued job, empty log or exit-0 zero-test run is not a
  pass. The first typed-array control invocation selected the wrong package,
  ran zero tests and was correctly rejected; only the corrected run is eligible.
- Run actual debug/release Node, Chromium and UI checks on the compound repair
  and on the final integrated source, preserving exact source/artifact identity.
- The broader workspace run on `4a9697b89` exceeded **16 GiB**, then **24 GiB**,
  during kernel tests. An isolated last-printed L1 test passed under the same
  24 GiB cap (1 passed / 2,654 filtered). That does not clear the full failure.
  Per-test demand versus accumulated process state remains **unestablished**.
- Complete required workspace/full-feature solver/front-door/frontier, MSRV,
  fact replay and aggregate gates. Earlier fact replay and aggregate failures
  remain unresolved until an actual final-source replacement run succeeds.
- Keep search/computation receipts, native model replay, independent certificate
  checks and kernel-admitted proofs distinct. Finite regression populations do
  not establish exhaustive coverage, universal correctness or performance gains.

## Provider-by-provider scope

“Internal” means a provider participates in an exposed workflow. It does not
establish a standalone JS API or full native feature coverage. The table is a
capability review, not an operation-level coverage census.

| Rust crate | Current WASM relationship | Remaining work |
|---|---|---|
| `axeyum-ir` | Typed scalar DAGs, structural BV/FP operations, strings, flat sequences and flat arrays; native evaluation and inspection | Datatypes, opaque sorts, quantifiers, nested compounds and remaining typed distinctions |
| `axeyum-arith` | Exact arithmetic and promoted-value codecs behind consumers | Complete operation mapping; retain shared rational-pool and cumulative admission behavior |
| `axeyum-aig` | Internal circuits | Explicit circuit construction/inspection contracts |
| `axeyum-bv` | Internal lowering plus typed BV operations | Explicit lowering reports and model-lifting maps |
| `axeyum-cnf` | Direct/incremental CNF solving and evidence checking | Reconcile every native method family and resource population |
| `axeyum-fp` | SMT floating point and structured FP operations | Complete builder/operation distinction census |
| `axeyum-strings` | SMT string workflows and typed construction/concatenation/length | Remaining provider workflows and reconstruction contracts |
| `axeyum-egraph` | Internal congruence closure | Bounded manipulation, explanations and inspection |
| `axeyum-query` | Typed planning, replay, solving and SMT-LIB export | Remaining native query/planning and incremental workflows |
| `axeyum-rewrite` | Internal preprocessing | Explicit transformations, reports and reconstruction trails |
| `axeyum-smtlib` | Parse/solve/session/optimization/export workflows | Remaining AST, command and roundtrip capabilities |
| `axeyum-solver` | Pure Rust solving, models, sessions, optimization and evidence | Complete typed/native method coverage and final-source broad gates |
| `axeyum-cas` | Substantial structured CAS, including exact algebra, groups, roots, matrices, normal forms and homology | Operation-by-operation family mapping; remaining calculations and certificate routes |
| `axeyum-lean-kernel` | Trust checking reached through import/evidence workflows | General construction, declaration checking and axiom-footprint inspection |
| `axeyum-lean-import` | Fail-closed Lean-export stream checking | Remaining import diagnostics and inspection workflows |
| `axeyum-search` | Portability repair and CNF substrate | Public bounded search, covers, encodings and certification |
| `axeyum-verify` | No complete dedicated browser workflow established | Runtime AST/contracts, bounded execution and witnesses |
| `axeyum-verify-macros` | Host Rust frontend | Preserve equivalent runtime semantics through `verify`; no browser Rust compiler requirement |
| `axeyum-property` | No complete dedicated browser workflow established | Property construction, counterexamples and proof summaries |
| `axeyum-property-macros` | Host derive frontend | Preserve equivalent runtime property construction |
| `axeyum-evm` | No complete dedicated browser workflow established | Admitted bytecode/path analysis and witness replay |
| `axeyum-machine` | No complete dedicated browser workflow established | Decoding, execution, memory and trace inspection |
| `axeyum-machine-evidence` | No complete dedicated browser workflow established | In-memory evidence input, source association and replay |
| `axeyum-scenarios` | No complete catalog API established | Bounded construction, rendering and self-checking |
| `axeyum-py` | Separate Python adapter | Use native operation families as a parity checklist; CPython is a host adapter |
| `axeyum-bench` | Local runtime validation infrastructure | Browser corpus/result workflows; native process/oracle orchestration stays host-side |
| `axeyum-wasm` | Bindings, generated JS/TS, worker and playground | Complete relevant provider coverage, package coherence and final integration |
| `axeyum-render` (standalone `render/`) | Separate Doc-IR assembly and document emitters; not part of the workspace or validated WASM graph | Review in-memory document/renderer workflows for relevance and admission; no exposure claim |
| `cas-capability-corpus` (standalone measurement harness) | Host measurement code under `docs/plan/cas-smt-capability-2026-08-12/harness/`; not product code | Carry useful corpus/input/result workflows into the benchmark review; no public API claim |

The table's first27 rows are exactly the root workspace members,including the
two proc-macro crates. Earlier "29 workspace crates" wording was incorrect.
The two standalone packages and three verification fixture packages do not add
workspace members. Fixture packages remain test inputs,not separate public API
providers. This correction changes the inventory count,not the full objective.

## Resume order and exit criteria

Resume implementation only when the user resumes the full goal. Continue from
the complete objective, not from a smaller definition of success.

1. **WSM-1 — Close the current verification frames.** Inspect the recorded live
   jobs, complete isolated controls, independently audit them, and rerun the
   necessary final-source gates. Diagnose the workspace memory failure from
   measured process evidence. Exit: named gates have nonzero populations and
   authoritative outcomes; unresolved results are explicitly retained.
2. **WSM-2 — Finish typed construction and model coverage.** Add admitted native
   copying, equality, constructor/tester/selector and completion-witness paths
   before exposing datatypes; cover opaque sorts, quantifiers and nested
   compounds with owning arena metadata and bounded work. Include degenerate
   selector/default and partial-operator cases. Exit per route: source-owned
   formats, exact values, model replay, independent resource refusals and actual
   browser execution, without falling back to unbounded checking.
3. **WSM-3 — Transform, plan, lower and inspect.** Expose rewrite manifests,
   reports, reconstruction trails, e-graph explanations, AIG/CNF lowering and
   lift maps. Exit: semantics and replay/lifting precede each public transform;
   callers can inspect the source-associated result.
4. **WSM-4 — Complete evidence and trust-anchor workflows.** Map evidence families
   and kernel construction/inspection/import operations. Exit: each conclusion
   states its assurance, original inputs and reached axiom footprint; receipts
   are not labeled kernel proofs.
5. **WSM-5 — Complete the CAS family census and implementation.** Enumerate native
   public operations and supported distinctions, then close each relevant gap.
   Polynomial/root work must admit degree, coefficient populations/precision,
   cumulative arithmetic, copies/storage, refinements, dimensions and output
   before work. Preserve request-wide budgets and exact shared-pool conversions.
   Exit per family: independently checked conclusions are distinguished from
   sampled evidence, with source-bound revalidation and measured refusals.
6. **WSM-6 — Implement consumer workflows.** Verification/property ASTs, EVM,
   machine execution/evidence, search, scenarios and relevant rendering workflows need admitted in-memory
   inputs and replayable results. Use Python/macros/CLI surfaces as parity
   checklists. Exit: useful end-to-end browser workflows, not dependency linkage.
7. **WSM-7 — Final package and integration audit.** Regenerate coherent Node/web
   JS/WASM/TS, test cancellation/limits and UI flows, run broad final-source
   gates, and audit every explicit requirement across all 27 workspace crates and the separately reviewed standalone workflows. Exit: the
   complete requested functionality is verified; only then mark the goal done.
