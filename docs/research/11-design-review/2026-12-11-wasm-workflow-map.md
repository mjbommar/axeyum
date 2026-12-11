# WASM workflows and provider boundaries

Source review: 2026-12-11, baseline `2bc4c6be3`. This is a capability map and
implementation order, not a coverage measurement or completion claim.
The initial [inventory](2026-12-11-wasm-topdown-inventory.json) preserves the
original dependency selection and observed gaps. The generated plan owns state.

## Work from the consumer down

| Workflow | Existing binding | Remaining capability review |
|---|---|---|
| Construct/import a problem | SMT-LIB text, CNF, structured CAS, Lean export | Typed arena/sort/term construction, DAG inspection, structured query construction; bounded input and stale-handle rules |
| Transform and inspect | CAS transforms; solver uses native preprocessing | Explicit rewrite manifests/reports, reconstruction trails, query plans, lowering maps and ground evaluation |
| Solve and optimize | SMT verdict/session, box/lex optimization, configurable solver, incremental CNF | Structured arena/query solving; enumerate native incremental and backend methods against actual bindings |
| Inspect results | Session model/value/core/proof responses; CNF model/evidence | Complete model/evidence projection, exact values, requested-source association, native unknown/decline preservation |
| Check or import evidence | CNF, geometry and Lean-export replay; source-bound CAS receipts | Native evidence-family mapping; kernel construction/inspection; producer receipts distinct from kernel-admitted declarations |
| Compute mathematics | 57 top-level CAS catalog entries, many nested operations | Audit every native module and operation family; matrix/field/group/etc. names alone do not establish full coverage |
| Verify and execute programs | SMT encodings can be supplied manually | Native verification AST/contracts/BMC, property workflows, EVM analysis and replay, machine decoders/state transitions/traces |
| Search and demonstrate | CNF session substrate | Search families/encodings/covers, deterministic bounded search, scenario construction/rendering/self-checks |
| Run as a browser product | Generated Node/web glue, worker/playground | Complete declarations/assets, cancellation boundaries, explicit admission, import/export and reproducible benchmark input/results |

## Workspace provider dispositions

Each package below has a role in the goal. A platform adapter can stay outside
the WASM dependency graph while its underlying useful workflows still require
review. These dispositions do not exclude any native capability by default.

| Provider | Native role and WASM disposition |
|---|---|
| axeyum-ir | Typed sorts, arena, terms, evaluation and budgets. Required reusable construction/inspection layer; solver linkage alone is insufficient. |
| axeyum-arith | Exact arithmetic and promoted values. Required through consumers and exact wire conversion; pool/cumulative growth admission must be explicit. |
| axeyum-aig | Circuit construction/inspection. Required where consumers construct circuits or inspect lowering; preserve structural semantics. |
| axeyum-bv | BV-to-AIG lowering and lift maps. Required lowering/replay workflow; cannot discard provenance. |
| axeyum-cnf | CNF construction, native CDCL, incremental solving and proof checking. Existing bindings are a baseline; reconcile native method families. |
| axeyum-fp | IEEE 754 term builders. Solver text support does not expose structured builders; follow typed IR boundary. |
| axeyum-strings | Native string semantics/lowering. Preserve totality and reconstruction; audit structured operations after IR. |
| axeyum-egraph | Congruence closure and explanations. Used internally; explicit inspection/manipulation requires a contract and bounds. |
| axeyum-query | Assertions, assumptions, scopes, cache keys and replay-aware planning. Required structured query/planning workflow. |
| axeyum-rewrite | Manifest, transformation reports and model reconstruction. Required explicit transformation workflow after typed IR. |
| axeyum-smtlib | Parser/writer and session commands. Existing text APIs cover useful solving; inspect read/write/AST needs separately. |
| axeyum-solver | Dispatch, incremental backends, models, optimization and evidence. Pure Rust required; native oracle libraries remain outside browser product. |
| axeyum-cas | Proof-carrying symbolic mathematics. Required across all relevant native families; complete family mapping pending. |
| axeyum-lean-kernel | Trust anchor, declaration checking and axiom-footprint inspection. Imported stream checking is not the full construction/inspection API. |
| axeyum-lean-import | Fail-closed export importer. Existing stream route; review supported import and diagnostic/inspection workflows. |
| axeyum-search | Search encodings, families, covers and certification. Relevant; compile portability repaired, public runtime/admission/filesystem review remains. |
| axeyum-verify | Runtime restricted Rust AST, contracts, bounded execution and witnesses. Relevant browser input is structured runtime data; compile-time Rust attribute expansion belongs to a host frontend. |
| axeyum-verify-macros | Host Rust compiler frontend. Do not link proc-macro execution into browser; preserve its runtime AST semantics through a separately admitted input contract. |
| axeyum-property | Symbolic values/properties, counterexamples and proof summaries. Relevant runtime workflow; external Lean/tool invocation needs a separate boundary. |
| axeyum-property-macros | Host derive frontend. Underlying property construction remains relevant; browser users should not need a Rust compiler. |
| axeyum-evm | Bounded symbolic bytecode analysis and concrete witness replay. Relevant; step count alone does not admit total path/formula/output growth. |
| axeyum-machine | A0/RV64/x64 words, memory, decoding, stepping and projections. Relevant deterministic execution/inspection; bound code, sparse memory, steps and retained traces. |
| axeyum-machine-evidence | Source-associated machine semantic reports and replay. Relevant; filesystem report loaders need in-memory adapters, independent of native command tooling. |
| axeyum-scenarios | Oracle-free problem catalog, rendering and self-checking. Relevant construction/examples, with bounded catalog and solve work. |
| axeyum-py | Python projection of core IR/solver/CAS/kernel/machine/producers. Do not embed CPython/PyO3; use its operation families as a parity checklist for native consumers. |
| axeyum-bench | Corpus runner, timing/results and native process/oracle orchestration. Browser corpus input/result workflows relevant; filesystem/process and oracle adapters stay host-specific. |
| axeyum-wasm | Exact admitted projection, runtime package and browser consumers. Must expose useful workflows, preserve assurance and validate actual generated outputs. |

## Contract and implementation order

First finish the integrated package and genuine final-source gates. Next define
the typed construction/import boundary: one ownership domain for arena IDs,
explicit sorts, backward references or checked handles, exact literals,
cumulative allocation/work/output admission, and native semantic validation.
Expose evaluation and inspection before query construction, transformations,
lowering or consumer frontends depend on that boundary. Native functions remain
the semantic authority; adapters must not invent a second evaluator.

For every public addition, record the native entry points, supported distinctions,
unsupported/unknown outcomes, source binding, replay/model lifting, resource
admission and verification evidence. Follow the foundational DAG and close new
public-contract decisions in ADRs. A completed compile probe, an operation name
or an ordinary successful example cannot substitute for those obligations.

Search compilation of eight libraries selected together and 152 native search
tests passed on the portable-clock source. This establishes neither new browser
APIs nor browser behavior. The primary package rebuild remains a separate run.
Full workflow coverage and a measured project-wide percentage are not established.
