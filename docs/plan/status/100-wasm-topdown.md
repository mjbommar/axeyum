# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**Top-down WASM implementation (`WIP`, 2026-12-11; user-directed).**
Objective: carefully and comprehensively implement all relevant Axeyum
functionality in axeyum-wasm, working from user workflows down to providers.
Cargo metadata establishes 27 workspace packages; the current wasm32 normal
dependency graph selects 16. Selection is not API exposure or full feature
coverage. No unselected package is deemed irrelevant solely from that graph.
Current binding source declares 12 exported functions and 1 class. The imported CAS
catalog has 57 top-level entries with nested domain operations. Existing solver,
session, optimization, CNF, evidence/Lean/geometry replay and CAS entry points
are the baseline, not a claim that every native operation is exposed.
Local generated JavaScript and TypeScript disagree on CnfSession and two CNF
functions; regenerate and validate the complete package after lane 96 integration.
The isolated search clock repair passed actual wasm32 compilation of eight
libraries selected together, including axeyum-wasm. Native release all-target
Clippy passed and all152 search library tests passed; test listings and executed
populations agree. These are compilation/native regression results, not new
public search APIs or browser execution. The original four E0308 failures remain
retained. Native timing keeps std::time::Instant; wasm32 uses web_time::Instant.
Primary2bc4c6be3 debug build/Clippy/Node8715 PASS; browser/UI/release pending.
Actual aggregate controller waits for package completion; prior failure retained.
Isolated ADR-5200/ir_json implementation adds request-owned Bool/BitVec DAG
construction, inspection and closed evaluation with bounded admission; unvalidated.
Next: validate typed-term slice; finish current integration/package gates; map
construct/import, transform/plan, solve/optimize, model inspection, evidence,
CAS and domain-consumer workflows to native capability families; implement
missing relevant routes in dependency order with exact values, shared admission,
source binding and explicit assurance. ADRs precede new public contracts.
A first workflow/provider map now assigns roles to all27 packages; native
operation-level reachability and admission review remain incomplete. The next
foundation is typed IR construction/import, inspection and evaluation, followed
by query/planning/lowering and domain consumers.
[Inventory, evidence and next steps](../notes/wasm-topdown.md).
