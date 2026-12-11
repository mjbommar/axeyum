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
An isolated wasm32 check of seven currently unselected runtime-consumer libraries
FAILED: search has 4 std::time::Instant versus web_time::Instant type errors at CNF
call boundaries. Failure retained. A shared target-specific search clock is now written, including
its certification timer; native and wasm32 validation remain pending. Then
repeat target checks and native search validation before exposing search APIs.
Next: finish current integration/package gates; repair search portability; map
construct/import, transform/plan, solve/optimize, model inspection, evidence,
CAS and domain-consumer workflows to native capability families; implement
missing relevant routes in dependency order with exact values, shared admission,
source binding and explicit assurance. ADRs precede new public contracts.
All remaining workflow mappings and relevance dispositions are pending review.
[Inventory, evidence and next steps](../notes/wasm-topdown.md).
