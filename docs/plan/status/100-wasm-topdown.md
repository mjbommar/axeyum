# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**Top-down WASM implementation (`WIP`, 2026-12-11; user-directed).**
Objective: carefully and comprehensively implement all relevant Axeyum
functionality in axeyum-wasm, from consumer workflows down to native providers.
The workflow map assigns roles to all27 packages; native operation reachability
and complete family coverage remain incomplete. Dependency selection is not
exposure. Integrated CAS has57 top-level entries with nested operations.
Primary2bc4c6be3 complete generated package independently PASS in debug/release:
Node8715, Chromium8715, playground372 per profile,14stages0. All12 free bindings
and CnfSession occur in JavaScript and declarations; installed release bytes
match. No TypeScript compiler or deployment claim. Postmerge hygiene PASS.
Search portable-clock repair integrated: actual eight-library wasm32 check,
native release all-target Clippy and152 tests PASS. No public search API yet.
Actual primary aggregate controller is warming authentic prerequisites; the
older aggregate failure remains unresolved until actual new gate completion.
Isolated ADR-5200/ir_json adds owned Bool/BitVec DAG construction, inspection
and closed evaluation with preflight byte/node/width/depth/cumulative admission.
Ec1c44f24 native and target Clippy PASS; five focused and all230 binding tests
PASS, with listed/executed populations equal. No actual typed-IR WASM run yet.
Review found the concat test used identical operands; current test-only correction
uses unequal operands and distinct conditional branches. Production bytes stay
unchanged; fresh validation is pending. Two unstarted runtime/control waiters
were retired and preserved, not counted as pass/failure evidence. Independent
runtime v2 has3464 expected checks, including BigInt and byte-hash comparisons.
Next: validate corrected typed-term source, admission controls, actual both-profile
Node/browser/UI and complete declarations; wire typed terms through worker/UI;
then query/planning/lowering and remaining sorts/CAS/domain-consumer workflows.
Final relevant workspace and genuine aggregate gates remain required.
[Inventory, evidence and next steps](../notes/wasm-topdown.md).
