# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**Top-down WASM implementation (`WIP`, 2026-12-11; user-directed).**
Implement all relevant Axeyum functionality in axeyum-wasm from workflows down.
All27 providers have roles; operation reachability and full family coverage are
incomplete. CAS57 top-level entries remain a partial catalog, not a percentage.
Primary2bc4c6be3 complete package independently PASS both profiles8715 Node,
8715 Chromium,372UI; all four generated files and declarations reconcile.
Search clock repair integrated, eight target libraries compile and152 native
search tests PASS. No public search API. Actual primary just check is running;
older timeout failure stays unresolved until an actual terminal gate result.
Typed Bool/BitVec owned DAGs implement construction, native inspection and
closed evaluation with exact binary values, local references and preflight
byte/node/width/depth/cumulative limits.83a native230 and target Clippy PASS;
actual both profiles8715+3464 Node/Chromium and372UI PASS. Six admission-guard
deletions each killed1; independent raw log/binary reconciliation PASS.
UI d893 independently PASS both profiles12179 Node/Chromium and388UI on exact
compiled83a bytes, including stale disabled-timeout input. No timeout defect:
the existing JSON-mode whitelist already handles it. This is a code/artifact
bridge, not a fresh Cargo build or deployment.
Native remainder availability defect CONFIRMED red104pass/1fail. Correction01e3
native105/0/0 and native/target Clippy PASS; scratch full105 baseline and104/1
guard mutant independently reconcile. Original control recorder exit1 retained
(tuple/list observer mismatch after the actual kill); no test guard relaxed.
This checkpoint imports verified UI sources and native correction together.
Native source frame exactly matches green9b829a4c. Prototype bundles omit the
new native correction; fresh joint binding/runtime gates remain required.
Isolated integer extension adds decimal literals/variables and checked native
arithmetic/comparison with preflight growth accounting; four tests written,
not yet run. Symbolic domains stay unrestricted; no assignment is evaluated.
Integer/BV crossing adds exact modular native dispatch, two typed wire nodes,
three binding tests and717 independent runtime checks; all remain unvalidated.
Isolated red106-test snapshot waits for an8G slot; no defect yet confirmed.
Next: validate regression, integer extension and joint source; extend query/planning/
lowering, CAS and domain consumers. Final relevant workspace/solver/aggregate
gates and operation-level relevance/coverage audit remain required.
[Inventory, evidence and next steps](../notes/wasm-topdown.md).
