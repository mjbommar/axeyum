# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**WIP, 2026-12-11.** Full migration across all27 provider roles remains active;
no coverage percentage, deployment or completion claim.
Active worktree: wasm-source-functions-2026-12-11, parentdd52fd4e3.
Frozen algebraic-model-wire product267e7a21e retains measured release coverage.
Current function support: admitted Bool/BV/Int/Real table construction and lookup,
exact numeric keys, independent root checks and bounded evaluator wiring.
Query apply_function imports typed signatures/defaults/rows and evaluates with
one allowance through exact projection. Source function-model projection now feeds admitted original replay;
current native v3 gates35470 pending. Public admit_boundary shares numeric budget accounting.
Native full binding269/scalar-function8/all-target Clippy PASS; native269 test
population independently reconciled with a retained binary. Actual release
wasm32 binding build and target Clippy PASS. Fresh release22124 Node checks,
22124 Chromium checks and430UI PASS; independent source/artifact/log/local-
package audit PASS. Package is measured local release; nothing pushed/deployed.
Boundary precision control kills exactly1/8 tests; exact edit/log/population
audit PASS. Constructor row-typing control kills exactly1/7 tests. Original
private-method/stale-metadata compile failures retained. Frozen debug build/Clippy and22124 checks per runtime/430UI PASS;
release package restoration independently audited. Earlier algebraic-model debug22087
checks per runtime/430UI predate these function changes and do not validate them.
Limits are cumulative logical allowances, not hard heap/time guarantees;
finite tests are not universal soundness proofs or kernel theorem admission.
Frozen aac broad frame:2011 full release solver tests and workspace build PASS;
workspace kernel809272 remains live. This old frame does not validate current
IR changes. Whole workspace/frontdoor/frontier/repaired-predicate/ledger gates
remain incomplete; main2bc aggregate failed ledger replay.
Source signature declarations now use native identity/conflict checks and enter
source digests. Apply nodes now use native type/arity checks and dynamic
replay admission; missing interpretations yield unknown. Supplied function bindings now track native aliases and complete dependencies;
Prior source275 tests/Clippy PASS; native default/projection changes
are under v3 native35470, not yet validated. Frozen debug runtime passed.
Next: validate complete function model replay and final-source WASM/runtime;
remaining sorts/aggregate congruence, rewrites/lowering, kernel APIs, CAS parity,
consumers/search, final-source broad gates and integration. No observed wrong-
verdict or invalid-certificate claim.
[Evidence and next contracts](../notes/wasm-topdown.md).
