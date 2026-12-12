# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**WIP, 2026-12-11.** Full migration across all27 provider roles remains active;
no coverage percentage, deployment or completion claim.
Active worktree: wasm-algebraic-model-wire-2026-12-11; code39134e0f8.
Current scalar-function provider: admitted Bool/BV/Int/Real lookup, exact numeric
keys, independent root typing, encoded storage/result-copy admission and bounded
evaluator wiring. Native IR150unit/existing120integration/query10 PASS; five
function integration tests/native Clippy PASS. Actual wasm32 IR/query release
build/Clippy PASS. Comparison-error suppression kills exactly one of five tests;
independent source/log/population audit PASS. Checked table construction now validates all rows and normalizes numeric
aliases/defaults; IR/query287 tests+5doctests, native/target Clippy and wasm32
release build PASS. One isolated row-typing control kills exactly one of seven
tests. New apply_function wire imports typed tables and evaluates under one
allowance; native2185 failed private budget access; public admit_boundary added.
Native focused3/full binding269/scalar-function8 PASS. All-target native Clippy PASS; native269 population independently
reconciled with retained binary. Corrected wasm32 build50693 live. Old wasm32 build17145 failed stale metadata. Shared runtime
cases add37 assertions (expected22124 total); syntax checked, not run. Source-level declarations
and solver function-model projection remain next. Other domains explicitly decline.
This IR increment has not yet received full binding/package/browser gates.
Prior algebraic-model code6d87: native binding266/Clippy PASS; actual debug and
release wasm32 binding builds/Clippy PASS. Each profile:22087 Node checks,
22087 Chromium checks and430UI PASS. Release artifact/bindings are byte-identical
after test-only corrections; evidence transfer audited. Debug UI restores the
measured release package. Three isolated model-resource guards each kill one
intended test among two; combined independent audit PASS. Initial compile and
stale-fixture failures retained. These metrics predate the current IR increment.
All limits are cumulative logical allowances, not hard heap/time guarantees;
finite tests are not a universal soundness proof or kernel theorem admission.
Frozen aac broad frame:2011 full release solver tests and workspace build PASS;
workspace kernel process809272 remains live. This older frame does not validate
current IR changes. Whole workspace/frontdoor/frontier/repaired-predicate/ledger
gates remain incomplete; main2bc aggregate failed ledger replay.
Remaining: full typed model/evidence and all other sorts, aggregate/function
congruence, rewrites/lowering, kernel APIs, CAS parity, consumers/search,
current-source broad gates and integration. No observed wrong-verdict or
invalid-certificate claim.
[Evidence and next contracts](../notes/wasm-topdown.md).
