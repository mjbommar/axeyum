# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**WIP, 2026-12-11.** Full migration across all27 provider roles remains active;
no project percentage, deployment or completion claim.
Active worktree: wasm-algebraic-model-wire-2026-12-11. Next scalar-function
provider implemented: admitted numeric key lookup, independent real-root type
checks, encoded key/result storage admission and bounded evaluator wiring.
IR150unit/existing120integration/query10 and first four new tests PASS; updated
five-test function suite and Clippy PASS. Coefficient-exhaustion comparison case
added; final focused recheck pending. Checked construction and function wire
schema/projection remain pending. Aggregate/other domains explicitly decline.
Prior algebraic model code6d87fc9d5:
Algebraic model increment: exact descriptors, independent admitted import/
projection, dynamic numeric admission, full original-query replay and explicit
scalar/division positions. Native binding266 tests/all-target Clippy PASS;
population reconciled and retained. Initial265pass/1 stale fixture failure and
compile error are retained; each-kind fixture now actually exercises five kinds.
Actual release and debug wasm32 binding build/Clippy PASS. Both profiles:
22087 Node checks,22087 Chromium checks and430UI PASS. Release rerun artifact/
generated bindings are byte-identical after test-only corrections; transfer is
explicitly audited. Debug UI run restores the measured release package.
Three isolated polynomial degree/component precision/aggregate storage guards
each kill exactly one intended test among two genuine-value tests. Independent
source-mutation/population audit PASS. Combined algebraic-model audit PASS.
These are finite test/checker results and logical resource allowances, not a
universal soundness proof, hard heap/time guarantee or full migration claim.
Baseline admitted decimal/root work:150IRunit/120integration/10query/Clippy and
actual wasm32 query build/Clippy PASS. Query/pow2 guards PASS. Earlier native
binding261/262 and structured21736/430UI frames remain historical evidence.
Frozen aac broad frame:2011 full release solver tests PASS, workspace build PASS;
workspace kernel tests remain live. This older frame does not validate current
IR changes. Whole workspace/frontdoor/frontier/repaired predicate/ledger gates
remain incomplete; main2bc aggregate failed ledger replay.
Next: finish function construction/model wire and its native/target/runtime
gates; current-source broad gates and integration remain required.
Remaining scope includes all other sorts, aggregate/function congruence, full
model/evidence, rewrites/lowering, kernel APIs, CAS parity and consumers/search.
No executed wrong-verdict/invalid-certificate claim; no kernel theorem admitted.
[Evidence and next contracts](../notes/wasm-topdown.md).
