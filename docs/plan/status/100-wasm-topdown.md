# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**WIP, 2026-12-11.** Full migration across all27 provider roles remains active;
no project percentage, deployment or completion claim.
Active worktree: wasm-algebraic-model-wire-2026-12-11, from219b0a769.
Structured query now implements algebraic_real descriptors, admitted exact
import/projection, deferred algebraic arithmetic admission and original-query
replay with one allowance. Scalar literal/division positions are explicit;
no dummy constants stand in for roots. Four tests added and all-kind coverage
extended. Native binding lib/tests compilation PASS after fixing an omitted scalar
lookup flatten; first compile failure retained. Native all-target Clippy PASS;
Native binding suite:265passed/1failed, stale four-kind fixture versus five
advertised kinds. Four new algebraic tests PASS; full suite remains failed.
Failed binary/listing retained; fixture correction waits for frozen build.
Actual release wasm32 binding build/Clippy running
on hashed frozen Rust inputs.351 new genuine-root runtime checks added; syntax
PASS, execution pending. Negative controls/browser checks pending.
Baseline decimal input/output:150IRunit/120integration/10query tests and Clippy
PASS; independent native population audit PASS. Actual wasm32 query build/
Clippy PASS. Query/pow2 guard controls: three exactly-one-death reports PASS.
Previous frozen algebraic-wire source: request-entry budget compiles in native
bindings and Clippy PASS; full native binding262 tests PASS. Older e1a release
binding261 tests PASS. Those results do not validate this new wire code.
Earlier structured03704: both-profile21736 Node/Chromium checks/430UI PASS;
that package predates the arithmetic/wire changes. Historical failures retained.
Frozen aac broad frame:2011 full release solver tests PASS, workspace build PASS;
workspace kernel tests remain live. Whole workspace/frontdoor/frontier/repaired
predicate/ledger gates remain incomplete; main2bc aggregate failed ledger replay.
These are cumulative logical limits, not hard heap/time guarantees. Exact
algebraic descriptors are computed analysis; no kernel theorem is admitted.
Remaining: all other sorts, full model/evidence, aggregate/function congruence,
rewrites/lowering, kernel APIs, CAS parity, consumers/search, integration and
final-source native/package/browser gates. No wrong-verdict/invalid-cert claim.
[Evidence and next contracts](../notes/wasm-topdown.md).
