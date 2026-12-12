# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**WIP, 2026-12-11.** Full migration across all27 provider roles remains active;
no coverage percentage, deployment or completion claim.
Active worktree: wasm-source-functions-2026-12-11.
Source signatures, declaration-aware Apply nodes, supplied scalar interpretations
and solver function-model projection now feed admitted original query replay.
Native aliases share one binding; duplicate aliases/signature conflicts reject.
Applications need both supplied interpretations and complete arguments; nullary
applications are not implicitly closed. Dropped original assertions remain checked.
Defaults, keys/results and borrowed scalar formatting share numeric admission;
model counts/precision are cumulative. Public scalar-default copy is admitted.
Native binding279/scalar9/all-target Clippy PASS. Full-value wide Int/root
projection/replay tests PASS. Retained binary population/source audit PASS. Tuple Clippy refusal and one missed test destructure were corrected;
failed logs retained. Initial portable28886 PASS on a changing source frame; final-source runner81920
now rebuilds owned binding outputs. Current source runtime remains pending.
Prepared104 shared assertions (expected22228 total) are syntax checked, not run.
Signature guard control kills exactly1/9 tests; independent audit PASS.
Frozen algebraic-model-wire product267e7a21e: native269/scalar8/Clippy PASS;
actual debug/release WASM builds and target Clippy PASS. Each profile22124 Node,
22124 Chromium and430UI PASS. Independent source/artifact/log audits PASS;
measured release package restored after debug UI and independently checked.
Those runtime results predate current source-function changes. Nothing deployed.
Boundary precision control kills exactly1/8 tests with exact edit/log/population
audit PASS; constructor row-typing control kills exactly1/7. Further source-function controls remain pending. Limits are logical allowances, not hard heap/time caps;
finite tests are not universal soundness proofs or kernel theorem admission.
Frozen aac broad frame:2011 full release solver tests/workspace build PASS;
kernel809272 remains live. This older frame does not validate current changes.
Workspace/frontdoor/frontier/repaired-predicate/ledger gates remain incomplete;
main2bc aggregate failed ledger replay.
Next: final-source function gates/runtime, remaining sorts and aggregate
congruence, rewrites/lowering, kernel APIs, CAS parity, consumers/search,
current-source broad gates and integration.
[Evidence and next contracts](../notes/wasm-topdown.md).
