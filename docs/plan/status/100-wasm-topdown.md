# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**WIP, 2026-12-11.** Full migration across all27 provider roles remains active;
no coverage percentage, deployment or completion claim.
Active worktree: wasm-source-functions-2026-12-11. New direct IR Build accepts
function declarations/typed applications; native281/all-target Clippy PASS.
Both-profile WASM build/Clippy PASS. Direct-build release22333 checks per
Node/Chromium and430UI PASS. Debug22333 per Node/Chromium and430 fresh UI PASS;
release restored. Native281 population and combined source/artifact audit PASS.
Prior product16d46f59d has the validated query workflow below.
Source signatures, declaration-aware Apply nodes, supplied scalar interpretations
and solver function-model projection feed admitted original query replay.
Aliases share one binding; duplicate aliases/signature conflicts reject.
Applications require supplied interpretations and complete arguments, including
nullary calls. Dropped original assertions remain checked. Defaults, rows,
borrowed scalar formatting and output copies consume one numeric allowance.
Native binding279/scalar-function9/all-target Clippy PASS; retained native279
binary population/source audit PASS. Current IR/query289 tests+5doctests PASS.
Fresh final-source release WASM build and target Clippy PASS. Actual release
22291 Node/22291 Chromium PASS, including167 source-function assertions and native
integer/Real/129-bit BV model export/reimport across three policies. Initial
source runtime22228 and430UI PASS. UI430 transfer to expanded matrix explicitly
audited through identical artifacts/package/UI sources; no UI rerun claimed.
Independent source/artifact/log/local-package audits and retained case snapshots
PASS. Current debug build/target Clippy and22291 checks per Node/Chromium plus
430 fresh UI PASS. Release package restoration and combined audit PASS.
Signature guard control kills exactly1/9 with independent exact-edit/log/
population audit PASS. Ambiguous initial control was cancelled, not validated.
Boundary precision and constructor row controls are earlier separate receipts.
Compile/Clippy corrections and failed logs retained. Limits are logical accounts,
not hard heap/time guarantees; finite tests are not universal soundness proofs
or kernel theorem admission. Nothing pushed/deployed; main remains2bc.
Frozen aac broad frame:2011 full solver tests/workspace build PASS; kernel809272
still live and advanced to rat geometry. This old frame does not validate current
IR changes. Workspace/frontdoor/frontier/repaired-predicate/ledger gates remain
incomplete; main aggregate failed ledger replay.
Next: broad integration; remaining sorts/aggregate
congruence, rewrites/lowering, kernel APIs, CAS parity, consumers/search.
[Evidence and next contracts](../notes/wasm-topdown.md).
