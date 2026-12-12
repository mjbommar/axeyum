# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**WIP, 2026-12-11.** Full migration across all27 provider roles remains active.
Active worktree: wasm-fp-arithmetic-admission-2026-12-11, forked fromc217b08b8.
New shared ConstructionLimits policy for direct build/query sources preserves
existing defaults and admits explicit larger accounts within hard ceilings.
Source/binding preflight, assigned shapes and original replay share policy.
ADR5340 records the contract. Two tests added; native gate13565 running.
21 runtime policy assertions added (prospective29117 total); syntax PASS,
execution pending. Numeric/output/search/scope/traversal limits remain
independent. No arithmetic
operation or completed gate claim for this policy.
Frozen3b28 FP builder frame:290 native tests/all-target Clippy PASS; independent
compiled test population reconciliation PASS. Release29096 Node/29096 Chromium/
430 UI PASS; independent2447 product/25 runtime source, artifact/log/completed
build-phase/package audit PASS. Target Clippy PASS. Debug build78402 running.
Native width guard control kills exactly1 focused test; independent exact-edit/
log audit PASS. FP classification/sign/IEEE comparison reuse native<=128-bit
builders;128-node/32-depth reservations precede expansion. Comparison operands
validate owning formats then extract full bits; IEEE and theory Eq distinct.
Runtime finite checks cover32 encodings and1024 comparison pairs; no universal
soundness claim. All gates above predate the new ConstructionLimits policy.
Parent8d FP/RM signatures/conversions/variables/model replay:287 native tests/
Clippy PASS; both profiles22342 Node/22342 Chromium/430 UI and independent
source/artifact/log/package audit PASS; release package restored. Prior source
functions, wide/algebraic model evidence and earlier controls are in lane notes.
Logical accounts are not hard heap/time bounds. Constructed model roundtrips
are projection evidence, not search discovery or kernel admission. No push,
deployment, coverage-percentage or full parity claim.
Frozen aac frame:2011 full solver tests/workspace build PASS; kernel809272 still
live. Workspace/frontdoor/frontier/repaired-predicate/ledger gates incomplete;
main aggregate failed ledger replay. Old-frame gates do not validate new code.
Next: finish builder/debug audits and construction-policy gates/controls;
full arithmetic expansion/precision/depth bounds and replay; remaining sorts,
rewrites/lifting, kernel/CAS/consumers and final integration.
[Evidence](../notes/wasm-topdown.md).
