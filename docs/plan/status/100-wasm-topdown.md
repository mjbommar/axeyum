# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**WIP, 2026-12-11.** Full migration across all27 provider roles remains active;
no coverage percentage, deployment or completion claim.
Active worktree: wasm-source-functions-2026-12-11. New native FP/rounding scalar
provider and owning-sort scalar copy reuse native canonicalization/admission;
native IR/query301/all-target Clippy PASS after owning-sort evaluator extension.
Provider wasm32 build/Clippy and isolated format control PASS (exactly1/13 dies).
Evaluator now admits FP/RM terms and symbols, charges canonical copies, and
checks function interpretations against owning declarations. Evaluator wasm32 build/Clippy PASS. FP/RM function signatures and
BV-backed interpretations/projection now exposed;283 binding tests PASS,
Clippy and binding wasm32 gates running. Direct FP/RM nodes remain next.
Prior browser validation below predates these IR changes.
Prior direct IR Build supports typed function declarations/applications;
query signatures, supplied interpretations and solver function-model projection
feed admitted original query replay. Aliases share one binding; duplicate aliases
and signature conflicts reject. Nullary applications need interpretations;
dropped original assertions remain checked. Defaults/rows/output formatting
share numeric allowances. New FP path retains Real's exact-root comparison;
legacy APIs/Eq/Hash unchanged.
Prior native281/all-target Clippy PASS. Actual debug/release WASM builds and
target Clippy PASS. Each profile22333 Node/22333 Chromium and430 fresh UI PASS.
Release package restored after debug UI. Independent281 native population and
both-profile source/artifact/log/package audits PASS. IR/query294 checks passed
before current FP provider work. Runtime cases include source functions, native
integer/Real/129-bit BV model export/reimport and direct construction in four
sorts. Nothing pushed/deployed; main remains2bc.
Earlier signature guard control kills exactly1/9; independent exact-edit/log/
population audit PASS. Ambiguous initial control cancelled, not validated.
Boundary precision/constructor row controls are separate older receipts. New
FP-provider controls and current source broad/runtime gates remain required.
Limits are logical accounts, not hard heap/time guarantees; finite tests are
not universal soundness proofs or kernel theorem admission. Failures retained.
Frozen aac frame:2011 full solver tests/workspace build PASS; kernel809272 still
live, last observed advancing rat geometry. This old frame does not validate
current IR changes. Workspace/frontdoor/frontier/repaired-predicate/ledger gates
remain incomplete; main aggregate failed ledger replay.
Next: FP/rounding wire/evaluator/models; remaining sorts/aggregate congruence,
rewrites/lowering, kernel APIs, CAS parity, consumers/search and integration.
[Evidence and next contracts](../notes/wasm-topdown.md).
