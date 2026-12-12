# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**WIP, 2026-12-11.** Full migration across all27 provider roles remains active.
Active worktree: wasm-fp-builders-2026-12-11, forked from8d8823250.
Typed FP/RM signatures, conversions, source variables and owning-sort model
projection/replay landed locally in the parent. Native287 binding tests/Clippy
PASS; IR/query301 tests/Clippy and wasm32 provider checks PASS. Parent release
WASM build/target Clippy PASS after crate-only artifact clean. Earlier missing
linker object failure retained; cause unproven. Frozen parent release22342
Node/22342 Chromium/430 UI PASS; independent source/artifact/log/package audit
PASS. Debug22342 Node/22342 Chromium/430 UI PASS; both-profile independent
source/artifact/log/package audit PASS; release package restored. Isolated wire-width control
kills exactly the intended test (1/1); independent exact-edit/log audit PASS.
Current new implementation exposes native FP classification, abs/neg and IEEE
comparisons through axeyum-fp. Formats<=128 bits; conservative128-node/32-depth
reservation precedes each builder. Predicates Bool, sign results typed Float.
Tiny-format exhaustive classification, typed/mixed operands, original replay
and format-limit tests PASS.290 native binding tests and all-target Clippy
PASS; compiled test population independently reconciled. New runtime cases cover32 encodings and1024 comparison pairs; syntax PASS,
execution pending. Comparison operands validate then extract full native bits.
Frozen3b28 WASM release build still live. Native width guard control PASS:
exactly1 focused test dies; independent source/edit/log audit PASS.
Prior source functions support typed declarations/applications, supplied tables,
model export/reimport and admitted original replay under one numeric allowance.
Aliases share bindings; missing interpretations remain missing. Wide/algebraic
model roundtrips are projection evidence, not search-discovery evidence.
No deployment/push or coverage-percentage claim. Logical accounts are not hard
heap/time bounds; finite tests do not establish universal soundness or kernel
admission. Broader aggregate/frontend/provider and consumer parity remains open.
Frozen aac frame:2011 full solver tests/workspace build PASS; kernel809272 still
live. Workspace/frontdoor/frontier/repaired-predicate/ledger gates incomplete;
main aggregate failed ledger replay. Old-frame gates do not validate new code.
Next: finish both-profile audits and FP builders; arithmetic/hidden-choice
contracts, remaining sorts, rewrites/lifting, kernel/CAS/consumer parity and
final-source integration. [Evidence](../notes/wasm-topdown.md).
