# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**WIP, 2026-12-12.** Full migration across all27 provider roles remains active.
Active: wasm-topdown-implementation-2026-12-11. Stable validation checkout:
wasm-fp-arithmetic-ops-2026-12-11; update only after all frame jobs close.

fp_from_rational maps exact decimal components to the native constant producer;
shared pool normalization/capacity preserved. Native from_real now rounds
promoted components without narrowing. ADR5740. Focused10 and full76/FP Clippy
PASS. Binding305/Clippy PASS; compiled populations and2449 source hashes audited. Added67 shared
runtime assertions; JavaScript syntax PASS. Prospective combined29345 (29278+67),
UI430. Validation ff58de:release57652/debug44328 builds running; runtime authority
30 files fixed before execution. Debug build/target Clippy and focused67 PASS;
full debug28893 live. Focused10 baseline and isolated route-removal death1,
independent edit/log/population audit PASS. Full portable validation pending.
Peak/output precision, normalization, invalid inputs and original replay tested.

Frozen efede integer frame:FP75/binding303/Clippy PASS; compiled/listed/executed
populations and2449 product hashes audited. Both WASM builds/target Clippy PASS;
focused52 and both profiles29278 Node/Chromium plus430 UI PASS. Independent2449
product/29 runtime source/artifact/stage-log audit PASS; local package matches
measured integer release. Focused9 baseline; each isolated guard edit kills1
intended test, independently audited. Earlier conversion be61:FP73/binding300;
both profiles29226/430 plus audits PASS. Arithmetic40d/c9:FP71/binding296;
both profiles29171/430 plus audits PASS. Construction b8bc:binding292;
both profiles29117/430 plus focused control PASS. Earlier frames in lane notes.
Finite tests do not prove IEEE encodings or universal coverage.

Merge hygiene PASS available checks; shape-duplicates and kernel projection
unavailable, pinned inventory has no subject. Frozen aac full solver2011 PASS,
kernel2654 PASS/1ignored. Workspace terminalFAIL:solver2010 pass/1 timeout-budget
failure. Later frontdoor/frontier/ledger stages not run. Main ledger replay
failed; three timeouts unresolved. Historical gates do not validate current code.
Final-source aggregate gates remain incomplete.

Next: rational runtime/control; remaining FP/remainder/completion semantics,
sorts, rewrites/lifting, kernel/CAS/consumers and integration. No push/deployment/
full parity/coverage-percent claim. Resource accounts are logical, not hard
heap/time guarantees. [Evidence](../notes/wasm-topdown.md).
