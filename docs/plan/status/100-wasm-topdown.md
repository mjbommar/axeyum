# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**WIP, 2026-12-12.** Full migration across all27 provider roles remains active.
Active: wasm-topdown-implementation-2026-12-11. Stable validation checkout:
wasm-fp-arithmetic-ops-2026-12-11; update only after all frame jobs close.

FP-to-Real a486:FP81/binding317/Clippy PASS. Both portable profiles29529
Node/Chromium and430 UI PASS; independent2449 product/33 runtime source,
artifact, stage-log and local release package consistency audit PASS. Controls
completed; independent control audit pending. ADR6140/6240.

Native remainder2657da48e:full84 FP/Clippy PASS. Bounded residues replace large
exponent alignment and symbolic exponent-span loops. Focused tests cover exact
values, tiny exhaustive pairs, deterministic integer-reference pairs and host
comparisons; ADR6340/6440. Typed fp_remainder now added with native F16/F32/F64
format boundary and explicit width/node/depth admission; structural tests PASS.
Focused3 PASS including original query replay and construction-limit declines.
Full binding320/FP+WASM Clippy PASS; ADR6540. Corrected cf70 remainder:
both29609 Node/Chromium and430 UI PASS. Independent2483 selected product/34
runtime source/artifact/log/package audit PASS. Parity control and independent
exact-edit/population audit PASS. Native min/max explicit signs full86/focused2/Clippy PASS; ADR6640. Typed
fp_select committed9027:full binding323/FP+WASM Clippy PASS, projection/replay
covered. Frozen9027 debug build/targetClippy PASS; debug runtime14696 running,
release building;35-file authority prospective29711/430. No portable select pass.
Flat-sequence admitted evaluator foundation added, ADR6740:copy/concat reserves
slots and per-element copies before growth. Earlier153 IR tests/Clippy PASS;
enriched6-family full153/Clippy PASS (9.26s);
typed strings and model projection remain next.


Previous543b completion frame passed native/portable gates and audits; records
and ADR5940/6040 are in lane notes.

Earlier named/rational/integer/conversion/arithmetic/scalar frames and evidence
are recorded in lane notes. Finite tests do not establish universal coverage.

Merge hygiene available checks PASS; shape-duplicates/kernel projection
unavailable, pinned inventory has no subject. Frozen aac full solver2011 PASS,
kernel2654 PASS/1ignored. Workspace terminalFAIL:solver2010 pass/1 timeout-budget
failure. Later frontdoor/frontier/ledger stages not run. Main ledger replay
failed; three timeouts unresolved. Historical gates do not validate current code.
Final-source aggregate gates remain incomplete.

Next: FP-to-Real bridge/controls; remaining FP/remainder, sorts, rewrites/lifting,
kernel/CAS/consumers and integration. No push/deployment/full parity/coverage-
percent claim. Resource accounts are logical, not hard heap/time guarantees.
[Evidence](../notes/wasm-topdown.md).
