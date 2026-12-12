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
Full binding320/FP+WASM all-target Clippy PASS. Shared80 runtime
assertions syntax PASS, prospective29609/430; no portable remainder execution
yet. ADR6540; final FP84 rerun PASS (165.64s).
Frozen34c validation:release44628/debug2893 builds running; runtime authority
34 files fixed at29609/430. Isolated F64 parity control53102 running. Native rem_sym width check/comments aligned
with modular circuit; allowlist unchanged.


Frozen543b FP-to-BV/completion frame:FP78/binding313/Clippy PASS; compiled/listed/
executed populations and2449 source hashes audited. Automatic sorted/deduplicated
completion functions, discovery, model import/projection and original digest
replay covered. Actual debug/release builds/target Clippy PASS. Focused80 and
both profiles29447 Node/Chromium plus430 UI PASS; independent2449 product/32
runtime source/raw/glue/stage-log/count audit PASS. Local package matches measured
completion release. Native controls12 baseline and binding controls17 baseline:
each of4 isolated edits kills1 intended regression; exact edit/log/population
audits PASS. All frame drivers terminal. ADR5940/6040.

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
