# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**WIP, 2026-12-12.** Full migration across all27 provider roles remains active.
Active: wasm-topdown-implementation-2026-12-11. Stable validation checkout:
wasm-fp-arithmetic-ops-2026-12-11; update only after all frame jobs close.

Native FP-to-Real now reduces dyadic factors before fraction-range checks and
masks zero/exceptional/unused scaling arithmetic for the strict evaluator.
Focused15/FP Clippy and full81 PASS at e22. Added dense-fraction guard cases and
fp_to_real with shared Real completions/deferred numeric admission. Updated
FP81/binding317/Clippy46620 PASS. Shared82 runtime assertions added, syntax
PASS; prospective29529 (29447+82),UI430. Native populations/source hashes
audited. Validation ff a486:release47063/debug39168 builds and native controls
13510/binding controls13796 running; authority33 runtime files fixed.
ADR6140/6240. Debug and release runtime drivers now terminal PASS:
each29529 Node/Chromium plus430 UI; independent2449 product/33 runtime
source/artifact/stage-log/package consistency audit PASS.
Native constant remainder now uses bounded residues instead of exponent-aligned
huge integers and host-float fallback. Three focused tests PASS:1024 tiny-format
pairs,1280 finite reference pairs and extreme exponent examples. Full current84 FP tests/Clippy
PASS (136.90s); ADR6340/6440. Symbolic modular circuit
focused4 PASS; enriched F64 host-reference test PASS. WASM exposure pending;
native remainder increment ready; WASM binding remains next.

Frozen543b FP-to-BV/completion frame:FP78/binding313/Clippy PASS; compiled/listed/
executed populations and2449 source hashes audited. Automatic sorted/deduplicated
completion functions, discovery, model import/projection and original digest
replay covered. Actual debug/release builds/target Clippy PASS. Focused80 and
both profiles29447 Node/Chromium plus430 UI PASS; independent2449 product/32
runtime source/raw/glue/stage-log/count audit PASS. Local package matches measured
completion release. Native controls12 baseline and binding controls17 baseline:
each of4 isolated edits kills1 intended regression; exact edit/log/population
audits PASS. All frame drivers terminal. ADR5940/6040.

Earlier named08d:binding308, profiles29367/430 plus audits and focused controls
PASS. Rational58de:FP76/binding305, profiles29345/430 plus audits PASS. Integer
efede:FP75/binding303, profiles29278/430 plus audits PASS. Earlier conversion/
arithmetic/construction/scalar/function/model frames in lane notes. Finite tests
do not prove IEEE encodings or universal coverage.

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
