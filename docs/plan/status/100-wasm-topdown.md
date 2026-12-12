# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**WIP, 2026-12-12.** Full migration across all27 provider roles remains active.
Active: wasm-topdown-implementation-2026-12-11. Stable validation checkout:
wasm-fp-arithmetic-ops-2026-12-11; update only after all frame jobs close.

Native FP-to-BV now reserves source exponent headroom with checked arithmetic,
preserves source63 and declines64+. Focused12/FP Clippy PASS; full78 suite24168
PASS. ADR5940. fp_to_bit_vector and automatic shared completion registration
implemented;313 binding/Clippy PASS, including valid-width resource fixtures.
ADR6040. Shared80 runtime assertions added; syntax PASS, prospective29447
(29367+80),UI430. Validation ff543b:release85464/debug60940 builds running;
authority32 runtime files fixed. Isolated native controls84195 and binding
controls2249 running. Keys/digest/model replay covered; no portable pass yet.

Frozen08d named-model frame:308 binding tests/Clippy PASS; compiled/listed/
executed population and2449 source hashes audited. Function signatures derive
from native declarations; named bindings require exclusive selectors, native
signature checking and alias deduplication. Lookup work admitted before search.
ADR5840. Focused22 and actual WASM builds/target Clippy PASS. Both profiles29367
Node/Chromium plus430 UI PASS; independent2449 product/31 runtime source/raw/
glue/stage-log/count audit PASS; local package matches measured named release.
Isolated selector/lookup controls95216 PASS:baseline8, each guard edit kills1
intended test; independent edit/log/population audit PASS. All frame jobs terminal.

Earlier rational58de:FP76/binding305; both profiles29345/430 plus audits PASS;
promoted rational rounding control10 baseline/1 death audited. Integer efede:
FP75/binding303; profiles29278/430 plus audits PASS. Conversion be61:FP73/
binding300; profiles29226/430 plus audits PASS. Earlier arithmetic/construction/
scalar/function/model frames are recorded in lane notes. Finite tests do not
prove IEEE encodings or universal coverage.

Merge hygiene available checks PASS; shape-duplicates/kernel projection
unavailable, pinned inventory has no subject. Frozen aac full solver2011 PASS,
kernel2654 PASS/1ignored. Workspace terminalFAIL:solver2010 pass/1 timeout-budget
failure. Later frontdoor/frontier/ledger stages not run. Main ledger replay
failed; three timeouts unresolved. Historical gates do not validate current code.
Final-source aggregate gates remain incomplete.

Next: completion runtime/controls; remaining FP/Real bridges/remainder,
sorts, rewrites/lifting, kernel/CAS/consumers and integration. No push/deployment/
full parity/coverage-percent claim. Resource accounts are logical, not hard
heap/time guarantees. [Evidence](../notes/wasm-topdown.md).
