# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**WIP, 2026-12-12.** Full migration across all27 provider roles remains active.
Active: wasm-topdown-implementation-2026-12-11. Stable validation checkout:
wasm-fp-arithmetic-ops-2026-12-11; update only after all frame jobs close.

Frozen58de rational frame:fp_from_rational maps exact decimal components to
native constant conversion; shared pool normalization/capacity preserved.
Native from_real rounds promoted components without narrowing; ADR5740.
FP76/binding305/Clippy PASS; compiled populations and2449 source hashes audited.
Focused67 and actual debug/release builds/target Clippy PASS. Both profiles29345
Node/Chromium plus430 UI PASS; independent2449 product/30 runtime source/raw/
glue/stage-log/count audit PASS. Local package matches measured rational release.
Focused10 baseline; route-removal kills1 intended regression, independently
audited. All frame drivers terminal. Finite tests are not universal parity.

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

Next: shared completion model interface. Native function signatures and named
interpretation targets implemented;308/Clippy PASS; compiled population audited.
Shared22 runtime assertions added; syntax PASS, prospective29367 (29345+22).
ADR5840. Validation ff08d:release70355/debug45973 builds and isolated controls
95216 running; authority31 runtime files/29367 fixed before execution.
Focused22 actual debug WASM PASS; full profile controller11941 and controls95216
live. Native FP-to-BV headroom/range correction focused12/FP Clippy PASS;
full78 suite running. ADR5940. Completion registration/FP routes still pending; remainder and remaining FP,
sorts, rewrites/lifting, kernel/CAS/consumers and integration. No push/deployment/
full parity/coverage-percent claim. Resource accounts are logical, not hard
heap/time guarantees. [Evidence](../notes/wasm-topdown.md).
