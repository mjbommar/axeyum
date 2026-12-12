# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**WIP, 2026-12-12.** Full migration across all27 provider roles remains active.
Active: wasm-topdown-implementation-2026-12-11. Stable validation checkout:
wasm-fp-arithmetic-ops-2026-12-11; update only after all frame jobs close.

fp_from_bit_vector implemented with source width/signedness, destination format,
five modes and peak/node/depth admission; ADR5640. Native from_int_bits now
reserves destination exponent headroom and declines exponent63+. Focused9 and
FP Clippy/full75 PASS; compiled/listed/executed75 population audited. Binding303/Clippy PASS; compiled/listed/executed population and2449 product
source hashes independently audited. Shared runtime52
prospective checks added, syntax PASS; combined prospective29278. No integer
conversion parity claim. Frozen efede:both builds/target Clippy PASS; focused52
and both profiles29278 Node/Chromium plus430 UI PASS. Independent2449 product/
29 runtime source/artifact/stage-log audit PASS; package matches measured integer
release. Focused9 baseline, each isolated guard edit kills1 intended test;
independent exact-edit/log/population audit PASS.

Frozen be61 conversion frame:FP73/binding300 and Clippy PASS; compiled populations
audited. Focused7 baseline; each of2 isolated guard edits kills1 intended test;
exact edits/log hashes/populations audited. Actual WASM debug/release builds and
target Clippy PASS. Both profiles29226 Node/Chromium plus430 UI PASS; independent
2449 product/28 runtime source/artifact/stage-log audit PASS, release restored.
Earlier arithmetic40d/c9:FP71/binding296; both profiles29171/430 plus audits PASS.
Construction b8bc:binding292; both profiles29117/430 plus focused control PASS.
Earlier scalar/functions/models and builder frames are recorded in lane notes.
These are finite tests; native replay does not prove IEEE encodings or coverage.

Active merge hygiene9099 PASS after census hash refresh; shape-duplicates and
kernel projection unavailable, pinned inventory has no subject. Frozen aac
baseline full solver2011 PASS, kernel2654 PASS/1ignored. Workspace terminalFAIL:
solver2010 pass/1 timeout-budget failure. Later frontdoor/frontier/ledger stages
not run. Main ledger replay failed; three timeouts unresolved. Historical gates
do not validate current code. Final-source aggregate gates remain incomplete.

Next: Real bridge. Native from_real rounds promoted components exactly;
focused10/FP Clippy PASS; full76/Clippy53333 running. fp_from_rational added
with admission and replay regressions; full305/Clippy67773 running. ADR5740;
no rational-conversion WASM claim yet.
Then remaining FP/remainder/completion semantics, sorts,
rewrites/lifting, kernel/CAS/consumers and integration. No push/deployment/full
parity/coverage-percent claim. Resource accounts are logical, not hard heap/time
guarantees. [Evidence](../notes/wasm-topdown.md).
