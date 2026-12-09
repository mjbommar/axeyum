# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-09; CON consumer work, user-directed).**
Broad pure-Rust solver/session/optimization, CAS and evidence routes exposed.
Latest361b6c81e adds finite-prefix sequence producers/replay and wasm32 shape
controls. Full scope and historical measurements in [notes](../notes/wasm-runtime.md).

Current analytic pre-exposure repair requires positive factor multiplicity in
FactorModulusBound::verify, with typed ZeroFactorMultiplicity error. The review
established that zero-multiplicity data could alter radius inference without
changing the product identity. Standalone and enclosing checks share the guard;
nested analytic routes inherit it. ADR3150 records the support obligation.
No new analytic WASM API is exposed yet; no kernel admission defect is claimed.

Analytic release62 and CAS Clippy pass. Isolated mutation baseline62 passes;
deleting the guard kills exactly1 regression. Current-source workspace5982/0/15
across25 audited Cargo-authority library populations; source fingerprint
e19ee6347b08904c8eeba8a2a71cd4e274a11fe3dae4755f5292401fb5ee8866.
Prefix/var/tmp/axeyum-wasm-radius-support-workspace; exact test-name/binary/source
audit rerun succeeds.

Refreshed full native dependency kernel gate COMPLETED:83 batches,2655 authority
names,2654/0/1. Independent audit validates every name/range/summary, binary hash
and current native source fingerprint
716a97326c25985520b678d54c0404b419602193dcf84dba926d1424308ec5bf.
Prefix/var/tmp/axeyum-wasm-kernel-radius-support; no40G job remains live.
Prior normalization kernel and sequence workspace frames are historical.

Actual debug/release WASM builds/target Clippy pass. Node/Chromium3196 each and
UI100 each pass in both profiles; release playground package matches. Format,
links and generated indexes pass. Receipts/var/tmp/axeyum-wasm-radius-zero-.

Next: expose full analytic radius/asymptotic/
amplitude evidence with actual sample products, factor-degree/multiplicity,
root-analysis work and conversion allocation admission. Preserve finite-sample
claim boundaries. Retain wide statistics/groups, incremental CNF and remaining
rational/group/checker/elimination/cloning/pool routes in the full goal.
