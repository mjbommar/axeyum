# Lane: wasm-root-component-normalization — preserve reducible scalar input

<!-- plan-section: lane-status -->

**Historical WASM lane paused (`PAUSED`, wasm-handoff, 2026-12-12).**
Implementation is paused by user request. This file preserves an earlier
component checkpoint;its dated WIP text and gate counts are historical.
[The consolidated roadmap](../../notes/wasm-roadmap-2026-12-12.md) owns current
WASM state and remaining work. Do not infer a final-source pass from this snapshot.

### Historical checkpoint


**Root scalar normalization (`WIP`, wasm-root-component-normalization, 2026-12-10).**
Isolated child of8453aa720, native CAS/IR unchanged from hardened3dsource.
Validated releaseWASM e4a5 accepted ordinary larger raw fraction components
reducing to machine value; new decoder's direct i128 parsing needed compatibility
follow-through. Written temporary normalization with component bit, shared work/
payload and target-address admission, then checked nonpromoting demotion.
Six host focused tests written;2new guard deletions and actual runtime cases
added. All4CAS/host check/Clippy stages and native8focused PASS;
36control harness tests PASS. Host6focused/fullhost/fullCAS pending.
Seven controls and fresh target/broad/kernel waiters queued; HTTP8779 exact.
Next: fresh host gates, guards, actual profiles/broad/kernel and integration.
[Notes](../../notes/wasm-root-component-normalization.md).
