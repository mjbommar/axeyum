# Lane: wasm-group-iso-presentation-wire — combine admitted native routes and expose complete receipts

<!-- plan-section: lane-status -->

**Historical WASM lane paused (`PAUSED`, wasm-handoff, 2026-12-12).**
Implementation is paused by user request. This file preserves an earlier
component checkpoint;its dated WIP text and gate counts are historical.
[The consolidated roadmap](../../notes/wasm-roadmap-2026-12-12.md) owns current
WASM state and remaining work. Do not infer a final-source pass from this snapshot.

### Historical checkpoint


**Isomorphism/presentation consumer (`WIP`, wasm-group-iso-presentation-wire, 2026-12-10).**
Isolated from wiref84a86d35/source11279f2f; assembled native search535eccca and
presentation3e5a6781, including repaired positive helper, eight native files,
seven controls and additive public/module exports. Shared helper byte-identical;
all299 prior registry rows retained, one presentation producer row added.
Formatting/registry PASS; stale frontier census regenerated and --check PASS.
Independent audit: only two normalized provenance digests changed; snapshot
unknown. Hygiene-v2 terminal0 with shape duplicate/projection kernel checks
skipped/unanswerable; these remain gaps. Primary metadata
repairs still need reconciliation at integration.
Separate native suite passes do not validate this assembled source. Fresh
Both parent controls now PASS; Clippy/fullCAS controller3409090 running.
No new WASM operation or consumer validation yet; codec remains invariant wire.
Next: compile/check combined native source, preserve source frames and gates,
then complete isomorphism/presentation codecs, shared admission and independent
publication/import replay, host/runtime/UI/broad/kernel validation.
Details: [notes](../../notes/wasm-group-iso-presentation-wire.md).
