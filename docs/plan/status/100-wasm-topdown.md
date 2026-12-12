# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**WIP, 2026-12-12.** Full migration across all27 provider roles remains active.
Active: wasm-topdown-implementation-2026-12-11. Validation checkout:
wasm-fp-arithmetic-ops-2026-12-11; frozen e0a9 until frame jobs close.

Typed strings cdc/e0a9:exact code points,balanced literals,concat,length,
variables,assignment/native-model replay. Corrected debug/release each29859
Node/Chromium+430UI PASS. Independent2486 selected product/36runtime source,
raw/glue/stage-log/count/package audit PASS. First debug run failed an object-key
order assertion; returned values were correct, field comparison fixed, logs kept.
Cost preflight baseline1/removal1 intended death and independent audit PASS.
ADR6840/6940. Earlier sequence copy/concat controls eachkill1, audited at5459.

Native export preparation ADR7040:exact promoted decimal ingest/serialization,
checked division fold fallback,wide floor/integrality/error paths,qualified
empty sequences and nullary identifiers. SMT380,IR155,binding328 PASS; current
IR/SMT/WASM all-target Clippy PASS; stronger writer round-trip5 PASS. Numeric
admission/pool exhaustion uses ResourceLimit and reaches unknown. Wide IntToReal
already declines Unsupported; production behavior unchanged, regression added.
Native checkpoint0f0981645 committed; no WASM export API yet. Output/work/storage admission
and namespace review remain required before exposure.

Broad debug full solver v1/v2 hit8G cgroup OOM (journal confirmed); no final
summary/frontier. V2 also marked one policy test FAILED before termination;
isolated same binary/test1 PASS (10.86s),parallel failure cause unresolved.
Serial release full solver/frontier84323 running with16G. Final ResourceLimit
classification changed after that gate began: current-source scope needs audit
or rerun. Required frontdoor/workspace/MSRV/final gates remain incomplete.

Earlier FP-to-Real,rational/integer/FP conversions,remainder,min/max and scalar/
function/model frames and finite test populations are recorded in lane notes.
Merge hygiene available checks PASS; shape duplicates/kernel projection lacked
subjects, pinned inventory has no subject. Older workspace failure and fact-ledger
replay failures/three timeouts remain unresolved; historical gates are not current.

Namespace regression: generated shared definitions failed to reserve declared
function names; focused baseline1 FAILED, function-name reservation added.
SMT package validation1877 running; isolated removal control still pending.

Next: native export controls/bounds; remaining sorts,transformations/
lifting,kernel/CAS/consumers and integration. No push/deployment/full parity or
coverage-percent claim. Resource accounts are logical,not hard heap/time guarantees.
[Evidence](../notes/wasm-topdown.md).
