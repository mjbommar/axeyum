# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**WIP, 2026-12-12.** Full migration across all27 provider roles remains active.
Active: wasm-topdown-implementation-2026-12-11. Validation checkout:
wasm-fp-arithmetic-ops-2026-12-11 at e0a9; measured string frame complete.

Typed strings cdc/e0a9:exact code points,balanced literals,concat,length,
variables,assignment/native-model replay. Debug/release each29859
Node/Chromium+430UI PASS; independent2486 product/36runtime hash/package audit
PASS. Cost preflight baseline1/removal1 intended death and independent audit
PASS. ADR6840/6940; sequence storage controls at5459 independently audited.

Native export preparation0f0981645/761b6b2fe:exact promoted decimal ingest/
serialization,checked division fallback,wide observations,qualified empty
sequences,nullary identifiers and declared-function name reservation.
SMT381,IR155,binding328 and prior IR/SMT/WASM Clippy PASS. Numeric admission
exhaustion reaches unknown. Two focused writer guard controls eachkill1 and
independent source/log/population audit PASS at761b6b2fe.

ADR7140:replace inline ancestor-string memo with iterative fallible sink;
SMT382 PASS,including8192-deep linear-token output and early sink refusal.
Clippy v1 rejected test constant placement; corrected,v2 all-target PASS.
ADR7240:whole-script fallible native sink,including preamble/parameter lists,
shared definitions and assertions. Every-byte-boundary refusal regression;
SMT383 and all-target Clippy PASS. No WASM export API yet.
ADR7340 native write_script_with_limits:node/edge/name/sort/precision admission,
live numeric formatting work/storage,and output cap. SMT387 and Clippy PASS;
binding85534 running. Logical accounts,not allocator/time guarantees. Native
isolated guard controls,portable adapter/name mapping and validation pending.

Required frontdoor suites PASS:corpus2,online48,fixed-splice82,stoi13,word13.
Full solver release serial16G2012 PASS; frontier12 PASS. Broad full solver
began before final parser changes:current-source rerun still required. Earlier
8G debug jobs OOM; policy test parallel failure cause unresolved (isolated pass).
Driver20358:a11f full solver2012 PASS(285.03s),workspace release now running;
newer writer/admission not covered by that full run. MSRV/fact replay/final
integration remain incomplete.

Earlier FP/conversion/model finite frames and remaining audit gaps are in notes.
No push/deployment/full parity or coverage-percent claim. Resource accounts are
logical,not hard heap/time guarantees. Next:bounded native export,portable new
parser validation,remaining sorts/transforms/kernel/CAS/consumers and gates.
[Evidence](../notes/wasm-topdown.md).
