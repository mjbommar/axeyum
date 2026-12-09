# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-09; CON consumer work, user-directed).**
Broad solver/session/optimization, CAS and evidence routes exposed. Current
validated checkpoint0fbb9f81f records ADR3400 CNF lifetime derivation admission,
source-aware proof production, safe refusal retries and28 single-test mutation
kills. Debug/release Node/Chromium7037 and playground119 each; workspace6027/0/15,
full solver2010/0/0 and frontier12/0/0 independently audited. No speedup claim.
Full scope/history in [notes](../notes/wasm-runtime.md).

Native wide-statistics dependency gate COMPLETED and independently audited:
2654 passed/0 failed/1 ignored, all2655 actual names across83 batches. Exact
source/binary/name coverage verified; supervisors2095917/tool20487 and97308 exit0.
Prefix /var/tmp/axeyum-wasm-kernel-wide-statistics-bound; source
 a8d4307d1ae4082bc9e9ed66100874cd9cef97f7bf9cfa04963bb1592750d93a,
binaryda64617eadd00b1230682c645ea759085c5334df2070d1dcd5e03434715061cf.
Native dependency freeze lifted. No duplicate kernel run is needed while its
kernel/CAS/IR/arith sources/manifests stay unchanged.

Validated ADR3450 at implementation07e09610c: standalone CNF evidence admission.
Strict profiles, fixed predecode cap, parser bytes/target headroom, source/model
volume, streamed DRAT and prechecked LRAT literal/reference/storage counters.
Native proof rules and sparse namespaces preserved; refusal is unknown/no claim.
Binary/LRAT parsing stays byte-bounded before checking-volume admission.
Native literal conversion uses checked arithmetic; valid round trips control
identity. No new malformed-proof payload or operational reproduction was used.
Final workspace6036/0/15 across25 populations (CNF653/WASM136), full solver2010/0/0
independently audited. Native/WASM all-target Clippy, debug/release WASM build/
target Clippy, Node/Chromium7081 each and playground124 each pass. Admission18
mutations baseline8/kill1 each; native identity baseline1/kill1. Local playground
retains final release. Prefix /var/tmp/axeyum-wasm-evidence-admission-.
Rust frame7b906188588b38b67d63ae61149cb9a6354474207e81d69e105c65799e4d0f01
is fully audited; no gates remain live and this source freeze is lifted.

Next functionality: bounded native permutation-group construction and WASM
order/membership/orbit receipts; review notes explain missing build/word budgets.
Other checker/elimination/cloning/pool/wide-symbolic-statistics routes remain. Broader WASM goal remains active.
