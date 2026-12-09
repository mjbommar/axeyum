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

Current ADR3450: standalone CNF evidence admission. Strict optional profiles,
fixed predecode cap, parser bytes/target headroom, source/model volume, streamed
DRAT and prechecked LRAT literal/reference/storage counters. Native proof rules
and sparse variable namespaces preserved; resource refusal is unknown/no claim.
Whole binary/LRAT parsing stays byte-bounded before checking-volume admission.
Shared native literal conversion uses checked arithmetic; valid round trips
control identity. No malformed-proof construction/reproduction was used.
Host native653/WASM136 and current all-target Clippy pass; native conversion
mutation baseline1/kill1 passes. Final workspace/full-solver/target/evidence18
mutations running. Expected runtime7081 and playground124 per debug/release.
Final Rust frame7b906188588b38b67d63ae61149cb9a6354474207e81d69e105c65799e4d0f01
is frozen for current gates; prefix /var/tmp/axeyum-wasm-evidence-admission-.
Handles: workspace41710/auditor35755, full solver77225, target64074,
mutations16063 (native1 + evidence18 controls), all-target Clippy48214.
Do not claim this increment complete until those and browser/UI checks finish.

Next: finish/audit ADR3450, then remaining checker/elimination/cloning/pool/group/
wide-symbolic-statistics routes. Broader WASM goal remains active.
