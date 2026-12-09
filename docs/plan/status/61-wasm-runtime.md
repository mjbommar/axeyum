# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-09; CON consumer work, user-directed).**
Broad solver/session/optimization, CAS and evidence routes exposed. Prior commit
72d8ce6ac adds owned warm CNF sessions. Full scope in [notes](../notes/wasm-runtime.md).

Current increment ADR3350: native bounded arbitrary-precision versions of all six
rational statistics, used directly by WASM without shared rational-pool promotion.
Legacy checked-i128 APIs retain their contract. Limits cover values, actual input/
output widths, conservative unreduced arithmetic/comparison widths, copies,
fallible index sorting and nominal work. Computed values carry no proof claim.
Native focused15/host119 and both all-target Clippy gates pass. Debug/release
builds and target Clippy pass. Node/Chromium7012 each and UI115 each, both
profiles, pass. Native mutation baseline11/bridge7 green; all8/3 deletions each
kill1 intended test. Workspace25-library gate/audit pass6014/0/15, source
22f6f101080ad1e1aff50851f70e1f49d7f250576c0dfadcac7debb2dab2e817.
Prefix/var/tmp/axeyum-wasm-wide-statistics-. Release15,310,613 bytes/gzip4,402,296;
SHA7cadc5cbcc6fb1a90cdcfb7de8ca8f80eda218d38b2b88ad41518ac153966e18;
playground package matches. Formatting, syntax, indices and links pass.
No benchmark speedup or full-native completion claim.

Fresh native dependency gate2095917/tool20487 is RUNNING, prefix
/var/tmp/axeyum-wasm-kernel-wide-statistics-bound; isolated target
/var/tmp/axeyum-kernel-wide-statistics-target. Source
 a8d4307d1ae4082bc9e9ed66100874cd9cef97f7bf9cfa04963bb1592750d93a.
Binaryda64617eadd00b1230682c645ea759085c5334df2070d1dcd5e03434715061cf.
Latest independent partial audit: 6 batches/192 of2655 actual --list names,
192 passed/0 failed/0 ignored; all individual names/logs, hashes and source
match. Full auditor tool97308 waits for terminal exit0 and exact full coverage.
Preserve ONE40G runtime plus at most two other8G jobs (56G sum).
NO native kernel/CAS/IR/arith Rust or manifest edits until this gate completes.
Do not restart it because an observation times out. WASM/CNF source edits may
resume after completed current workspace gate; native dependency freeze persists.
Prior native2654/0/1 is historical, not evidence for this changed source frame.

Next: continue learned-clause resource accounting and remaining rational/group/
checker/elimination/cloning/pool routes while preserving the native freeze.
Wide symbolic statistics still need separate admission. Broad goal remains active.
