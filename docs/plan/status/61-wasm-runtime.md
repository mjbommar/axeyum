# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM expansion (`WIP`, wasm-runtime, 2026-12-09; user-directed).**
Full scope/history: [notes](../notes/wasm-runtime.md). Broad goal active.
Main ADR3500: admitted order/member/orbit/stabilizer/check with complete receipts,
source binding, post-wire replay and shared native/codec budgets. Native focused93,
CAS2195/0/11 over2206 names, Clippy and30 mutations kill1 PASS (separate audited
runs; earlier combined registration launch exited2). All15 WASM mutations kill1.
Both target profiles build/Clippy PASS; Node/Chromium7292 each and UI154 each PASS.
Release artifact/source audit valid; main local playground matches release.
WASM15626902/gzip4505713, SHA840dd31d5dc486d537cee3e2cedcb622bf1cdabddd96823be175dc60dc4d595a.

Main source080f66366716ec143051c396ea255d2d3f34fd5a6b96f9ac6e6bf0e5a92903b3 frozen.
Kernel LIVE2495603, /var/tmp/axeyum-wasm-kernel-permgroup-bound: partial1984/2655,
1983/0/1 over62 batches; source2713c681ceddc0427876d7212c5f9eac16d1ad1a6681836d7db3f2a20ea5f6b8.
Queue LIVE2517101/tool61684: workspace25 running (audited20 populations3878/0/15),
then complete audit/host Clippy/full solver. Prefix /var/tmp/axeyum-wasm-permgroup-.
ALL main Rust/manifests/root Cargo FROZEN. One40G runtime + at most two8G cargo.

Isolated /var/tmp/axeyum-wasm-group-abelian, branch agent/wasm/group-abelian-admission,
latestec0a43ac0: native focused7/Clippy/CAS2202/0/11 over2213 names and6 mutations
PASS. Host152/Clippy, debug target build/Clippy, Node/Chromium7364 and UI164 PASS;
debug source/artifact/test audit valid. Release target live2555729/tool27537;
browser2559753/tool63928 waits release at8766; wire queue2556389/tool71967 waits
bridge success. Main playground preserved. Not integrated; branch lane62.

Isolated /var/tmp/axeyum-wasm-group-enumeration, branch agent/wasm/group-enumeration-admission,
commit8191ba69e: Cayley source-generator inclusion fix + ordinary-set predicate
control. Source finding, no demonstrated acceptance or forged certificate.
UNVALIDATED; queue2590721/tool86161 waits main queue, then native gates; lane63.
No bounded Cayley WASM route yet. Existing two source freezes preserved.

Next: inspect queues, complete audits, integrate only after freezes end. Further
[exposure review](../../research/11-design-review/2026-12-09-wasm-capability-exposure-review.md)
is scoped, not full coverage. No completion or benchmark-speedup claim.
