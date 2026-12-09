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
Kernel LIVE2495603, /var/tmp/axeyum-wasm-kernel-permgroup-bound: partial2016/2655,
2015/0/1 over63 batches; source2713c681ceddc0427876d7212c5f9eac16d1ad1a6681836d7db3f2a20ea5f6b8.
Workspace25 COMPLETE6070/0/15, exact source/binary/name audit valid; host Clippy PASS.
Queue LIVE2517101/tool61684 runs explicit full solver; auditor2593248/tool98829 waits. Prefix /var/tmp/axeyum-wasm-permgroup-.
ALL main Rust/manifests/root Cargo FROZEN. One40G runtime + at most two8G cargo.

Isolated /var/tmp/axeyum-wasm-group-abelian, branch agent/wasm/group-abelian-admission,
latest1553b99a1: native focused7/Clippy/CAS2202/0/11 over2213 names and6 mutations
PASS. Host152/Clippy, both target profiles build/Clippy, Node/Chromium7364 each and
UI164 each PASS; source/artifact/test audits valid. Release15678799/gzip4517677,
SHA2dd34ba47c3b5e72965eb85859c8a10baa3c23c36bdb303806ac25c8fc3f09b8.
Wire queue2556389/tool71967 now runs2 controls. Main package preserved; not integrated.

Isolated /var/tmp/axeyum-wasm-group-enumeration, branch agent/wasm/group-enumeration-admission,
latest3784579e2: Cayley source-inclusion fix and admitted canonical enumeration
primitive,5 new valid-data cases/4 controls plus source predicate/control.
UNVALIDATED; no bounded Cayley WASM route. Waiting queue2590721 stopped before
its first cargo job to extend the batch; replacement2594389/tool11051 waits main
queue, then native gates. Both other source frames unchanged. Branch lane63.

Next: inspect queues, complete audits, integrate only after freezes end. Further
[exposure review](../../research/11-design-review/2026-12-09-wasm-capability-exposure-review.md)
is scoped, not full coverage. No completion or benchmark-speedup claim.
