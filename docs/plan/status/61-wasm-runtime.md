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

Main source080f66366716ec143051c396ea255d2d3f34fd5a6b96f9ac6e6bf0e5a92903b3 VALIDATED.
Kernel2654/0/1 over2655 actual names/83 batches, source/binary audit PASS; native
frame2713c681ceddc0427876d7212c5f9eac16d1ad1a6681836d7db3f2a20ea5f6b8.
Workspace6070/0/15 across25 non-kernel populations, full solver2010/0/0 and their
exact audits/host Clippy PASS. All main gate jobs completed exit0; source freeze
lifted. Prefix /var/tmp/axeyum-wasm-permgroup-, kernel prefix ...-kernel-permgroup-bound.

Isolated /var/tmp/axeyum-wasm-group-abelian, branch agent/wasm/group-abelian-admission,
latestb31112d1a: native focused7/Clippy/CAS2202/0/11 over2213 names and6 mutations
PASS. Host152/Clippy, both target profiles build/Clippy, Node/Chromium7364 each and
UI164 each PASS; source/artifact/test audits valid. Release15678799/gzip4517677,
SHA2dd34ba47c3b5e72965eb85859c8a10baa3c23c36bdb303806ac25c8fc3f09b8.
Both new wire controls kill1 from baseline1; log/source audit valid. Main package preserved; not integrated.

Isolated /var/tmp/axeyum-wasm-group-enumeration, branch agent/wasm/group-enumeration-admission,
latestfdf1ba23c: Cayley source inclusion/action-degree checks and admitted
canonical enumeration. Current focused107/Clippy/CAS2209/0/11 across2220 names
PASS; new degree guard kills1. Earlier5 controls pass on prior source snapshot;
both native checkpoint binaries retained. Current source
d90265c814c14e579f807c4c865b1dd47007263fe611230b123a106b7a9d8dbb.
Local native gates complete, freeze lifted. No bounded Cayley/coset WASM route.
Both other source frames unchanged. Branch lane63 tracks next producer/checker work.

Next: implement admitted Cayley/coset producer/checker paths, expose them in WASM,
then run combined-source gates before integration. No validation jobs remain live. Further
[exposure review](../../research/11-design-review/2026-12-09-wasm-capability-exposure-review.md)
is scoped, not full coverage. No completion or benchmark-speedup claim.
