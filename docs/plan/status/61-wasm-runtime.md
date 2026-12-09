# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM expansion (`WIP`, wasm-runtime, 2026-12-09; user-directed).**
Full scope/history/source receipts: [notes](../notes/wasm-runtime.md).
Broad objective active; no completion or benchmark-speedup claim.

Main Rust baseline080f6636: admitted order/member/orbit/stabilizer/check.
Native/CAS/Clippy,30 native+15 WASM controls, both real target/runtime/UI profiles,
workspace25/full solver/kernel gates passed in separately audited source frames.
Main local playground still matches its validated release. Historical counts,
artifacts, failed registration launch and audits remain in notes.

Isolated group-abelian b31112d1a: native7/Clippy/CAS2202/0/11,6 native+2 wire
controls PASS. Host152, both wasm32/Clippy, Node/Chromium7364 each/UI164 each
PASS; source/artifact audits valid. Not integrated; main package preserved.

Isolated /var/tmp/axeyum-wasm-group-enumeration: admitted Cayley/coset native and
wire routes. Native117/Clippy/CAS2219/0/11 over2230 names;9 corrected native+
4 wire controls each kill1. Initial2 survivors exposed self-referential budgets;
corrected independent expectations and original failures recorded. Host159,
both wasm32/Clippy/Node7433/Chromium7433/UI180 profiles PASS. Source/artifact/test
audits valid (fec9692c); release15767923/gzip4541783. Isolated pkg matches release.
Workspace25 6104/0/15 and full solver2010/0/0 PASS, exact audits valid.
Kernel2640621 LIVE: partial2111/0/1 across2112 of2655 names,
source699d1fd5. Rust frozen. Clean merge preview preserves all2317 Rust/Cargo
files; minimum all-target build2734733/71473 queues after kernel0.
Integration awaits both; squash via lane-commit, then hygiene/recount and full
aggregate before any subsequent merge (integration guide requirement).

Separate /var/tmp/axeyum-wasm-group-center, agent/wasm/group-center-admission:
native center production/replay and complete wire codecs/source binding.
Native8/Clippy/CAS2227/0/11 PASS;7 native+2 wire controls each kill1; audits valid.
Host162/Clippy, debug wasm32/Clippy/Node7479/Chromium7479/UI189 PASS; source/
artifact/test audits valid (fullfebb8ae5, native4b4a8892). Release43437 waits for
workspace9472 artifact lock; fullsolver87299 follows workspace audit. Center
kernel96095 waits for targets/wire0, builds8G, then waits for old kernel0 before
its40G runtime. Auditor72164 queued. Never two40G runs; at most two8G jobs beside
one40G. All tested sources fixed; release/broad gates pending (lane64). Center minimum
all-target build2736963/7214 queues after targets/fullsolver0.

Next: finish gates, integrate verified group extensions, continue
[exposure review](../../research/11-design-review/2026-12-09-wasm-capability-exposure-review.md)
(71 modules inventoried;53 outer labels traced; nested/native mapping incomplete).
