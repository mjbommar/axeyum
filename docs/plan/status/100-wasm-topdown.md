# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**WIP, 2026-12-12.** All27 provider roles/29 crates remain in scope.
Active:wasm-typed-arrays-2026-12-12;branch agent/wasm/typed-arrays-2026-12-12.
Native admitted-array parent fa4bd4028 remains frozen for validation.

ADR8240 proposed:typed array variables/constants/select/store and existing
Eq/ITE;exact model/replay literals carry owning index/element sorts,default and
ordered overrides. Native admitted maps own import/copy/comparison/normalization;
model projection preserves promoted/algebraic values and requires original replay
before SAT. Construction reserves conservative retained entries including ITE;
compound binding/model entries count toward node populations. Six new native
regressions and229 prospective runtime checks written. Native binding351PASS
(v2),Rust1.88 target check PASS(v2);all-target Clippy running. No8240 runtime
pass yet. First check missed one Shape field;first test run350PASS/1catalog
fixture failure. Added a real array assignment to the exact catalog test;v2
passes without weakening population assertions. Nested/opaque arrays
remain queued,not excluded from the goal.

ADR8040 fa4:all36 scalar component pairs;native IR316PASS across12 nonempty
binaries,all-target IR Clippy PASS. Final-source binding345PASS,WASM all-target
Clippy PASS,Rust1.88 WASM check PASS. Six isolated guards each build and kill
exactly1;24calls,independent4-file source/edit/log/population audit PASS. Actual
portable8040 execution remains pending;new8240 portable gates will cover both.

ADR7840 parent8f:IR303,binding345,Clippy/MSRV PASS. Both actual profiles each
30154Node/30154Chromium/430UI PASS,independent2497product/40runtime audit PASS.
Seven isolated native array controls each kill1,28calls independently audited.
ADR7640 models/fixture and ADR7540 constructors included in that runtime frame;
earlier export/strings/FP/CAS evidence retained. No deployment/parity claim.

Full workspace4a retry terminated-15;exact scope confirms24GiB kernel-stage OOM,
source2491files unchanged. Last printed L1 test in fresh process under24G:
1PASS/2654filtered. Per-test demand versus accumulated state remains unestablished.
Earlier16G OOM retained. No full workspace pass. Current-source broad solver,
workspace/MSRV/facts/final integration pending.

Next:finish8240 native checks,isolated controls and actual portable gates,then
remaining sorts,transforms/lifting,kernel/CAS and consumers. No coverage percent.
[Evidence](../notes/wasm-topdown.md).
