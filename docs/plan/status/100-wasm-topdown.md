# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**WIP, 2026-12-12.** All27 provider roles/29 crates remain in scope.
Active:wasm-compound-equality-2026-12-12;agent/wasm/compound-equality-2026-12-12.
Typed arrays:wasm-typed-arrays-2026-12-12 frozen d3cb28ac9 for portable/controls.

ADR8440 proposed:native compound Eq now uses owning term/field sorts and shared
array extensional comparison policy. Before4 probes:1scalar positive PASS,
3compound congruence failures(Seq/DT algebraic Real aliases,DT array field).
No observed wrong solver verdict. New comparator preserves FP/RMode owning
semantics,recursive fields and different constructors;bad arity/constructor
metadata declines. Admitted Seq Eq returns a Boolean through admitted scalar
comparisons rather than legacy fallthrough. Native IR325PASS across13 nonempty
binaries,including8compound tests and1numeric-quota unit;IR all-target Clippy
PASS. Binding/MSRV/portable and isolated controls for8440 still pending.
Datatype/nested compound admission and typed declaration formats remain queued.

ADR8240 d3:typed flat array construction/select/store,owning sorts,ordered
model overrides,source binding and original replay. Binding351,all-target
Clippy,Rust1.88 target PASS. Actual debug30383Node/30383Chromium/430UI PASS;
independent2501product/41runtime/raw/glue/log/count/package audit PASS. Release
build live. Four boundary controls v2 live;first guard built and killed1. v1
wrong-package baseline ran0 and was correctly rejected,not evidence. No full
8240 control/release pass yet. Prospective total30383=30154+229.

ADR8040 fa4:IR316,binding345,Clippy/MSRV PASS;six isolated guards each kill1,
24calls independently audited. ADR7840 parent8f:both profiles each30154Node/
Chromium+430UI,independent source/artifact audit PASS;seven controls each kill1,
28calls audited. Sequence models/fixture and constructors included in8f runtime;
earlier export/strings/FP/CAS evidence retained. No deployment/parity claim.

Full workspace4a retry:24GiB kernel-stage OOM,source2491files unchanged. Last
printed L1 test fresh process under24G:1PASS/2654filtered. Per-test demand versus
accumulated state unestablished. Earlier16G OOM retained. No workspace pass.
Current-source broad solver/workspace/MSRV/facts/final integration pending.

Next:finish d3 portable/controls and8440 native/admission controls,then remaining
sorts,transforms/lifting,kernel/CAS and consumers. No coverage percent.
[Evidence](../notes/wasm-topdown.md).
