# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**WIP, 2026-12-12.** All27 provider roles/29 crates remain in scope.
Implementation:wasm-array-admission-2026-12-12,agent/wasm/array-admission-2026-12-12.
Sequence model controls:wasm-sequence-models-2026-12-12,frozen99f068ee8.
Model runtime fixture:wasm-sequence-model-fixture-2026-12-12,frozenea66cd664.

ADR7840 repairs native array evaluation before typed JSON exposure. Five
regressions reproduced finite Bool/BV1 equality failures,FP/RMode component
metadata loss,and a valid257-bit index panic. Ground equality now checks
pointwise values plus finite coverage;constant arrays retain owning sorts and
wide keys use generic storage. Missing opaque carrier context declines unless
represented points or nonempty constant domains decide the result.
Native IR303PASS across11 nonempty test binaries,including10 new array tests.
WASM bindings345PASS,IR/WASM all-target Clippy PASS,Rust1.88 WASM target check
PASS. Existing compiled99f browser array equality returned model-replay error;
new native binding regression covers4 polarities/completeness cases. No observed
wrong solver verdict. Seven isolated controls prepared,not run. Prospective full
runtime30154=30150+4;current array repair not yet browser-validated. Admitted
array copying/operations and typed JSON arrays remain pending.

ADR7640 sequences:344 native binding tests at99f;five isolated guards each kill1,
20build/run calls;independent4-file source/edit/log/population audit PASS.
Debug model runtime ea66:actual30150Node/Chromium+430UI PASS,independent2494
product/39runtime/raw/glue/log/count/package/reuse audit PASS. Sole fixture fix
maps documented {node,value};compiled99f Rust unchanged. Release model gate
remains pending;this frame does not cover the new array repair.

ADR7540 flat constructors8215:debug/release each30083Node/Chromium+430UI,
independent combined audit PASS;slot control baseline1/mutant kills1,audited.
Earlier export,strings,FP,CAS frames remain in notes. No deployment/parity claim.

Full workspace4a9697 retry3996 terminated-15;exact scope confirms24GiB OOM at
kernel stage,source2491files unchanged. Last printed L1 test in fresh process
under same24G cap:1PASS/2654filtered. Per-test demand versus accumulated process
state remains unestablished. Earlier16G OOM likewise retained. No full workspace
pass. Current-source broad solver/workspace/MSRV/facts/final integration pending.

Next:array controls and portable gates,then admitted arrays and remaining typed
sorts,transforms/lifting,kernel/CAS and consumer workflows. No coverage percent.
[Evidence](../notes/wasm-topdown.md).
