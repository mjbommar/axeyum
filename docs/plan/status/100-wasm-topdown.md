# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**WIP, 2026-12-12.** All27 provider roles/29 crates remain in scope.
Active:wasm-array-evaluation-2026-12-12;branch agent/wasm/array-evaluation-2026-12-12.
Parent array repair8f7503831 and sequence model99f068ee8 remain frozen.

ADR8040 adds native admitted flat arrays across all36 scalar component pairs:
constant/copy/select/store/equality share scalar validation and the native
extensional rule,with cumulative storage,numeric,normalization and comparison
accounts. Owning FP/RMode sorts and promoted/algebraic values are preserved;
contradictory legacy semantic aliases decline. Native IR316PASS across12
nonempty binaries;all-target IR Clippy PASS. Binding345 and Rust1.88 WASM
check passed an earlier source within this phase;final-source refresh running.
Isolated guard controls and actual portable validation for8040 remain pending.
Typed JSON arrays are not exposed yet;nested/opaque arrays remain queued.

Parent ADR7840 native repair:IR303,binding345,Clippy and Rust1.88 target PASS.
Actual debug/release each30154Node/30154Chromium/430UI PASS;independent2497
product/40runtime/raw/glue/log/count/package audit PASS. Seven isolated native
array guard controls each kill1;28build/run calls,independent source/edit/log
and population audit PASS. No observed wrong solver verdict;old browser
positive array equality was rejected by original-model replay.

ADR7640 models:344 bindings;five isolated guards each kill1,audited. Corrected
fixture ea66 debug30150Node/Chromium+430UI independently audited;parent8f
both profiles now include models and fixture. ADR7540 constructors8215:
both profiles30083Node/Chromium+430UI and slot control independently audited.
Earlier export,strings,FP,CAS frames retained in notes. No deployment/parity claim.

Full workspace4a9697 retry3996 terminated-15;exact scope confirms24GiB OOM at
kernel stage,source2491files unchanged. Last printed L1 test in fresh process
under same24G cap:1PASS/2654filtered. Per-test demand versus accumulated process
state remains unestablished. Earlier16G OOM retained. No full workspace pass.
Current-source broad solver/workspace/MSRV/facts/final integration pending.

Next:final8040 native checks and isolated controls,then typed arrays,remaining
sorts,transforms/lifting,kernel/CAS and consumer workflows. No coverage percent.
[Evidence](../notes/wasm-topdown.md).
