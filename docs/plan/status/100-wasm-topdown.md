# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**WIP, 2026-12-12.** Full migration across all27 provider roles remains active.
Implementation:wasm-sequence-models-2026-12-12,branch agent/wasm/sequence-models-2026-12-12.
Sequence validation:wasm-smtlib-export-2026-12-12,frozen8215aa4ac.
Workspace validation:wasm-fp-arithmetic-ops-2026-12-11,frozen4a9697b89.
Old workspace gate:wasm-topdown-implementation-2026-12-11 atcf60f7a62.

ADR7440 query_json export_smtlib:complete original typed query,assertions and
assumptions,digest/roles,canonical symbol/function/sort maps and resource caps.
ALL header;serialization only,no verdict/kernel admission. Same-name native
identities preserved;native16 Boolean model interpretations replay correctly.
Native SMT389,binding332 and all-target Clippy PASS. Rust1.88 WASM target check
PASS(typechecking only). Arbitrary native quantifier/datatype writer semantics
remain unverified;current typed source has no such builders.

Export portable v2 at4a9697b89:debug/release builds+target Clippy PASS;each
29924Node/Chromium+430UI PASS. Independent2491selected product/37runtime file,
aggregate/raw/both-glue/controller/stage-log/exit/count/package audit PASS.
Debug restored prior measured package;release installed local measured package.
First debug v1 failed stale4-method catalog;exact5-method fixture corrected,
only selected product change;count unchanged. Failed logs retained.
No push/deployment claim.

Export wire and admission mutation controls independently audited;details in notes.
Logical resource accounts are not heap/time caps.

Earlier strings/FP/model frames recorded in notes. Required frontdoor158PASS;
release full solver2012+frontier12PASS historical scopes. Driver20358 later
full2012PASS285.03s;workspace terminated143 during kernel tests,no full summary.
Exact scope journal confirms16GiB OOM;resource audit retained. Last kernel test
isolated under same16G ceiling:1PASS/2654filtered118.09s;cause of demand still
unestablished. Full workspace retry3996 at24GiB,serial,all lib tests,locked source
4a9697b89 running. Earlier8G OOM/parallel-policy failure also unresolved. Full
workspace/MSRV/fact replay/final integration gates incomplete.

ADR7540 flat scalar sequences:empty/unit/concat/length,six scalar sorts,
String-alias wire distinction and retained-slot admission. Native338 and
Clippy PASS;Rust1.88 WASM target check PASS. Portable debug/controller71720+72532 and slot control14136 running.
ADR7640 proposes owning-sort sequence models;implementation pending.

Next:generic sequence variables/models,arrays,transforms and lifting,kernel/CAS/
consumers and final gates. No whole-stack parity or coverage-percent claim.
[Evidence](../notes/wasm-topdown.md).
