# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**WIP, 2026-12-12.** Full migration across all27 provider roles remains active.
Active implementation:wasm-smtlib-export-2026-12-12(branch agent/wasm/smtlib-export-2026-12-12).
Frozen gate source:wasm-topdown-implementation-2026-12-11 atcf60f7a62.
Portable validation:wasm-fp-arithmetic-ops-2026-12-11 ate81a1d04c,frozen.

ADR7440:new query_json export_smtlib exports complete original typed query,
assertions+assumptions,digest/roles and canonical symbol/function/sort mappings.
Native identities survive same-name user/internal namespaces. ALL header;
serialization only,no verdict or kernel admission. Typed input has no quantifier/
datatype builders; arbitrary native writer semantics remain unverified.
Native SMT389 and binding332 PASS. Native16 Boolean interpretations preserve
model semantics. Binding v1 330pass/1fail assumed parser assertion count1 for
Seq declaration; parser adds canonical well-formedness fact. Test now verifies
source syntax count1 and exact packed assertion count2; v2 all332PASS.
Clippy v2/v3 all-target PASS. Shared export module65 focused Node checks PASS on actual debug artifact.
Portable debug build+target Clippy PASS. Full debug v1 Node FAILED at older
4-method catalog expectation;exact 5-method expectation fixed in active tree,
count unchanged. V2 frame prepared at4a9697b89;release build18631 PASS,wire74479 live.
Rust1.88 WASM target check52903 PASS;broader MSRV gates remain separate.
Preexecution2491 selected product/37runtime hashes,expected29924+430UI per profile.
Merge hygiene available checks PASS;kernel checks skipped/unanswerable,pins no subject.

Native admission cf60:SMT387,Clippy,binding328 PASS. Ten isolated guard controls
42153 terminal0,26build/run logs; each focused mutant kills1. Independent exact
source/edit/log/population audit PASS atcf60. Canonical/wire controls still next.
Logical resource accounts,not allocator/time guarantees. Earlier native export
checkpoints0f0981645/761b6b2fe/a11f10658/87f39889e recorded in notes.

Measured strings e0a9:debug/release each29859Node/Chromium+430UI PASS;
independent2486 product/36runtime audit PASS. Earlier FP/model frames in notes.
Required frontdoor suites158PASS; release solver2012+frontier12 PASS historical
frames. Driver20358 later full2012PASS285.03s,workspace release still compiling
in frozen old tree; newer canonical/wire source not covered. Earlier8G OOM and
parallel policy failure remain historical unresolved limitations.

Next:freeze/export portable builds+runtimes+independent audits and wire controls;
remaining sorts/transforms/kernel/CAS/consumers and integration. Workspace/MSRV/
fact replay/final gates incomplete. No push/deployment/full parity/percent claim.
[Evidence](../notes/wasm-topdown.md).
