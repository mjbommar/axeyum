# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**WIP, 2026-12-12.** All27 provider roles/29 crates remain in scope.
Implementation:wasm-sequence-models-2026-12-12,agent/wasm/sequence-models-2026-12-12.
Sequence validation:wasm-smtlib-export-2026-12-12,frozen8215aa4ac.
Workspace validation:wasm-fp-arithmetic-ops-2026-12-11,frozen4a9697b89.

ADR7640 implementation adds generic sequence literals/variables over six scalar
sorts,balanced native construction,exact typed assignments and owning-sort model
projection. Generic aliases take precedence over String wire aliases so full
BV18 values survive. Embedded elements/helpers/vector slots are admitted.
Native IR assignment regressions reproduced valid empty Seq(Bool) rejection and
mixed Bool/Int acceptance. Owning-sort validation now occurs after vector
reservation and checks each element. Native IR157PASS;binding v2 343PASS,v3 344PASS.
V1 339PASS/3FAIL:two exact capability populations needed sequence cases;one
empty-sequence native replay failure. Failures retained,fixtures extended.
V2 Clippy caught test hex formatting;fixed. V3 Clippy45023 PASS.
Rust1.88 WASM target check34457 PASS. Five isolated controls prepared,not run. ADR remains Proposed while gates
are incomplete. Prospective67 new runtime assertions;no portable model pass.

ADR7540 flat constructors at8215:binding338/Clippy/MSRV target check PASS.
Debug wasm32 build+Clippy and actual30083Node/Chromium+430UI PASS. Independent
2493product/38runtime source,raw/glue/log/count/package audit PASS. Exact status
parser positive1/negative2 controls included. Prior measured export package
restored. Slot-control14136 terminal0:baseline1,mutant kills1;independent audit
PASS. Release build94136/runtime10856 pending. No deployment.

ADR7440 complete-query export at4a9697:SMT389,binding332,MSRV target PASS;
debug/release each29924Node/Chromium+430UI,independent audits PASS. Six isolated
wire controls and ten native admission controls independently audited. Logical
accounts are not heap/time caps. Earlier strings/FP frames remain in notes.

Frozen full workspace retry3996 at24GiB serial remains running. Older20358
solver2012PASS,workspace16GiB OOM during kernel;focused same-ceiling test1PASS.
No whole workspace pass. Current-source broad workspace/MSRV/fact replay/final
integration remain incomplete;earlier parallel-policy failure unresolved.

Next:finish model controls/portable gates,then remaining typed arrays/sorts,
transforms/lifting,kernel/CAS and consumers. No parity/coverage-percent claim.
[Evidence](../notes/wasm-topdown.md).
