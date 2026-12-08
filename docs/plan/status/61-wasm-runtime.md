# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-08; CON consumer work, user-directed).**
Exposed full SMT-LIB, sessions, box/lex optimization, 41 CAS operations,
in-memory Lean admission, CNF evidence and typed native solver configuration.
Exact integers, actual kernel footprints, independent replay and explicit
unknowns cross the boundary. Four CAS/evidence mutation controls pass.
Current stack audit reproduced a 20,000-depth OR collector overflow with a
256 KiB stack (the repo's 16 MiB default hid it). Replaced both OR collectors,
private parity collection and XOR extraction traversal with explicit stacks,
preserving order, inversion and cutoff semantics (ADR-2211). Three depth tests
pass; CNF library/tests clippy pass. Full current CNF suite:648 passed.
Current rebuilt WASM: 226 shared Node/Chromium checks pass; earlier playground
36 checks. Binding20, dependency clippy passed before this CNF-only repair.
SMT-LIB/session release gates passed102+34; five front-door suites passed158.
Earlier native CAS release2149 (11 ignored), solver release2007, CNF646.
Workspace retry696267 is live in kernel tests; its compiled CNF population646
predates this repair. No final current-tree aggregate pass claimed. Preserve
first workspace failure101 and its pre-evidence dependency graph separately.
Next: finish remaining gates; complete remaining reachable
recursion audit, expand CAS domains and perform final capability/gate review.
[Review and measurements](../notes/wasm-runtime.md).
