# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-08; CON consumer work, user-directed).**
Exposed full pure-Rust SMT-LIB, sessions, box/lex optimization, 41 structured
CAS operations, in-memory Lean admission and explicit-premise CNF evidence.
CAS derivative-order and replay-context soundness repairs are committed;
all four CAS/evidence mutation controls pass (one intended kill per guard).
New `solver_json` exposes native budgets, switches, model preferences and
complete BV range policies, with exact u64 strings, strict validation and
replayable effective configuration (ADR-2210). Legacy functions share its
native response helpers. Cancellable playground worker covers every API.
Current WASM: 225 shared Node/Chromium checks and 36 playground checks pass.
Binding 20 tests, dependency clippy pass. Earlier native CAS release: 2,149
passed, 11 ignored; solver release 2,007; CNF 646. All five front-door suites
passed 158 tests. Debug solver timing failures remain a separate frame.
Workspace release661017 failed compiling WASM against its pre-evidence cached
Cargo dependency graph (missing direct axeyum_cnf extern); it is still waiting
for other build jobs. Current binding/WASM builds resolve the dependency.
Re-run aggregate after terminal state with stable manifest. SMT-LIB/session
release68891 waits on its artifact lock. No workspace aggregate pass claimed.
Next: finalize configuration increment; finish gates and CNF recursion audit;
expand remaining CAS domains and perform comprehensive capability review.
[Review and measurements](../notes/wasm-runtime.md).
