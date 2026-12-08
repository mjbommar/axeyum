# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-08; CON consumer work, user-directed).**
Full pure-Rust SMT-LIB, sessions, exact box/lex optimization and 41 structured
CAS operations are exposed. Cancellable playground worker covers each mode.
CAS receipts preserve exact coefficients and replay normalization context;
native polygamma order overflow no longer certifies a false self-derivative.
CAS increment committed cc5e99b21. All three mutation suites completed exit0:
baselines 4/5/8; each deleted guard killed exactly one intended test.
New stateless `check_lean_export_json` independently admits in-memory exports,
returns byte digest, structural manifests and actual kernel axiom footprints.
No handles or partial failed-import state escape (ADR-2208).
New independent CNF model / text+binary DRAT / LRAT checking binds explicit
premises, evidence formats and digests; incomplete proof is unknown (ADR-2209).
Current real WASM: 176 shared Node/Chromium checks and 30 playground checks
passed. Binding: 18 passed. Dependency clippy passes. Earlier native CAS
release: 2,149 passed, 11 ignored; full solver release 2,007 passed; CNF 646.
Debug full solver had timing failures; workspace debug terminated143, not green.
Front-door release gate passed 158 tests across all five required suites.
SMT-LIB/session release gate68891 waits on the workspace artifact lock. Workspace
supervisor `/var/tmp/axeyum-wasm-workspace-release-run.py` runs with explicit
exit file/log. No aggregate pass claimed. Next: finish regression/dispatch
checks; finish evidence mutation, expose configuration and further CAS domains; finish CNF
recursion audit and comprehensive capability review. No blocker.
[Review and measurements](../notes/wasm-runtime.md).
