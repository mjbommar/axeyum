# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-08; CON consumer work, user-directed).**
Full pure-Rust SMT-LIB, sessions and exact box/lex optimization are exposed.
Playground uses a cancellable worker with verdict, session, optimization and
structured CAS modes. CAS exposes 41 catalogued operations with exact rational
strings, injective variable names and independently rechecked certificates.
Found and repaired native polygamma derivative-order saturation, which could
certify a false self-derivative. Calculus receipts carry their independently
replayed radical/half-angle normalization context (ADRs 2205–2207).
Latest real WASM: 143 shared checks passed in both Node and Chromium;
21 playground interaction checks passed. Native binding: 12 passed. Current
CAS release library: 2,149 passed, 11 ignored. Earlier full solver release:
2,007 passed; CNF: 646 passed. Debug full solver had three timing failures;
workspace debug terminated 143 during kernel tests, so no aggregate pass.
Dependency clippy, link checking and generated plan/ADR checks pass. Final
CAS mutation controls and front-door release gates are still running.
Next: finish current gates and commit CAS increment; expose in-memory kernel
import/checking and evidence/configuration APIs; finish CNF recursion audit
and remaining workspace/dispatch gates. No blocker.
[Review and measurements](../notes/wasm-runtime.md).
