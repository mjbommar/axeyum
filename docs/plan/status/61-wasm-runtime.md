# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-08; CON consumer work, user-directed).**
Full pure-Rust SMT-LIB, sessions and exact box/lex optimization are exposed.
Fixed optimization config loss and invalid lex continuation. Playground now
uses a cancellable worker with model/proof/optimization display. Real WASM:
42 shared Node/Chromium checks pass; 16 playground interaction checks pass.
Wide-query probes found and repaired an unbounded preprocessing cost lowering
and a recursive CNF AND-tree stack overflow (ADRs 2202–2204). Original wide
product now gets a replayed SAT witness; the bounded variant returns encoding
budget unknown, preserving both capability and resource classification.
Focused native: 5 optimizer tests, 4 binding tests, 1 cost-probe test passed.
Broader gates are NOT green: SMT-LIB sweep had a Float128 FMA timeout (and a
now-corrected stale wide-query expectation). Full solver session 56921 is still
running with a UF timeout test failure; workspace session 48409 terminated
with exit 143 during kernel tests (not a pass). Current CNF library: all 646
tests passed, including the 20,000-depth regression. Logs `/var/tmp/axeyum-wasm-{solver-lib,workspace-lib,cnf-lib}.log`.
Next: resolve gate failures, finish CNF recursion audit and remaining required
front-door/dispatch gates, then expose CAS/kernel/evidence/configuration APIs.
[Review](../notes/wasm-runtime.md).
