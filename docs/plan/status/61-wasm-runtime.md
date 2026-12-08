# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-08; CON consumer work, user-directed).**
Full pure-Rust SMT-LIB dispatcher and ordered sessions replace scalar-only WASM.
Real debug WASM passes 32 shared checks under Node and Chromium: theory routes,
quantified UF/BV, models/values, scopes, assumptions, reset, cores, checked proof
output, command errors and zero-budget unknown. Existing QF_BV smoke passes.
CI now runs the broader Node suite. Browser page shares the exact cases.
IR library: 104 passed; broader workspace build found two missing test-module
clock imports, now repaired. Workspace library retry is running, not a pass
(tool session 48409; `/var/tmp/axeyum-wasm-workspace-lib.log`).
Next: finish regressions; fix native SMT-LIB optimization helpers discarding
SolverConfig before exposing optimization; audit CAS/kernel/evidence exports;
update playground and worker handling. [Review](../notes/wasm-runtime.md).
