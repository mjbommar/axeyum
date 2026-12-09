# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-08; CON consumer work, user-directed).**
Exposed full SMT-LIB/sessions/optimization/configuration, scalar and matrix CAS,
checked BigInt GCD, Lean import, CNF evidence and exact geometry cofactor replay.
Added all native named Boolean AST/semantic operations, table/order admission,
normal forms and QMC with exhaustive transformation replay (ADR-2300).
Budgets bound rows/output nodes, not QMC workspace or wall time. UI and wire guide
include Boolean simplification. Geometry scope remains stated generator and
saturation identities, not prose or kernel admission (ADR-2250).

Current debug/release WASM395 checks pass Node/Chromium; playground52; binding33.
Host all-targets and target debug/release clippy pass. Boolean replay mutation:
baseline5, deleting guard kills exactly1. Earlier controls remain in notes.
Current native solver release2010 passed/0 failed; required full-feature string
front-door suites158 passed. Native strings173 passed/1 ignored;2 deadline
propagation tests pass. Earlier native CAS2151/11 ignored, CNF648 and
SMT-LIB/session136 passes remain qualified by their recorded source frames.
Current optimized web binary13,108,611 bytes (gzip3,850,974).

Current non-kernel workspace release gate running8G/two threads. Prior5889/15
ignored predates integer/Boolean changes. Earlier debug solver job143 is now
proved4G scope OOM, after two observed failures; first isolated retry passes,
heavy QF_UF debug retry running. Optimized full solver passes; no debug pass claim.
Kernel supervisor790584 live40G/one thread;2016/2655 covered through batch1984,
original binary predates CAS integer fixes. Logs/manifests retained under
/var/tmp/axeyum-wasm-kernel-*; no full current aggregate pass.

Z3 4.16.0 isolated temporary oracle installed; five required arithmetic
differential gates running (native-only library environment,4G/jobs2).
Next: finish running gates plus dispatch/current kernel coverage; continue
standalone capability, recursion and resource audit. No deployment/push done.
[Review and measurements](../notes/wasm-runtime.md).
