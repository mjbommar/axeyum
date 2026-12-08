# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-08; CON consumer work, user-directed).**
Exposed full SMT-LIB/sessions/optimization, scalar and matrix CAS, checked
BigInt GCD, Lean import, CNF evidence and solver controls. Added native geometry
cofactor artifact replay with exact byte binding, depth/byte admission and
actual native report counts (ADR-2250). Scope is stated generator/saturation
identities, not prose interpretation or kernel admission.
Current WASM355 Node/Chromium checks; playground48; binding28; clippy pass.
Geometry mutations each killed one intended test (verdict and exact-number
transport); all earlier controls remain recorded. Prior current native CAS
release2151 (11 ignored), CNF648, SMT-LIB/session136, string gates158 passed.
Optimized WASM build completed:355 Node/Chromium checks and48 playground
checks pass against release output (12,931,511 bytes; gzip3,808,993).
Non-kernel workspace:5889 passed/15 ignored, before integer/geometry increments.
Journal now proves the16G workspace retry and kernel batch448 were OOM-killed;
previous SIGTERM observations were not test passes. First448 kernel tests were
preserved. Resume supervisor790584 uses40G/one thread, rechecks binary digest,
and has passed through batch800 (at least832 covered). Native binary predates CAS integer fixes.
Logs/manifests remain `/var/tmp/axeyum-wasm-kernel-*`; no full current aggregate
pass claimed. Next: continue capability/recursion and release-artifact audits,
then finish required gate populations, including dispatch and differentials.
[Review and measurements](../notes/wasm-runtime.md).
