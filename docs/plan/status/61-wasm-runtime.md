# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-08; CON consumer work, user-directed).**
Exposed full SMT-LIB/sessions/optimization, scalar and matrix CAS, checked
BigInt GCD, Lean import, CNF evidence and solver controls. Added native geometry
cofactor artifact replay with exact byte binding, depth/byte admission and
actual native report counts (ADR-2250). Scope is stated generator/saturation
identities, not prose interpretation or kernel admission.
Current debug/release WASM357 Node/Chromium checks; playground48;
binding28. Target debug/release clippy pass. Removed stale WASM proof refusals
for positive-universal BV residual/instance reconstruction; local search now
honors its timeout with the portable clock. Native quantified suites23 passed,
1 ignored; new zero-timeout test1 passed. Optimized rebuild passes warning-free.
Older debug native solver gate running, two failures reported; first retry passes.
Current optimized native solver gate running (2 threads/8G).
Geometry mutations each killed one intended test (verdict and exact-number
transport); all earlier controls remain recorded. Prior current native CAS
release2151 (11 ignored), CNF648, SMT-LIB/session136, string gates158 passed.
Optimized WASM build completed:357 Node/Chromium checks and48 playground
checks pass against current release output (12,954,010 bytes; gzip3,823,395).
Non-kernel workspace:5889 passed/15 ignored, before integer/geometry increments.
Journal now proves the16G workspace retry and kernel batch448 were OOM-killed;
previous SIGTERM observations were not test passes. First448 kernel tests were
preserved. Resume supervisor790584 uses40G/one thread, rechecks binary digest,
and has passed through batch1856 (at least1888 covered). Native binary predates CAS integer fixes.
Logs/manifests remain `/var/tmp/axeyum-wasm-kernel-*`; no full current aggregate
pass claimed. String SearchBudget and all3 solver callers now honor browser-clock deadlines;
node caps preserved. Native strings173 pass/1 ignored;2 propagation tests pass;
current debug WASM357 checks pass Node/Chromium, target clippy passes.
Next: rebuild optimized WASM and rerun required string front-door suites,
continue capability/recursion audits,
then finish required gate populations, including dispatch and differentials.
[Review and measurements](../notes/wasm-runtime.md).
