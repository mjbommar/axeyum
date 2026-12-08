# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-08; CON consumer work, user-directed).**
Exposed full SMT-LIB, sessions, optimization, scalar CAS, Lean admission, CNF
evidence and typed solver controls. Added 24 matrix-domain operations with
exact row-major entries, explicit zero shapes and adjustable cell/axis/workspace
admission (ADR-2212). Results remain computed; property flags mean recognized,
not refuted. Runtime reconstruction caught and corrected LU tuple labeling.
Current WASM:262 shared Node/Chromium checks; playground40; binding22 pass.
Dependency clippy passes. Stack repair18a949266: CNF648, constrained depth3,
CNF lib/test clippy passed. Prior SMT-LIB/session102+34, string gates158,
CAS release2149 (11 ignored), solver release2007 passed. Four mutations pass.
Workspace retry exited-15 (SIGTERM) in kernel tests, with no final summary.
Termination cause is unestablished; no workspace aggregate pass claimed.
Non-kernel workspace release supervisor724685 is running separately. Kernel
supervisor726797 derives 2655 exact names from the compiled binary and runs
32-test batches, validating counts and preserving logs/results; first64 passed.
Sources/logs: `/var/tmp/axeyum-wasm-{workspace-nonkernel,kernel-partition}*`.
Next: commit matrix increment; finish gate populations and remaining reachable
recursion/capability audit; expand remaining native CAS domains as warranted.
[Review and measurements](../notes/wasm-runtime.md).
