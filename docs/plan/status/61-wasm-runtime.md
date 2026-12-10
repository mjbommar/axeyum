# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM expansion (`WIP`, wasm-runtime, 2026-12-10; user-directed).**
Broad objective active. Exact source/binary frames and failures:
[notes](../notes/wasm-runtime.md). No completion or measured speedup claim.

Primary group9 baseline12c12f365 passed native, host, controls, both WASM
profiles and broad/kernel/minimum gates. Later arithmetic-reference and kernel
proof-sharing fixes need fresh primary broader validation. Primary pkg unchanged.

Center/conjugacy isolated native/host, controls, both profiles, broad/minimum
and kernel2654/0/1 each PASS. Derived native/host, controls, both profiles,
workspace6133/0/15, solver/minimum PASS; fresh kernel absent.
Normality native/host/controls/full libraries, both profiles Node7672/Chromium7672/
UI225 independently audited PASS onf50e4d56. Workspace6140/0/15, solver2010/0/0
and minimum26libs/952units PASS; broad terminal0. Fresh kernel remains gated.
Normal closure native4/host3, both Clippy,5controls, CAS2246/0/11/host175,
both profiles Node7730/Chromium7730/UI234 independently audited PASS onf12f22a6.
Workspace6147/0/15 and solver2010/0/0 audited on1a939eec; broad PID3078915
minimum compilation pending. Earlier failures retained.

Sylow subgroup3/0/0 and count6/0/0 independently audited; count298453a8/fc26044b.
Isolated WASM2ebc08a0a has codec, three host tests, runtime/UI/docs and eight
controls; syntax/320suite anchors PASS. Followup PID3136277/session80864 native
Clippy PASS; host focus3/0/0 audited on80c88160/3aa5df8e. Actual WASM, controls,
full library/broad/kernel gates still pending.

Aggregatev11 terminal1 at constant canonicity. Kernel sharing9c81c6351 passes
focused11/0/0 and checker28. Current projection e6484d85:5080decls/83constants.
All83/32carriers adjudicated; zero findings, unit32/19controls PASS. Registry is
declarative, not new mathematical proofs. V12 PID3161919/session63667 submitted
under40G serialization; no aggregate pass. Derivedv8 ran zero batches;
normalityv5/closurev1 exited1 before builds at v11 prerequisite.

Next: finish validation, refresh integration audit preserving primary repairs,
integrate only after required gates, and continue the full
[exposure review](../../research/11-design-review/2026-12-09-wasm-capability-exposure-review.md).
All candidate source frames remain frozen; earlier primary broader frames historical.
