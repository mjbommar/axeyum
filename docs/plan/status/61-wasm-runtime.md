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
Workspace6147/0/15 and solver2010/0/0 audited on1a939eec; minimum26libs/952units
PASS and broad terminal0. Earlier failures retained.

Sylow v1 native/host Clippy, host3, CAS2252/0/11 and host178 PASS; actual
binaries retained. Test-only scalar congruence coverage added in3e7ce0bb7;
production prefix unchanged. Fresh36150e94 native6/0/0 and native Clippy PASS;
fresh host3/CAS2252/0/11/host178 and both Clippy independently audited PASS.
Nine scratch controls PID3194636 running. Old Sylow target retired before
builds; combined target-v2 PID3206758 and broad-v2 PID3207201 now queued.
Combined sourceb4d3d306b preserves primary repairs; registry scanner fix passes
28tests/11controls, floor162. Combined followup PID3202758 runs onb418b6ee; kernel validation waits
for fresh followup/aggregate (fe972f9c dependencies). No runtime/broad/kernel pass yet.

Aggregatev12 terminal1 at footprint-number gate: imported route-assumption
count was read as declaration total; exported @ name was missed. Supports
now explicitly name8 declarations; footprint/proof/status arrays unchanged.
Classifier regression14tests,8controls, fact validator and anchors PASS.
V13 PID3211040/session18682 running; no aggregate pass. Combined native6 and
native Clippy PASS; wide-statistics8controls baseline11/killed1 each PASS.
Kernel-v2 PID3211182 waits for combined followup/mainv13; v1 cannot pass v12
prerequisite. Earlier missing branch kernel frames remain missing.

Next: finish validation; audit-v5 covers39 paths/control merge; recheck heads,
integrate only after required gates, and continue the full
[exposure review](../../research/11-design-review/2026-12-09-wasm-capability-exposure-review.md).
All candidate source frames remain frozen; earlier primary broader frames historical.
