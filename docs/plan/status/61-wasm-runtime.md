# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-09; CON consumer work, user-directed).**
Broad solver/session/optimization, CAS and evidence routes exposed. Sequence
361b6c81e; positive factor support f6eba0df3. Full scope/receipts in
[notes](../notes/wasm-runtime.md).

Current prerequisite: analytic machine conversions never intern wide values.
Shared checked conversion covers polynomial coefficients/root endpoints and
optional amplitude cross-checks. Preserve BigRational root fallback; count all
roots inside a strict Cauchy bound. Factorization removes scalar content at
full width before narrowing its monic shape. ADR3200 records the contract.
No direct analytic WASM API exposed yet.

Process-isolated control covers native boundaries, wide numerator/denominator
declines, wide root coefficients/endpoints, scalar-wide radii and wide amplitude
production/replay with unchanged pool population. Analytic63/amplitude43 pass;
current all-target CAS Clippy passes. Frozen-frame mutation baseline63 passes;
restoring promotion kills exactly1 intended test (tool56815 completed).
First mutation attempt was unmeasurable (nested summaries); recorded, not counted.

FROZEN current gates: workspace1871696/tool46324, prefix
/var/tmp/axeyum-wasm-analytic-machine-bound-workspace; source
b4a5bd23e60d830b7abbf6a44fdf112cc5831d704104c0b053ff55b71e634d7e.
Kernel1871745/tool80489, prefix/var/tmp/axeyum-wasm-kernel-analytic-machine-bound;
native source09f4f242811b15fc85474a22389dd2fee132d4b8bd9562012420fe77b5295334.
Reserve one40G kernel runtime after compilation. Auditors tools2056/48429 wait
on exact supervisors and require actual names/hashes/unchanged sources.
Target1873240/tool39466 waits for workspace success, then validates both WASM
profiles/Node/Chromium/UI and restores release playground; prefix
/var/tmp/axeyum-wasm-analytic-machine-bound-target.

No Rust/manifest edits until workspace+target terminal; native kernel/CAS/IR/arith
freeze lasts through kernel completion. Earlier unsuffixed broad jobs were
intentionally stopped for the known Clippy correction, not a timeout. Prior
radius-support workspace/kernel passes are historical for this source frame.

Formatting, links and generated-index checks pass.

Next: finish current gates; expose full analytic evidence with actual
sample products, factor-degree/multiplicity and root-work admission. Preserve
finite-sample labels. Retain wide statistics/groups, incremental CNF and all
remaining rational/group/checker/elimination/cloning/pool routes.
