# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-08; CON consumer work, user-directed).**
Full SMT-LIB/sessions/optimization/configuration; scalar/matrix/Boolean/prime-field
CAS; checked BigInt GCD; Lean, CNF and exact geometry evidence are exposed.
Added arbitrary rational input and typed literal-pool declines (ADR-2400).
Native eval_wide and numeric matrix solve/product opt in; legacy checked routes
stay bounded (ADR-1702). Wide computation: evaluation, closed normalization,
transpose and rational product/solve/inverse. Other fragments return explicit
range unknown before integer-only accessors. No global promotion/theorem claim.

Current debug/release WASM507 checks pass Node/Chromium; playground60; binding47.
Host all-targets, native CAS tests and target debug/release clippy pass. Range
mutation baseline32; deleting guard kills1. Explicit wide arithmetic seeds8
zero/24 defined; matrix seeds4 singular/4 invertible. Native CAS full2154/11
ignored plus4 current opt-in controls cover current2155 population. Registry
151 certified remains unchanged. Release web13,308,802 bytes/gzip3,899,548.

Solver opt-level1/debug assertions on2010 passed (pre-wide-CAS frame); earlier
full release2010, string158, Z3 five-suite20 passes retained. The unoptimized
UF retry still times out600s; its tight-budget phase passed. Old4G debug full
run was scope OOM, not a gate pass. Current non-kernel workspace release8G/two
threads terminated143: cgroup OOM in solver (8,329,472kB anon RSS), not a pass.
Previous5905/15 ignored is Boolean frame.

Old kernel finished2654 passed/1 ignored, old dependency frame. Binary archived
with SHA. Fresh kernel compile and2655-name collection pass; supervisor981901
runs40G/one thread,32-name batches, digest checked. Covered352 so far; logs and
manifest under /var/tmp/axeyum-wasm-kernel-current-*. No full current aggregate.

Retries: workspace excluding solver4G/serial; solver12G/serial; dispatch4G.
Next: finish running workspace/kernel plus dispatch gate; review bounded GF(2),
then continue standalone
capability, proof reconstruction and recursion/resource audits. Wide arithmetic
is explicit and partial, not a replacement objective for the full WASM goal.
[Review and measurements](../notes/wasm-runtime.md).
