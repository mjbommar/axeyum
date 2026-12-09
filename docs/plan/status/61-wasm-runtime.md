# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-09; CON consumer work, user-directed).**
Broad solver/session/optimization, CAS and evidence routes exposed. Sequence
361b6c81e; factor support f6eba0df3; non-pooling machine paths30b5d9691.
Full scope/measurements in [notes](../notes/wasm-runtime.md).

Current increment adds analytic_series: native radius, coefficient-asymptotic
and dominant-pole amplitude producers, plus complete replay and standalone
factor bounds. Codecs retain every native field. Publication binds function
and sample population; resource admission covers actual/derived shapes, powers,
indices, raw/native values and nominal work. Asymptotic samples stay sampled
with finite-n assurance; native radius/amplitude checks are not kernel admission.
ADR3250 and API/playground docs preserve these claim boundaries.

Host106/all-target Clippy pass. Debug/release WASM builds/target Clippy pass;
Node/Chromium3366 each and UI106 each, both profiles, pass. Independent JS
references check exact quantities and scope. Mutation baseline7 passes; each
of8 deletions kills exactly1 intended test. Current workspace5990/0/15 across25
audited Cargo-authority libraries; source
539276e92345a21c399badb8e4f4a8fec630bd6a64a10def61684c73117ca3f9.
Prefix/var/tmp/axeyum-wasm-analytic-. Release15,090,943 bytes/gzip4,348,876; SHA
8e3dbe5247e179eded7e0d27221786c9e6116a3a8d9492bde6d1e0987917ed46.
Formatting, syntax, generated-index and link checks pass.
Playground release package matches; prior machine-bound workspace/target gates
also completed before WASM integration, as recorded in notes.

Native kernel1871745/tool80489 remains RUNNING, prefix
/var/tmp/axeyum-wasm-kernel-analytic-machine-bound; native source
09f4f242811b15fc85474a22389dd2fee132d4b8bd9562012420fe77b5295334.
Last independent audit62 batches/1984 of2655 names,1983/0/1, actual --list,
individual logs/ranges, binary hash and sources match. Preserve one40G runtime
and isolated artifact; full auditor tool48429 waits for terminal success.
NO native kernel/CAS/IR/arith Rust or manifest edits until it completes. WASM
source freeze lifted after current workspace/target completion. No duplicate
kernel run or restart from observation timeout.

Next: finish/audit native dependency gate, then
continue wide statistics/groups, incremental CNF and all remaining rational/
group/checker/elimination/cloning/pool routes.
