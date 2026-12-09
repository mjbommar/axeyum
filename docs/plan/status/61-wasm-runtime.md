# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-09; CON consumer work, user-directed).**
Broad pure-Rust solver/session/optimization, structured CAS and evidence routes
are exposed. Direct checked CNF search landed e26a5bcb2; bounded polynomial
normalization b975185f4. Full remaining scope and source audits are in notes.

Current increment adds native permutation primitives, disjoint-cycle
construction, composition/inverse, cycles/parity/order, point application and
full-u64 powers. Strict degree/nominal point work admission and target-address
checks precede native construction. Raised maximum profiles that reproduced a
WASM vector-capacity trap now decline; the instance remains usable. Computed
results make no proof claim. No native sources/dependencies changed.

Host debug/release: 84 each; all-target clippy passes. Actual WASM debug/release
builds/target clippy pass; Node/Chromium 2201 each and UI 91 each, both profiles.
Runtime checks all 34 permutations through degree 4, all 36 S3 products,
independent parity/order/power references and large exact orders/overflow.
Mutation baseline 5 passes; each of 3 guard deletions kills exactly one test.
Pre-address workspace: 5965 passed/0 failed/15 ignored; its WASM 83 is superseded
by current WASM 84 above. The unchanged 24 native library populations excluding
kernel/WASM passed 5882/0 failed/15 ignored (20 nonempty/4 zero-library).
Formatting, JS syntax, ADR index and links pass. Release web 13,871,716 bytes;
deterministic gzip 4,048,153 bytes; SHA256
f7bc662a132ccf1cc1c9577c32f126663eedcbc4886bed849465efc05837cec6.
Playground package byte-matches release; glue target/wasm-permutation-
{debug,release}-{node,web}. Current log prefix includes permutation-address-.

Normalization-frame kernel supervisor1410676 remains live: 20 valid batches,
640/2655 authority names covered. Binary hash/actual --list/completed names
independently audited. One40G runtime reserved; do not restart/overwrite it.
Prefix/var/tmp/axeyum-wasm-kernel-normalization holds driver, manifest, source
hashes, logs and exit only when terminal. Native source fingerprint
251c6809f5cb6675234367a3a371b3466e71f08e642babdde70194a5e20f08fd.
Prior CRT2654/0 failed/1 ignored is PRE-NORMALIZATION historical evidence.

Next: audit kernel completion; bound rational/group construction/checker work,
elimination/rendering/clones/persistent pools; expose statistics, incremental
CNF/assumptions and useful groups/algebra/analytic APIs. Scoped admission and
linkage do not imply full heap/CPU caps or full coverage.
[Review and measurements](../notes/wasm-runtime.md).
