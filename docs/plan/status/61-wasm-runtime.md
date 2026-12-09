# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-09; CON consumer work, user-directed).**
Broad pure-Rust solver/session/optimization, structured CAS and evidence routes
are exposed. Statistics landed82a9e93f3; permutations b06a35bb0; direct checked
CNF e26a5bcb2; bounded polynomial normalization b975185f4. Full scope in notes.

Current increment adds 23 first-class FPS operations: arbitrary-precision
construction/arithmetic/calculus/shifts/composition, inverse/reversion, rational
expansion, recurrence unrolling and stored native certificate replay. Direct
BigRational decoding avoids the IR pool. Finite precision, unknown coefficients,
order-zero derivative and full-u32 shifts are explicit. Producer revalidation
binds actual source/output/precision; stored data retains all metadata and exact
coefficient populations. Admission covers order/count/raw width/nominal work and
target vector addresses. No native sources/dependencies changed.

Current host94/all-target clippy pass. Actual debug/release WASM builds/target
clippy pass; Node/Chromium3071 each and UI97 each, both profiles. Mutation
baseline6 passes; each of9 deletions kills exactly1 test, including real inverse
source comparison, publication binding, stored acceptance and noncanonical tail.
Formatting, JS syntax, ADR index and links pass. Release web14,298,653 bytes;
gzip(mtime0)4,139,811 bytes; SHA256
0fbb6ff0ef2cd035d7b9004863e1d6253b447e0c4cdfbb166d42720f4f204130.
Playground package matches; glue target/wasm-fps-{debug,release}-{node,web};
current receipt prefix/var/tmp/axeyum-wasm-fps-bound-.

Fresh current-context workspace supervisor1637994 (tool28192) is RUNNING after
its predecessor finished. Driver/log/source/receipt prefix is fps-bound-workspace
under/var/tmp/axeyum-wasm-. It derives25 populations from Cargo and validates
unchanged Rust/manifest fingerprint
bfeeacb2b4de950baff119f3da6647e6e3c9be7a0c4ac5d2c96b0a76ad716d48.
FREEZE Rust/manifest edits until terminal; documentation edits are fine. No
restart on an observation timeout. Earlier workspace frame predates the final
source-context helper; do not report it as this run's result.

Kernel supervisor1410676 remains live: 70 valid batches/2240 of2655 authority
names, independently audited against binary --list/hash/logs. Preserve one40G
job and prefix/var/tmp/axeyum-wasm-kernel-normalization. Native fingerprint
251c6809f5cb6675234367a3a371b3466e71f08e642babdde70194a5e20f08fd.

Next: finish current workspace/audit kernel; extend FPS sequence/analytic,
wide statistics/groups and incremental CNF; bound remaining rational/group/
checker/elimination/cloning/pool routes. [Measurements](../notes/wasm-runtime.md).
