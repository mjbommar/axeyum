# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-09; CON consumer work, user-directed).**
Broad pure-Rust solver/session/optimization, structured CAS and evidence routes
are exposed. Full scope and remaining-family inventory are in notes.

Native normalize_with_limits now orchestrates existing polynomial arithmetic
under explicit per-call nodes/depth, completed-term, term-work and nominal clone
admission. WASM symbolic normalize uses strict configurable profiles. Practical
binomials, cancellation and full-u32 variable powers remain available; closed
rational normalization retains its wide evaluator. Original native normalize
and its other callers remain unchanged. No ambient state or failure sentinel.

Current gates: native focused5, WASM host76; native CAS/WASM all-target clippy;
WASM debug/release builds and target clippy. Actual Node/Chromium1653 checks
and UI84 pass in both profiles. Eight guard mutations each kill exactly1 test.
Workspace excluding kernel:5958 passed/0 failed/15 ignored,25 library binaries
(21 nonempty/4 zero-library populations), including CAS2161 and solver2010.
Native trust registry1288 signatures (151 certified-signature/111 checker/
1026 other), not a kernel-proof or WASM-coverage census. Formatting, JS syntax,
ADR index and links pass. Release web13,760,129 bytes; deterministic gzip
4,023,879 bytes; SHA256
aede3f4d9c41fe0a134f421e6d1d894faa8a98bc9175eff22b6d2b80e3816580.
Playground package matches; glue target/wasm-poly-{debug,release}-{node,web}.

Fresh kernel supervisor1410676 is live; first32-name batch passed. One40G
runtime reserved; do not restart or overwrite its isolated binary. Prefix
/var/tmp/axeyum-wasm-kernel-normalization holds driver, manifest, source hashes,
logs and terminal exit receipt (only when terminal). Authority2655 names.
Native source fingerprint251c6809f5cb6675234367a3a371b3466e71f08e642babdde70194a5e20f08fd
was independently revalidated. Prior CRT2654 passed/0 failed/1 ignored is a
completed PRE-NORMALIZATION gate, not current evidence for this changed graph.

Next: audit fresh kernel completion; review other CAS normalization callers,
elimination, rendering/other clones and persistent pools; expose remaining
useful native families (direct CNF, groups, algebra/analytic). Scoped admission
and linkage do not imply full heap/CPU caps or full coverage.
[Review and measurements](../notes/wasm-runtime.md).
