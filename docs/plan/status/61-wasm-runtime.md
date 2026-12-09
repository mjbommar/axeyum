# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-08; CON consumer work, user-directed).**
Full SMT-LIB/sessions/optimization/configuration; scalar/matrix/Boolean/prime-field
CAS; checked BigInt GCD; Lean, CNF and exact geometry evidence are exposed.
Arbitrary rational/opt-in exact routes landed6cf00a267; GF(2) dual-checked Rabin
receipts a9462c64f; native CRT overflow repair765d58da1; number-theory producer/
checker pairs8a49915e7. No native arithmetic/kernel change after that repair.

Canonical GF(2) artifacts added (ADR-2550):encode/check preserve native format,
fixed-width hex words, exact statement/shape, raw UTF8 bytes and both checkers.
Encoding binds the question; optional receipt projection reuses general GF(2).
Byte/label/arithmetic/output limits explicit; no hard total heap/time claim.
Current host58 and all host/target clippy/builds pass. Actual debug/release
Node/Chromium1475 and UI72 pass. Mutation baseline7; guard deletion kills1.
Release web13,717,144 bytes/gzip4,008,354; exact digest and fixture SHA in notes.

Current workspace excluding kernel passed5935/0 failed/15 ignored,25 binaries:
21 nonempty,4 with0 library tests (machine/evidence/property/macros; integration
scope separate). Includes binding58, solver2010 and CAS2156. No old-frame
substitution for this current non-kernel aggregate. Dispatch12 passed pre-CRT;
frames comparable,4 advisory; no baseline raised.

PRE-CRT kernel completed2654 passed/1 ignored,83 valid batches, exit0. This is
an older dependency frame. Post-CRT supervisor1102694 has now begun the fresh
2655-name run in the isolated target,32-name40G batches with digest checks.
No batch completed at last observation; do not count the empty result list as
passing. One40G reservation is active; do not overwrite the live binary.
Current full kernel remains unproven.

Next:finish kernel gates; continue capability inventory and resource audit
(JSON/input and wide arithmetic growth), algebra/groups/analytic families.
Completed slices and linkage do not imply full WASM coverage.
[Review and measurements](../notes/wasm-runtime.md).
