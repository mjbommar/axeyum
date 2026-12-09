# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-09; CON consumer work, user-directed).**
Exposes pure-Rust SMT-LIB, sessions, optimization/configuration; scalar/matrix,
Boolean, prime-field, GF(2), number-theory and BigInt GCD CAS; Lean, CNF and
geometry evidence. Native CRT repair765d58da1 remains the kernel dependency
frame; no native crate or Cargo.lock changes after it.

CAS profiles admit bytes/literals, numeric growth/volume/nodes, Laplace recursion
and symbolic linear powers. Exact numeric powers use admitted native mul_wide
with repeated squaring (ADR-2750). ADR-2800 adds configurable nominal Laplace
source-entry clone volume:64-byte AST nodes plus actual native name bytes,
row-sensitive grid/minor weights, checked arithmetic and typed unknowns.
Raised budgets preserve native results; no fixed extra dimension cutoff.
Native arithmetic remains the value producer; no kernel theorem credit.

Host73; host all-target and WASM debug/release clippy/builds pass. Actual Node
and Chromium1622 and playground84 pass both profiles. Closed-form clone counts
match independent recursive traces for dimensions0..6/all cofactors. Unicode,
row-position, exact byte boundaries and native positive results pass. Dangerous
large-name inputs run only in the arithmetic-free estimator. Clone mutation:
1 baseline green; subtraction deletion kills exactly1 intended test.
Current workspace excluding kernel:5950 passed/0 failed/15 ignored,25 binaries,
21 nonempty/4 zero-library populations. Includes binding73, solver2010, CAS2156.
Release playground package digest matches the tested release artifact.

CURRENT native kernel gate completed:2654 passed/0 failed/1 ignored,83 valid
nonempty batches,2655 authority names, exit0. Supervisor1102694 is gone; the
40G reservation is free. Independent audit matches the actual binary --list,
every log's individual test names, exact union/no duplicates and original/live
binary SHA. Native source frame remains765d58da1. Compact completion receipt,
digest, source-derived API inventory and other logs are in notes. Older pre-CRT
completion is history. Dispatch12 passed pre-CRT;4 advisory, no baseline raised.

Remaining:canonical polynomial expansion, unrelated clone amplification,
elimination, ABI marshalling and persistent pools are outside the scoped
estimates; no universal heap/CPU cap or full native API coverage is claimed.
Next:bounded native canonical expansion with caller/decline review; preserve
ordinary polynomial capability. Continue elimination and expose useful remaining
families (direct CNF search, groups, algebra/analytic) from the inventory.
[Review and measurements](../notes/wasm-runtime.md).
