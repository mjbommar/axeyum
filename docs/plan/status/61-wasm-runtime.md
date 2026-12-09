# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-08; CON consumer work, user-directed).**
Exposes pure-Rust SMT-LIB, sessions, optimization/configuration; scalar/matrix,
Boolean, prime-field, GF(2), number-theory and BigInt GCD CAS; Lean, CNF and
geometry evidence. Canonical GF(2) preserves native bytes/statement and dual
checkers. Native CRT repair765d58da1 remains the kernel dependency frame.

CAS admission configures bytes, literal digits, evaluation nodes, component
widths and cumulative volume. Constant matrix products share the context;
Laplace recursion and symbolic linear powers have structural admission.
ADR-2750 adds exact numeric repeated squaring using native mul_wide, at most
32 loops/63 products for u32 exponents. Wide fractions, output reuse and large
finite-order powers are practical. Every product and loop is admitted. Zero
exponent skips unused evaluation; syntax/shape and native symbolic behavior
remain explicit. Native arithmetic produces results; no kernel theorem credit.

Host70; host all-target and WASM debug/release clippy/builds pass. Actual Node
and Chromium1601 and playground84 pass both profiles. Independent BigInt
iteration checks dense signed powers. Numeric mutation baseline1, structural
baseline2 green; six guard deletions each kill exactly1 intended test.
Current workspace excluding kernel:5947 passed/0 failed/15 ignored,25 binaries,
21 nonempty/4 zero-library populations. Includes binding70, solver2010, CAS2156.
Release playground package SHA matches the validated release artifact. Digest,
logs and the source-derived remaining-family inventory are in notes.

These estimates do not cover all symbolic expansion, entry-size/clone-byte
amplification, elimination, ABI marshalling or persistent pool growth. No
universal heap/CPU cap or full native API coverage is claimed.

PRE-CRT kernel completed2654 passed/1 ignored,83 valid batches, exit0 (old frame).
Current post-CRT supervisor1102694 confirmed live after148min:70 valid batches,
2239 passed/0 failed/1 ignored of2655 authority names. Isolated binary digest
checked per batch; one40G reservation remains active. Do not overwrite it or
count this incomplete aggregate as a full kernel gate. Dispatch12 passed
pre-CRT; comparable frames,4 advisory; no baseline raised.

Next:continue symbolic-volume/clone-byte and elimination review; finish kernel
gates; expose remaining useful native families (direct CNF search, groups,
algebra/analytic) from the source-derived inventory. Completed slices and
linkage do not imply full WASM coverage.
[Review and measurements](../notes/wasm-runtime.md).
