# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-08; CON consumer work, user-directed).**
Exposes pure-Rust SMT-LIB, sessions, optimization/configuration; scalar/matrix,
Boolean, prime-field, GF(2), number-theory and BigInt GCD CAS; Lean, CNF and
geometry evidence. Canonical GF(2) preserves native bytes/statement and both
checkers. Native CRT repair765d58da1 remains the kernel dependency frame.

CAS admission (ADR-2600) configures request bytes, literal digits, evaluation
nodes, component widths and cumulative volume. Constant matrix products share
that context (ADR-2650). ADR-2700 now admits Laplace determinant/cofactor/adjugate
recursion and linear matrix-power work before native execution. Budgets can be
raised; invalid shapes/indices, empty matrices and zero powers retain native
semantics. Bareiss remains the separate numeric determinant route.
These are scoped estimates: symbolic expansion, entry-size/clone amplification,
elimination, ABI marshalling and persistent pools remain open, not a universal
heap/CPU cap. Native methods still produce results; no kernel theorem credit.

Host67; host all-target and WASM debug/release clippy/builds pass. Actual Node
and Chromium1531 and playground80 pass both profiles. Structural mutation:
2 baseline tests green; four guard deletions each kill exactly1 intended test.
Current workspace excluding kernel:5944 passed/0 failed/15 ignored,25 binaries,
21 nonempty/4 zero-library populations. Includes binding67, solver2010, CAS2156.
Source CAS registry passes:1287 public signatures, not WASM-coverage/proof counts.
Source-derived remaining-family table and release digest/logs are in notes.

PRE-CRT kernel completed2654 passed/1 ignored,83 valid batches, exit0 (old frame).
Current post-CRT supervisor1102694 confirmed live after127min:64 valid batches,
2047 passed/0 failed/1 ignored of2655 authority names. Isolated binary digest
checked per batch; one40G reservation remains active. Do not overwrite it or
count this incomplete aggregate as a full kernel gate. Dispatch12 passed
pre-CRT; comparable frames,4 advisory; no baseline raised.

Next:exact numeric matrix powers by repeated squaring with native mul_wide and
shared admission; retain admitted symbolic fallback and zero-exponent behavior.
Continue symbolic-volume/elimination review, finish kernel gates and expose
more native families (groups/algebra/analytic) from the source-derived inventory.
Completed slices and linkage do not imply full WASM coverage.
[Review and measurements](../notes/wasm-runtime.md).
