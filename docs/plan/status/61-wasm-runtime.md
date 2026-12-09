# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-08; CON consumer work, user-directed).**
Exposes full pure-Rust SMT-LIB, sessions, optimization/configuration; scalar,
matrix, Boolean, prime-field, GF(2), number-theory and BigInt GCD CAS; Lean,
CNF and exact geometry evidence. Canonical GF(2) artifact bridge preserves
native bytes/question/shape and both arithmetic checkers (ADR-2550).
Native CRT repair765d58da1 remains the native/kernel dependency frame.

CAS admission (ADR-2600) adds cas_json_with_limits and default request-byte,
literal-digit, evaluation-node, component-bit and cumulative-volume limits.
Shared numeric matrix-entry admission; worker profile editing and retry.
Constant numeric matrix products now admit every product/partial sum and output
visit in that same context (ADR-2650); native methods still produce answers.
Admission precedes request decoding and wide evaluation, but follows ABI string
marshalling and literal interning. Matrix elimination intermediates,
symbolic expansion and persistent pool growth remain open; no universal cap.

Current host65; host/all-target and WASM debug/release clippy/builds pass.
Actual debug/release Node and Chromium1509; playground80 both profiles pass.
Growth mutation:6 baseline green; deletion kills1. Product mutation:1 baseline
green; deleting only its preflight invocation kills exactly1.
Current workspace excluding kernel:5942 passed/0 failed/15 ignored,25 binaries,
21 nonempty and4 with0 library tests (integration scope separate). Includes
binding65, solver2010 and CAS2156. Release bytes/digest and logs in notes.

PRE-CRT kernel completed2654 passed/1 ignored,83 valid batches, exit0, older
frame. Current post-CRT supervisor1102694 confirmed live:55 valid32-test batches,
1759 passed/0 failed/1 ignored of2655 collected names. Isolated binary digest
checked per batch; one40G runtime reservation remains active. Do not overwrite
it or count the incomplete aggregate as a full kernel gate. Dispatch12 passed
pre-CRT; frames comparable,4 advisory; no baseline raised.

Next:factorial determinant/cofactor/adjugate operation preflight, then matrix
elimination resource audit; finish kernel gates; continue
systematic capability inventory and algebra/groups/analytic families.
Completed slices and linkage do not imply full WASM coverage.
[Review and measurements](../notes/wasm-runtime.md).
