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
Admission precedes request decoding and wide evaluation, but follows ABI string
marshalling and literal interning. Matrix product/elimination intermediates,
symbolic expansion and persistent pool growth remain open; no universal cap.

Current host64; host/all-target and WASM debug/release clippy/builds pass.
Actual debug/release Node and Chromium1503; playground80 both profiles pass.
Growth mutation:6 baseline green; deleting one guard kills exactly1 test.
Current workspace excluding kernel:5941 passed/0 failed/15 ignored,25 binaries,
21 nonempty and4 with0 library tests (integration scope separate). Includes
binding64, solver2010 and CAS2156. Release bytes/digest and logs in notes.

PRE-CRT kernel completed2654 passed/1 ignored,83 valid batches, exit0, older
frame. Current post-CRT supervisor1102694 confirmed live:26 valid32-test batches,
832 passed/0 failed/0 ignored of2655 collected names. Isolated binary digest
checked per batch; one40G runtime reservation remains active. Do not overwrite
it or count the incomplete aggregate as a full kernel gate. Dispatch12 passed
pre-CRT; frames comparable,4 advisory; no baseline raised.

Next:matrix product/elimination resource audit; finish kernel gates; continue
systematic capability inventory and algebra/groups/analytic families.
Completed slices and linkage do not imply full WASM coverage.
[Review and measurements](../notes/wasm-runtime.md).
