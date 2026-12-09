# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-08; CON consumer work, user-directed).**
Full SMT-LIB/sessions/optimization/configuration; scalar/matrix/Boolean/prime-field
CAS; checked BigInt GCD; Lean, CNF and exact geometry evidence are exposed.
Arbitrary rationals/opt-in exact eval/matrix routes landed6cf00a267 (ADR-2400).
GF(2)9 operations landed a9462c64f (ADR-2450), including subject-bound Rabin
receipts checked with packed and dense arithmetic and explicit resource limits.
Last GF(2) frame: host51; debug/release Node/Chromium727; UI64 both profiles
(release worker-init timeout followed by unchanged passing retry). Clippy and
mutation4 baseline/1 kill pass. Release13,454,777 bytes/gzip3,935,470.

Number-theory binding added (ADR-2500):9 producer/checker operations with exact
Pratt/divisor/factorization/CRT receipts and explicit original subjects. Typed
admission for certificate units/depth, residues and integer-producer magnitude;
no native work/deadline promise. Native CRT repair765d58da1 is prerequisite.
Current host55, all host/target clippy and both builds pass. Actual debug/release
Node/Chromium1433 and UI68 pass. Replay mutation baseline4; deletion kills1.
Optimized web13,631,424 bytes/gzip3,981,774; exact digest in notes.

Post-CRT workspace excluding kernel passed5928/0 failed/15 ignored,25 binaries.
It ran binding51; focused current55 refreshes that package (unique current
non-kernel population5932 covered, not a single command). Full CAS2156 and full
solver2010 included. Current kernel is still pending.
Dispatch12 passed pre-CRT; frames comparable,4 advisory; no baseline raised.

PRE-CRT kernel981901 still runs40G/serial;2016 names covered (2015/1 ignored). Post-CRT isolated compile passed,
2655 names/digest collected. Supervisor1102694 waits for old process AND binary
to terminate, then starts new32-name40G batches. One40G reservation persists
across this handoff; the waiting supervisor does not free that reservation.
Old2654/1 ignored full pass is an earlier dependency frame; no current full gate.

Next: finish running workspace/kernel gates, then continue portable capability
review (canonical GF(2) artifacts, algebra/groups/analytic certificates). Continue portable families, proof reconstruction and
resource audits; linkage/completed slices do not imply full WASM coverage.
[Review and measurements](../notes/wasm-runtime.md).
