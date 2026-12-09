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

Current review found CRT checker overflow in both certificate arms. Debug
regression panicked; release rejected a true solution; optimized source-only
probe accepted a false solution (MIN residue, solution2, modulus3). Fix compares
separately reduced classes. BigInt-oracle native35/clippy, host binding51 and debug target gates pass.
Updated debug Node/Chromium727 and optimized actual-checker4 controls pass;
release binding gates await workspace
lock. Current binding gate4G. Snapshot35 baseline passes: deleting
canonical guard kills1 existing test; restoring either overflow kills1 new test.
No native CRT wire route exposed before this repair.

Post-CRT workspace excluding kernel runs8G/serial. Previous non-kernel5927
population passed in PRE-CRT frame (3917 plus full solver2010; binding refreshed
separately). Do not claim that old aggregate covers the native repair. Prior
full workspace8G/two threads was cgroup OOM, preserved in notes. Dispatch12
passed pre-CRT; frames comparable,4 advisory; no baseline raised.

PRE-CRT kernel supervisor981901 continues40G/one thread,32-name batches with
binary digest checks;1088/2655 names completed (1087 passed/1 ignored) at last observation. New post-CRT
kernel no-run build uses separate /var/tmp/axeyum-kernel-crt-target8G to avoid
overwriting the live binary. Fresh execution waits for old run termination.
Old2654/1 ignored pass is an even older dependency frame. No current full gate.

Next: finish CRT aggregate validation and the running kernel jobs, then expose
number-theory producer/checker pairs with receipt admission and honest budgets.
Continue remaining portable families, proof reconstruction and resource audits;
linkage and completed slices do not imply full WASM coverage.
[Review and measurements](../notes/wasm-runtime.md).
