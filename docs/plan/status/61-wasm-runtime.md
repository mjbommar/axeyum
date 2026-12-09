# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-08; CON consumer work, user-directed).**
Full SMT-LIB/sessions/optimization/configuration; scalar/matrix/Boolean/prime-field
CAS; checked BigInt GCD; Lean, CNF and exact geometry evidence are exposed.
Arbitrary rational input and opt-in exact eval/matrix arithmetic landed6cf00a267
(ADR-2400); bounded native checked semantics remain unchanged (ADR-1702).

GF(2) added (ADR-2450):9 operations, parity-exponent arrays, bounded arithmetic,
complete Rabin receipts and separately callable subject-bound replay. Positive
receipts pass packed and independent dense-byte checkers. Separate work budgets,
input/intermediate degrees, cumulative exponent admission and wasm32 allocation
arithmetic limits remain explicit; no hard JSON/heap/time or kernel-proof claim.

Final host51 and host+target debug/release clippy pass. Actual debug/release
Node/Chromium727 checks pass. Playground64 passes in both profiles (release retry; initial worker-init
timeout retained in notes). Shared oracle covers all32 small polynomials,4 zero/28 nonzero
divisors, parity-cancelled zero, multiword arithmetic, tampered receipts and
both dense-budget routes. Final snapshot baseline4 passes; deleting the subject guard kills exactly1. First4G/two-compiler baseline was
cgroup OOM, not a mutation measurement; serial retry passed. Release web
13,454,777 bytes/gzip3,935,470; exact digest in notes.

Workspace excluding kernel/solver passed3917/0 failed/15 ignored,24 binaries;
its pre-dense binding51 is refreshed by final focused51. Native CAS production
unchanged. Corrected full-feature solver2010 passes12G/serial. Combined non-kernel
population5927 covered; no kernel included in that count.
Previous full workspace8G/two threads was scope OOM in solver, not a gate pass.
Dispatch12 passed; all five frames comparable,4 advisory; no baseline raised.

Current kernel supervisor981901 remains live40G/one thread,32-name batches with
binary digest checks;800/2655 names completed. Old2654/1 ignored pass is an older
dependency frame and retained only as history. No full current aggregate claim.

Next: finish current kernel gate; continue GF(2) artifact and number-theory
certificate bridges, remaining portable families and resource review.
Continue remaining portable families, proof reconstruction and recursion/resource
audits. Full WASM coverage is not inferred from linkage or this domain slice.
[Review and measurements](../notes/wasm-runtime.md).
