# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-08; CON consumer work, user-directed).**
Full SMT-LIB/sessions/optimization/configuration; scalar/matrix/Boolean CAS;
checked BigInt GCD; Lean, CNF and exact geometry evidence routes are exposed.
Added prime-field polynomial arithmetic/factorization/complete roots (ADR-2350).
Preserve non-monic units and recheck factor irreducibility/product; zero
polynomials represent all field elements explicitly. Validate exact primality;
resource/native declines never become empty root sets. Documented worker example.

Debug/release WASM444 checks pass Node/Chromium; playground56. Binding40 passed;
expanded factor replay baseline8 passes; two mutations each kill exactly1.
Final whole-binding41-test/host-lint run queued behind artifact lock. Host and
both target clippy profiles pass production code before the extra negative unit.
Release web13,276,345 bytes (gzip3,891,312); exact hashes/logs in notes.

Solver full release2010 passed; required string front-door158; Z3 differential
five-target gate20 passed (temporary isolated Z3 4.16.0, native-only environment).
Non-kernel workspace5905 passed/15 ignored across25 binaries at Boolean frame
(WASM33); newer binding gates supplement it. No current full aggregate claim.
Native CAS2151/11 ignored, CNF648 and SMT-LIB/session136 earlier frames retained.

Prior debug full gate143 is proved4G scope OOM after two observed failures.
First isolated retry passes; heavy UF retry reproduces generous-budget unknown
at600.56s (tight-budget check passed), not an incorrect verdict. Full solver
rerun with opt-level1/debug assertions on,8G/one thread is compiling.
Kernel supervisor790584 live40G/one thread;2240/2655 covered through batch2208;
original binary predates CAS integer fixes. Preserve manifests and logs.

Next: extend Fraction::native beyond i128 using native arbitrary rationals,
with explicit pool-exhaustion semantics; wait for current-manifest binding job
before dependency edits. Finish current kernel/dispatch gate coverage and the
standalone capability, recursion/resource audit. Goal remains active.
[Review and measurements](../notes/wasm-runtime.md).
