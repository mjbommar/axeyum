# Notes: 100-wasm-topdown

Detail moved out of [`../status/100-wasm-topdown.md`](../archive/lanes/100-wasm-topdown.md) so the
lane-status block stays inside the per-lane ceiling. Nothing here was
deleted; it was moved.

Structured scalar search candidate is now written separately: native dispatch,
source-owned model values/aliases, complete rational interpretations, borrowed
value-size admission and full original replay before SAT publication. Search
ceilings and cooperative deadlines are explicit; native UNSAT is not proof
export or kernel admission. Five new binding tests and296 shared runtime
assertions are written; native IR109/integration83/fuzz2/query8 and all-target binding Clippy PASS;
first structured run260pass/1fail exposed an empty-target test-premise error.
Corrected genuine slicing from03704 is integrated;261/21736/430UI pending. Model-key repair8612
focused2/full-profile Clippy and independent audit PASS. Algebraic convenience
conversion narrowing is under two new native regressions on a pinned old
snapshot. Exact BigRational endpoint/lift/comparison repairs are written;
old regression audit confirms109positive/2panics. Corrected-source Clippy
stopped on a test-only helper left unused; cfg(test) cleanup and borrowed
algebraic interval metadata are written. IR111 verification remains pending.
Minimal-profile Clippy v1 rejected unused code; its failure remains preserved.
Typed API guide now documents source ownership, model replay and ceilings.

Other typed sorts, complete model/evidence projection, rewrites/lowering,
kernel, CAS and consumer workflows remain in the full goal. No deployment or
completion claim. [Inventory, evidence and next steps](../notes/wasm-topdown.md).

Frozen aac core-gates-v4:2011 full release solver tests PASS; workspace build
PASS. V3 observer lacked proc-macro loader path; corrected V4 verifies identical
sources and resumes. CAS2344passed/11ignored observed; kernel PID809272 confirmed
live. Whole workspace/frontdoor/frontier/repaired predicates remain incomplete;
this older source frame does not validate later arithmetic changes.
Main2bc just check ledger replay failed:110rederived/11failed/3timeouts/
2577unreached. Ten output predicates repaired without changing statements/status.
Pinned host Lean and real Bool.and_comm audit PASS without skip; aggregate and
whole-ledger checks remain uncleared.

Remaining: all other typed sorts, full model/evidence, rewrites/lowering, kernel
construction/inspection, CAS families, native consumers/search. Keep active
validation frames frozen; private same-root build caches only.
[Evidence and next contracts](../notes/wasm-topdown.md).
