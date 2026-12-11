# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**WIP, 2026-12-11.** Full user-directed migration remains active across all27
provider roles; no project percentage, deployment or completion is claimed.
Query c98: native256/query8/Clippy, four guards and actual both-profile
21436 Node/Chromium/422UI PASS; independent audit PASS.
Structured03704: IR109/integration83/fuzz2/query8/bindings261/Clippy PASS.
Actual debug and release21736 Node/Chromium/430UI, seven guards and independent
audit PASS. Earlier fixture/observer failures remain preserved.
Algebraic bridge971: IR111/integration83/fuzz2/Clippy and independent audit PASS;
two old conversion panics had109 positive controls. Exact shared rational bridges
and borrowed endpoint metadata are implemented.
ADR5220/0f16: admitted root primitives, independently checked construction,
exact comparison/refinement, polynomial sign analysis and shared determinant
implemented. IR132/all seven integrations115/all-target Clippy PASS. Actual
wasm32 IR build/target Clippy PASS. Three isolated endpoint/refinement/matrix
controls each kill exactly one intended test among132; combined audit PASS.
The sign grid is72 finite comparisons, not a universal mathematical proof.
Limits admit cumulative degree/precision/work/slots/nominal storage/refinements
and matrix dimension, not hard heap/time guarantees. No algebraic wire is enabled;
General neg/add/mul now shares bivariate/Sylvester construction, integer
normalization, resultant/refinement and rational-collapse work under one context.
Six new field regressions are written; execution pending. Initial Clippy stopped
before tests on borrowed-view Copy lint; the view now derives Copy/Clone.
Complete conversion/output and original model replay remain before wire exposure.
Frozen aac core-gates-v4:2011 full release solver tests PASS. V3 workspace build
passed but direct proc-macro listing lacked the Rust shared-library path. V4
verifies identical sources, preserves completed results and resumes workspace
execution with the corrected environment. CAS2344passed/11ignored observed;
whole workspace/front-door/frontier/repaired predicates remain in progress.
This older integration frame does not validate the newer shared arithmetic.
Main2bc just check failed ledger replay:110 re-derived,11failed,3timeouts,
2577unreached. Ten output predicates are repaired without changing statements/
status. Pinned host Lean provisioning and real Bool.and_comm audit PASS without
skip. Whole-ledger/aggregate and remaining broad checks remain uncleared.
Remaining: all other typed sorts, complete model/evidence projection, rewrites/
lowering, kernel construction/inspection, CAS families and native consumers/
search. Private same-root caches only; keep active source frames frozen.
[Evidence and next contracts](../notes/wasm-topdown.md).
