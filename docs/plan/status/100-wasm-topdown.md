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
ADR5220/08a: admitted root primitives, checked construction, comparison/sign,
general neg/add/mul, determinant/resultants and rational-collapse paths now share
cumulative degree/precision/work/slots/nominal storage/refinement/dimension
admission. Native138/all seven integrations115/all-target Clippy PASS. Actual
wasm32 IR build/target Clippy PASS. Four isolated guards each kill exactly one
intended test among138; combined independent audit PASS. Initial field Clippy
stopped before tests on borrowed-view ownership lint; Copy/Clone fix is verified.
These are logical allowances, not hard heap/time guarantees. ADR5240 now adds
admitted copies/lift/linear normalization and numeric real comparison, wiring
scalar equality/ordering through the native evaluator. Six tests are pending.
Clippy now passes; v8 IR143passed/1fixture failure is retained. Its expected
value used a machine-only checked method; exact rational expectation fixes it.
No algebraic wire is enabled: admitted traversal, key congruence and full
original replay remain. No executed wrong verdict or invalid certificate claim.
Frozen aac core-gates-v4:2011 full release solver tests PASS. V3 workspace build
passed but proc-macro listing lacked the Rust shared-library path; V4 verifies
identical sources and resumes with the corrected environment. CAS2344passed/
11ignored observed; workspace kernel tests are running. Whole workspace/front-
door/frontier/repaired predicates remain incomplete. This older integration
frame does not validate the newer shared arithmetic.
Main2bc just check failed ledger replay:110 re-derived,11failed,3timeouts,
2577unreached. Ten output predicates are repaired without changing statements/
status. Pinned host Lean provisioning and real Bool.and_comm audit PASS without
skip. Whole-ledger/aggregate and remaining broad checks remain uncleared.
Remaining: all other typed sorts, complete model/evidence projection, rewrites/
lowering, kernel construction/inspection, CAS families and native consumers/
search. Private same-root caches only; keep active source frames frozen.
[Evidence and next contracts](../notes/wasm-topdown.md).
