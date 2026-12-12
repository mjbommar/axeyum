# ADR-6740: Admitted evaluation reserves flat sequence storage before growth

Status: Accepted
Date: 2026-12-12

## Context

Native strings use Seq(BitVec(18)). Typed construction/model replay needs the
native admitted evaluator, which currently rejects aggregate sorts. Legacy
sequence evaluation alone does not establish resource admission.

## Decision

Extend admitted evaluation to sequences over supported scalar element sorts.
Keep array, datatype, uninterpreted and quantified domains outside this change.
Before allocating a sequence vector, admit its element slots; before copying an
element, use the same admitted scalar copy route as other evaluator operations.
Concatenation checks combined vector length before allocation and uses those
copies. Bounded and legacy evaluation share sequence construction helpers.
Nested sequences are outside the native flat-sequence builder contract.

Admit sequence operand bit accounting with checked sums and preserve existing
per-element numeric admission, including explicit decline where a scalar operation
is unsupported. Sequence construction/length uses linear logical work accounts;
this does not claim a hard heap or wall-clock bound. Native result semantics and
SMT string alphabet remain unchanged. Typed input/output codecs, construction
limits and model projection are separate requirements before WASM exposure.

## Verification obligations

Compare native legacy and admitted results for empty/unit/concat/length/equality,
including empty sequences of different element sorts and assigned symbols.
Exercise exhausted storage/work budgets and shared/deep concatenation before
claiming admission. Check actual test populations. No universal correctness or
browser functionality follows solely from finite native tests.
