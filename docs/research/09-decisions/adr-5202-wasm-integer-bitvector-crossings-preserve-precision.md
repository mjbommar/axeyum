# ADR-5202: WASM integer/bit-vector crossings preserve precision

Status: Accepted
Date: 2026-12-11

## Decision

Expose the existing typed integer-to-bit-vector and nonnegative
bit-vector-to-integer constructors through ADR-5200's request-owned DAG.
A conversion names an earlier node, with the native constructor checking sorts.
The former takes a positive, admitted output width. Values use exact decimal
and full-width binary strings, including values beyond JavaScript's number range.

Integer-to-bit-vector evaluation computes the integer modulo two to the output
width at every admitted integer magnitude, including negative values. Its native
wide-integer dispatch must precede the wide-BV-result detour, and its exact rule
returns the canonical narrow/wide BV representation. This extends native exact
magnitude support for the existing operator; it does not add an IR operator.
The source-review concern is a hypothesis until the isolated regression runs.

Reverse conversion preserves the existing checked native reference range:
nonnegative results that fit are exact integers; other native declines remain
row-level unknown. No broadening of that evaluator contract is implied. Symbol
dependencies remain unevaluated, with unrestricted integer domains.

Admission occurs before arena construction and evaluation. Reserve at least the
maximum of source precision and destination width for integer-to-BV conversion,
keeping the existing squared-bit work account. That bound covers the product
of source precision and output width in signed-bit extraction. A narrow result
cannot remove the charge for a wide source. Reverse conversion retains source
width accounting. Existing request bytes, node count, depth, per-node precision,
cumulative bits and cumulative work ceilings apply to the complete request.

## Evidence and boundaries

Ordinary native regressions and independent finite BigInt runtime comparisons
must cover narrow/wide destinations, both signs, exact bits, reverse conversion
successes and declines, symbolic domains and admission refusal. A scratch guard
removal must kill the precision-accounting test. Test populations are finite
evidence; no kernel admission, solver verdict or completeness claim is added.
No certificate schema or mathematical certificate checker changes here.
