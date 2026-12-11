# ADR-5201: WASM integer DAGs admit growth before evaluation

Status: Accepted
Date: 2026-12-11

## Decision

Extend ADR-5200's request-owned DAG with integer literals, variables and native
checked arithmetic/comparisons. Decimal strings carry literals and results;
conversion never passes through a JavaScript number. Native constructors retain
sort checking, canonical narrow/wide representation and mathematical meaning.

Before parsing a BigInt literal or evaluating a closed operation, reserve its
conservative bit growth in the existing cumulative account. Decimal digit count
bounds literal bits; addition/subtraction reserve max operand bits plus one,
multiplication reserves their sum, division/remainder reserve max plus one,
and negation/absolute value reserve operand bits plus one. Existing per-node,
depth, total storage and squared-bit work estimates remain shared across sorts.
Native pow2 has a checked reference-range result: reserve at least127 bits and
preserve its native declines. No unbounded exponentiation is introduced.

Integer variables have unrestricted mathematical domains. Their one-unit shape
reservation describes the stored symbol, not its domain or an assumed value.
Every expression depending on an unassigned symbol stays unevaluated; later
assignment/query interfaces must establish their own value/work admission.

Native checked overflow and unsupported magnitude/operator combinations remain
row-level unknown outcomes. Exact wide rules currently depend on a wide operand;
this adapter must not silently promise promotion of every narrow overflow.
The evaluator's zero-divisor completion is a convention, not a universally
proved identity of an underspecified SMT operator. Ground evaluation admits no
kernel declaration. Integer/BV conversions, real arithmetic and quantified
construction require separate exposure/admission review.

## Evidence required

Check canonical decimal encoding, signed Euclidean arithmetic, native range
declines, existing wide arithmetic and precision-growth admission, including
zero-divisor populations. Reconcile the existing Bool/BV cases and updated
capability populations. Actual debug/release Node and Chromium execution,
worker/UI paths and complete declarations are required before validated exposure.
Deletion controls must establish that new growth reservations are load-bearing.
