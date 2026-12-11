# ADR-5204: WASM rational Real DAGs share exact promotion

Status: Accepted
Date: 2026-12-11

## Decision

Extend the request-owned DAG with exact rational Real literals and unrestricted
Real variables, native checked field arithmetic/comparisons, and the existing
integer/real observations and embeddings. Decimal strings carry numerator and
denominator; canonical output is reduced with a positive denominator. The
native shared Rational pool performs wide literal promotion, with no new pool
or observable native IDs. A promotion-capacity refusal returns unknown. Native
checked arithmetic remains declining rather than globally promoting, including
its intermediate-range distinctions. Integer-to-real keeps its native checked
input support; unsupported wide integer operands remain row-level unknown.

Promoted rational floor and integrality must not call narrowing component
accessors. Ordinary native regressions observed two availability failures with
106 positive tests; no wrong verdict or accepted invalid evidence is established.
Use the small floor fast path when available, otherwise exact positive-
denominator Euclidean division with canonical narrow/wide integer output.
Use the native rational integrality predicate at every magnitude. This extends
successful floor observations to wide integers without widening all arithmetic.
Algebraic-real values and assignments are outside this rational-ground slice.

## Admission

Before parsing BigInts, normalizing fractions or promoting a literal, validate
the decimal grammar and reserve both component precisions. Charge their sum
against per-node precision and cumulative storage/work budgets. Zero literal
denominators are input errors, rejected before the native rational constructor.
The native append-only promotion pool is shared with existing consumers and its
capacity remains an independent admission boundary; tests inject refusal at
that boundary instead of exhausting or resetting global state.

Track numerator and denominator bounds separately. Addition/subtraction reserve
cross products, their sum, and the denominator product. Multiplication reserves
the component products; division reserves numerator/denominator crossings.
Charge those raw intermediates before storing the successful-result bounds.
Successful checked rational field results have i128 components, so subsequent
bounds can use that native contract. This avoids an artificial exponential
precision estimate for ordinary chains while keeping input and work charges.
Symbol-dependent operations reserve construction metadata and remain unevaluated;
their mathematical domains are never restricted by metadata bounds.

Existing request bytes, request/native node counts, expanded depth, peak
precision, cumulative storage and squared-precision work ceilings still apply.
The native division-by-zero evaluation completion is preserved; it is not a
universal SMT identity or a theorem admitted by this adapter.

## Evidence and boundaries

Require native floor/integrality regressions, complete binding tests, exact
normalization/type/symbolic and native decline cases, injected pool refusal,
and admission before gcd cancellation. A scratch component-reservation guard
removal must kill exactly its dedicated test. Independent finite BigInt fraction
comparisons must run on actual Node/Chromium WASM in both profiles, including
wide cancellation, floor signs, checked overflow and division completion. The
worker example uses ordinary rational arithmetic and source-bound native
assurance. Syntax, static populations and successful examples alone do not
establish full coverage, kernel admission or completion of the migration.
