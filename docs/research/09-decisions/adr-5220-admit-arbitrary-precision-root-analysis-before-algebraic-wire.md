# ADR-5220: Admit arbitrary-precision root analysis before algebraic wire values

Status: accepted
Date: 2026-12-11

## Context

The structured WASM solver currently declines native algebraic model values.
The native representation stores arbitrary-precision integer coefficients and
rational endpoints. Its existing constructor checks an endpoint sign change
and relies on its caller to have isolated a unique root. Exposing that
constructor directly would omit a required mathematical precondition.

The CAS admitted machine-rational root route explicitly declines promoted
values. It cannot stand in for arbitrary-precision native models. Fixed native
degree, Sylvester-dimension and refinement caps also do not constitute a
request-wide allowance for coefficient growth, work or temporary storage.

## Decision

Add admitted exact arbitrary-precision distinct-root analysis under the native
`poly_big` boundary. The existing native helpers and admitted route share the
same derivative, division, GCD, squarefree, Sturm and Horner bodies. Legacy
callers retain their unbounded coefficient representation; the admitted route
uses one mutable request budget for preparation and interval queries.

Admit degree before coefficient copying, input components before conversion,
vector dimensions and cumulative slots before allocation, and predicted
numerator/denominator bit growth before each rational arithmetic operation.
Charge cumulative logical work and nominal temporary storage before operations
and copies. Refusal is typed and supplies no partial mathematical conclusion.
Algebraic comparison independently rechecks isolation, admits endpoint copies,
and charges interval bisections cumulatively across comparisons. Rational
comparison/evaluation and midpoint arithmetic preserve arbitrary precision.
Exhaustion supplies no partial ordering.

Polynomial sign analysis uses the same independent defining-interval checks.
An exact common-polynomial GCD with one root in that interval establishes zero
at the represented value. A nonzero endpoint sign is transferred to the open
interval only after an exact Sturm count establishes no query root inside.
Otherwise bisection proceeds under the shared allowance, with exact evaluation
if a rational defining root is encountered. Input conversion and all numeric
work share the same budget. Computed signs are not kernel-admitted proofs.
The algebraic helpers share isolation validation and midpoint admission; the
root primitive bodies remain shared with the legacy native route.

Limits are portable logical admission metrics, not hard allocator or elapsed
time guarantees. Work uses numeric visits plus squared predicted bit sizes;
nominal storage reserves vector slots and rational payload/temporary estimates.
A caller must retain its budget across operations rather than resetting it.

Sturm data is private and computed. Open-interval root counts exclude both
endpoints and count distinct roots of the squarefree part. These are exact
computed conclusions conditional on the algorithm, not kernel-admitted proofs.

The polynomial-entry determinant also shares its exact evaluation/Bareiss/
Newton body between native and admitted callers. Matrix dimensions, workspace
slots, entry evaluation, scalar products/divisions and interpolation copies are
admitted before execution. The independent Leibniz determinant remains the
differential reference. This is a prerequisite for admitting full field
resultants, not an algebraic WASM model route by itself.

The general native/admitted field driver now shares bivariate substitution,
Sylvester construction, exact denominator clearing, resultant squarefree work
and result-root isolation. Dimension admission precedes dense construction.
Integer LCM/products/quotients, endpoint arithmetic, payload copies and every
refinement use the same context. Admitted entries independently validate both
operands; legacy entries retain their caller-isolation contract and native
structural/round guards. Rational collapse, negative scaling and zero products
remain exact paths under this allowance. Negation validates its input/output
isolation and admits copies. General-field regressions cover genuine irrational,
rational, promoted and zero-product values under cumulative admission.

## Consequences and remaining obligations

This numeric foundation alone does not expose algebraic input or complete
algebraic models. The checked algebraic constructor establishes exactly one root and the native
endpoint sign bracket under this allowance before copying the owned payload.
WASM conversion/output and complete original-query replay must also be
admitted before enabling that wire kind. Field/resultant implementations require
final-source validation before they can support that integration.
No raw native intern IDs become cross-request handles. Existing legacy algebraic
construction guarantees remain unchanged.

Verification includes genuine linear/quadratic roots, exact promoted
coefficients, endpoint exclusion, repeated-root distinctness and discriminating
resource refusals. Full IR/integration and solver/workspace gates remain
required for changes to the shared native arithmetic bodies.
