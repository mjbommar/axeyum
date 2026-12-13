# ADR-8486: Replay affine differences of induction products

Status: proposed
Date: 2026-12-13

## Context

The Gauss induction step compares consecutive quadratic values. Independent
positive-product bounds lose the equality between their difference and the
linear recurrence increment.

## Decision

For small sets of products in a ground induction obligation, use the existing
checked-coefficient univariate collector to normalize a product or the
difference of two products. Add an equality only when the result is affine.
Charge expression occurrences before invoking the recursive collector. Use
the resulting equalities for linked products and the positive-product
implication for the other products. Every original valuation extends to the
relaxation by supplying the original product values.

The checker reconstructs the same equalities and validates the arithmetic
refutations. Replay can also rebuild the earlier positive-product-only
relaxation. This rule supplies no SAT verdict.

## Evidence and scope

The Gauss source verifies in retained and fresh replay, and a recurrence
with a smaller increment fails replay. Using both the affine constraints
and redundant sign implications was too expensive for the induction evidence
slice in the debug probe. The affine route is limited to bounded,
single-variable polynomial differences with checked integer coefficients.
