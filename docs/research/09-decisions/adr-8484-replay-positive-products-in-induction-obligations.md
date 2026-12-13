# ADR-8484: Replay positive products in induction obligations

Status: proposed
Date: 2026-12-13

## Context

The factorial-bound induction base already has a checked linear refutation.
The step uses a product of two positive integers and the linear proof producer
cannot certify the original nonlinear obligation.

## Decision

For a quantifier-free induction obligation, replace each nonlinear integer
product with a distinct fresh integer. Add the implication that two operands
at least one give a product at least one. Rewrite nested operands through the
same map. Any original model extends to the relaxed formula by assigning the
fresh integers their original product values. Therefore a checked refutation
of the relaxation refutes the obligation.

The checker reconstructs the obligations from the source and rebuilds the
relaxation before checking both existing arithmetic refutations. The
relaxation supplies no satisfiability verdict. Ground obligations without
products retain their original arithmetic path.

## Evidence and scope

The factorial source verifies in retained and fresh replay. Replacing the
recurrence multiplier with the predecessor makes the claimed lower bound
false at one, and replay rejects the changed source. This change covers
positive-product consequences in ground induction obligations. It adds no
general nonlinear certificate or search policy change.
