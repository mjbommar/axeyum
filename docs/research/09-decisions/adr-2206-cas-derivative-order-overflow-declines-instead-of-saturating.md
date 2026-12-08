# ADR-2206: CAS derivative-order overflow declines instead of saturating

Status: accepted
Date: 2026-12-08

## Reproduced defect

The native PolyGamma derivative used order.saturating_add(1). At u32::MAX this
returned the original polygamma head as its derivative, and prove_derivative
certified that false self-derivative identity. The focused regression failed on
that behavior before the implementation changed. This was a producer/reference
error: rechecking an equality against the same wrong reference cannot repair it.

## Decision

Add try_differentiate and try_differentiate_n returning Option<CasExpr>, with a
shared derivative_orders_fit representation predicate. Unrepresentable
polygamma successors and invalid root degrees decline. Repeated derivatives
check every intermediate. Bessel functions retain their full u32 index range:
the native maximum-order branch already uses an exact backward recurrence.

prove_derivative returns ZeroTest::Unknown when the reference derivative cannot
be represented. Replace the unchecked polygamma saturation with an explicit
failure in the legacy infallible differentiation API; its documented precondition
now directs callers to the fallible methods. Option-returning solver/integrator
helpers and certificate producers use the fallible computation where needed.

The WASM derivative operations use the fallible methods. Maximum-order heads
remain valid expressions for identity checking. Derivative-based solve/integrate
entry points preflight their indices and integration revalidation also checks
the candidate's derivative. These are representation limits, independent of
analytic side conditions. No new function head or proof calculus is introduced.

## Controls

- Maximum polygamma self-derivative must remain unknown.
- The predecessor's derivative still reaches the maximum representable order.
- Repeated differentiation declines when a later intermediate exceeds it.
- Maximum-order Bessel derivatives still satisfy their backward formulas.
- The legacy infallible path cannot silently return a saturated expression.
- Remove the prove_derivative representation guard in the out-of-tree mutation
  harness; exactly the false-self-derivative regression must fail.

The three new public helpers are uncertified computations/representation
queries. The trust registry must retain its certified/checker counts rather
than giving these helpers theorem or checker credit based on their names.
