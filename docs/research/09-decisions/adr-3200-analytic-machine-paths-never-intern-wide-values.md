# ADR-3200: Analytic machine paths never intern wide values

- Status: accepted
- Date: 2026-12-09

## Context

Analytic root counting and amplitude replay contain optional machine-width
paths. Their conversions used the promoting Rational constructor, which can
allocate in the shared wide-value pool before checked arithmetic declines or
an arbitrary-precision fallback runs. Calling a route a machine path must not
implicitly acquire persistent wide-value storage.

## Decision

Use one crate-private conversion that checks both normalized rational components
for i128 representability and then uses the non-promoting checked constructor.
Use it for polynomial coefficients, root-count interval endpoints and amplitude
partial-fraction cross-check inputs. This changes conversion admission, not the
meaning of rational values. Do not replace the existing full-width root counter
with a machine-only route.

Count all real roots using the strict arbitrary-precision Cauchy bound and the
existing root counter. A wide coefficient or endpoint reaches its BigRational
fallback without an interning attempt. A constant has zero roots; the zero
polynomial still declines. Reuse these counts when deciding the all-real route
rather than narrowing the polynomial merely to isolate its roots.

Factorization removes scalar content at arbitrary precision before narrowing
the monic polynomial. Its existing factorizer remains checked and bounded;
recover factorization content from the original polynomial as before. A large
scalar multiple of a machine-representable shape can therefore retain an exact
radius without allocating a shared-pool slot.

The optional machine partial-fraction cross-check skips data outside its width.
Full-width amplitude derivation and replay remain responsible for the claim.
Wide coefficient amplitudes must continue to work. This conversion policy is
not a resource budget for polynomial gcd, factorization, Sturm chains, root
refinement, samples or number-field arithmetic; those remain bridge admission
requirements before WASM exposure.

## Validation

A process-isolated control checks native boundary values, wide numerator and
denominator declines, full-width root counts and endpoints, scalar-wide radius
production/replay and wide amplitude production/replay. Its shared-pool count
must remain unchanged. Isolate the control because parallel tests share that
pool. A mutation restores the promoting conversion and must kill exactly this
control. Run analytic/amplitude tests and refreshed dependency/runtime gates;
previous source-frame passes do not validate this native change.
