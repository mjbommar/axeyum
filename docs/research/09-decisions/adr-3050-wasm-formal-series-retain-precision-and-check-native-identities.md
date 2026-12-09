# ADR-3050: WASM formal series retain precision and check native identities

- Status: accepted
- Date: 2026-12-09

## Context

The native first-class FormalPowerSeries API uses arbitrary-precision rational
coefficients, unlike the expression series expander's checked i128 path. It
also has independent truncation-identity and recurrence checkers. A WASM bridge
must preserve finite precision, every carried certificate distinction and
configurable admission without adding arithmetic implementations or pool use.

## Decision

Add CAS `fps`: constructors, coefficient lookup, re-truncation, add/sub/mul,
negation, scaling, shifts, derivative/integral, composition, inverse, reversion,
rational-function expansion, recurrence unrolling and stored-certificate replay.
Reuse native algorithms and the shared Fraction parser. Decode directly to
BigRational, avoiding the persistent IR promotion pool. Ordinary computations
are `computed`; inverse/reversion/rational expansion/recurrence cross as
`certified/fps_identity_rechecked` only after native statement binding and
independent verification. Stored data returns verified/rejected/unknown/error.
None of these receipts claims kernel admission or analytic convergence.

An order N has known coefficients 0..=N, low degree first. Constructors pad or
truncate supplied coefficients by native semantics; binary operations use the
minimum input order. Lookup past the known order is unknown, never zero.
Integral raises precision; derivative loses one order. At order 0 the derivative
has no known coefficient representable by this wire type, so return
fps_derivative_precision rather than the native representative's zero.
Left shifts beyond N return native zero at order N, avoiding unchecked i+k on
wasm32 for full-u32 shifts. Right shifts retain the native divisibility and
precision conditions. Re-truncating to a larger order never invents precision.

Stored certificate series require exactly N+1 coefficients: never pad/truncate
untrusted evidence and erase a distinction. Preserve claimed order and recurrence
terms_fitted verbatim. Native checkers reject order/count mismatches, data past
truncation, false side conditions and vacuous recurrences. Producer receipts
bind source, result and precision; recurrence initial terms retained by the
requested output must satisfy every supplied recurrence equation.

Domain admission defaults: max_order 128, max_coefficients 65,536 total decoded
inputs, max_component_bits 1,048,576, max_estimated_work_bits 8,589,934,592 (u64
string). Target vector capacity/order increments are checked independently.
Raw decimal width/text charges precede parsing; dense construction, native
operation and independent replay costs consume nominal work before execution.
Magnitude estimates use max numerator bits plus non-unit denominator bit sums;
operation growth factors and coefficient visit estimates scale by truncation
order and effective nonzero outer degree. This is conservative nominal volume,
not a hard heap/CPU, gcd or comparison-count cap. Enclosing CAS byte/literal
limits remain in force. Effective limits and spent work are returned; work
refusals report the next required cumulative score when representable.

## Validation contract

Host and actual debug/release WASM in Node/Chromium; independent Cauchy-product
and composition references, known Fibonacci/geometric coefficients, wide
arithmetic/denominators, both directions of native receipts and mutations of
all certificate families. Include order 0 precision, missing/trailing evidence,
full-u32 shifts/orders, zero constant/linear terms, divisibility, inconsistent
initial terms, recurrence metadata/vacuity and strict/raised resource profiles.
Delete individual guards in isolated snapshots and require exactly one test
to fail. Include a worker playground example.

## Consequences

A broad first-class series API becomes portable through projections of existing
native algorithms and evidence types. Recurrence guessing, P-recursive/analytic
families, expression conversion and tighter metering remain further scope.
Native core behaviour stays unchanged; the bridge makes formal-precision
boundaries explicit where representative-polynomial behaviour is insufficient.
