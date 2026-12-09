# ADR-3100: WASM sequence receipts certify finite populations

- Status: accepted
- Date: 2026-12-09

## Context

Native FPS supports constant-coefficient recurrence discovery, polynomial
recurrence discovery and rational generating functions. These are useful browser
capabilities, but a finite fit is not a proof about an infinite sequence. The
bridge must preserve the native checker's distinctions and bound search before
entering matrix construction.

## Decision

Add the CAS `sequences` domain with capabilities, linear discovery, P-recursive
discovery, rational generating functions and stored-certificate replay. Delegate
arithmetic, discovery and checking to native FPS. Parse arbitrary-precision
rationals directly, sharing FPS admission without persistent IR pool growth.

Producer publication rechecks native certificates and binds their actual term
population and fitted count to the requested input. Generating functions consume
a checked recurrence and exactly its own stored terms; publication additionally
binds the denominator to the requested coefficients. Output explicitly reports
`claim_scope: supplied terms only`. It asserts no kernel admission, induction
proof, convergence or correctness of future terms.

Replay retains every native field: polynomial coefficients, declared order and
degree, terms and fitted count; generating-function numerator, denominator, terms
and complete nested truncation identity. Never normalize untrusted metadata or
erase noncanonical evidence. Core FPS certificates remain interoperable. Native
nonvacuity and side-condition checks decide acceptance. Distinguish malformed
data, invalid inputs, rejected certificates, native search declines and resource
limits. Preserve the native minimum P-recursive search order of one and expose
the effective search caps.

Admission shares FPS order/count/raw-width/cumulative nominal-work limits.
Linear search charges its coefficient growth and quadratic work before native
Berlekamp–Massey. Polynomial search charges all shape visits, including skipped
shapes, and estimates all viable matrix shapes from actual dimensions and raw
coefficient magnitudes. Independently check target pointer arithmetic for the
full unknown-count product plus the spare equation. Large caller-raised limits
must not overflow wasm32 arithmetic. Empty input preserves the native decline
without requiring search work. Nominal admission is not a hard allocator or
wall-clock limit.

## Consequences

Browsers can discover and replay useful sequence fits without duplicating CAS
algorithms. A generating function describes a recurrence extension consistent
with its stored finite data; it cannot identify the intended infinite sequence
from observations alone. Actual Node/Chromium tests independently evaluate
recurrence equations and generating-function convolution. Mutation controls
exercise source binding and stored acceptance; host tests alone do not establish
WASM pointer-width safety.
