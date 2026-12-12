# ADR-5740: Real-to-FP keeps promoted rationals exact

Status: accepted
Date: 2026-12-12

## Context

The native Real-to-FP constant conversion reads Rational components using i128
accessors. Promoted rationals may have a numerator or denominator outside that
range. A browser binding must preserve their exact value and the shared rational
pool contract before exposing the native producer.

## Decision

Keep the existing small-component conversion path. When either component does
not fit i128, read arbitrary-precision components and use the existing exact
scaled-ratio rounding helper with binary shift zero. Select the rounding
increment from exact quotient and remainder; preserve directed underflow and
carry/overflow behavior. Do not convert through a host floating-point value.

Reject unsupported formats before either conversion path: exponent width must
be at least two and below63, significand width at least two, and complete encoded
width at most128. A native decline remains None. Expose the native constant producer as `fp_from_rational`, with decimal-string
`numerator` and `denominator`, destination `exp`/`sig`, and optional static
`rounding`. Normalize signs/common factors using the existing rational literal
parser and shared pool. Pool exhaustion retains the existing unknown result.

Admission accounts for peak component precision plus twice the destination
significand width and eight guard bits,64 logical allocation/work units and
depth eight. Output precision is the destination encoded width. These are
conservative logical accounts, not hard heap/time bounds. Decimal syntax is
validated before construction; denominator zero is an input error. Native
conversion declines remain unknown. This constant producer does not introduce
symbolic Real-to-FP semantics.

## Validation obligations

Exercise a promoted numerator, a promoted denominator, and a rational whose
value lies just above one while both components are promoted. Include both signs
and all five rounding modes, plus a wide exact value representable in FP64.
Focused examples establish regression evidence, not universal rounding parity.
The full native suite, isolated negative control and actual WASM runtime remain
separate gates.
