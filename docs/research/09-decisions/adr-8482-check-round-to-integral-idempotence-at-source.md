# ADR-8482: Check round-to-integral idempotence directly in FP source

Status: proposed
Date: 2026-12-13

## Context

The `rti_3_5_bug` regression carries a checked BV refutation but
still relies on source rounding translation. Its contradiction
depends only on the fixed points of round-to-integral.

## Decision

For ordinary Float constants of one format in an unscoped,
single-query command stream, record active equations
`y = roundToIntegral(r, x)` and `z = roundToIntegral(s, y)`.
When the same conjunction asserts `y != z` under core equality,
report a source contradiction. Every finite rounding result is
integral, signed zeros and infinities are fixed, and NaN is the
same semantic value on each application. The rounding modes may
differ because the first result is already a fixed point.

Recognize both equality orientations and check both declarations,
their formats and the literal rounding-mode names. Retained and
fresh replay rederive these premises and reject an unrelated
arena-only subject. A declined pattern leaves the ordinary proof
routes available.

## Evidence and boundary

The original regression and a second-round mode change both
verify. Removing the second equation or substituting negation
produces satisfiable controls that the source checker rejects.
The rule covers this composition of round-to-integral alone,
without validating the general FP translation.
