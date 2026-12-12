# ADR-6340: Constant FP remainder retains quotient parity with bounded residues

Status: Accepted
Date: 2026-12-12

## Context

IEEE remainder rounds the quotient to nearest with ties to even. Aligning finite
operand dyadics by shifting the numerator can create intermediates proportional
to the exponent gap. Generic IEEE constants also need exact arithmetic rather
than conversion through a host floating-point format.

## Decision

For supported IEEE constants with exponent width 2 through 63 and total encoded
width at most 128, use integer arithmetic throughout. When the numerator exponent
is greater, reduce its significand times the power of two modulo twice the
divisor significand. This preserves both the truncated remainder and quotient
parity. Compute the power by modular exponentiation, without constructing the
aligned numerator. For a negative exponent gap exceeding significand width plus
one, return the numerator unchanged; otherwise align the denominator with a
bounded shift. Apply the nearest-even adjustment and pack the exact dyadic.
Preserve numerator sign on exact zero and existing IEEE exceptional cases.
Unsupported metadata and symbolic operands retain the existing decline behavior.

## Consequences and evidence

Intermediate integer widths depend on significand width, not exponent span;
modular exponentiation work depends on the bit length of the exponent gap.
This does not establish a hard heap or wall-clock guarantee. Symbolic remainder
and its WASM admission remain separate work.

Three focused regressions pass: all 1024 operand pairs in IEEE(2,3) against a
separate host implementation; exact extreme-exponent examples including signs
and zeros in three formats; and 1280 deterministic finite pairs in five formats
against a direct aligned-integer quotient reference. The latter shares dyadic
decoding and packing and therefore is not an independent check of those helpers.
These finite tests do not prove correctness for every input.
