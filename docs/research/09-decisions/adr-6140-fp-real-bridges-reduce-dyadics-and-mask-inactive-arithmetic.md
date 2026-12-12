# ADR-6140: FP Real bridges reduce dyadics and mask inactive arithmetic

Status: accepted
Date: 2026-12-12

## Context

The native evaluator visits all children, including both branches of an ITE.
An exact FP-to-Real value can fit the checked reference range while an unreduced
power-of-two denominator or unused multiplication does not. Zero and exceptional
FP values also need no finite scaling, regardless of their stored exponent.

## Decision

For constant FP-to-Real conversion, strip trailing zero bits from the nonzero
significand and add their count to the binary exponent before checking fraction
range. Validate supported metadata before extracting fields.

For symbolic conversion, build the same reduction using bounded exact BV
right shifts and an integer shift count. Preserve m*2^e by replacing an even,
nonzero m with m/2 and e with e+1. The loop runs at most sig_bits times and
keeps every integer counter bounded by the significand width.

Mask significand and exponent to zero for zero/nonfinite inputs before power
construction. The exceptional result still comes from the caller-supplied Real
term. Feed one to the unused multiply/divide scaling branch so the strict
evaluator never computes an unnecessary large product or denominator. No lazy
evaluator or host floating-point conversion is introduced.

Retain checked native Int/Real range and exact declines. This does not promise
all finite encodings evaluate or admit a kernel theorem. The future typed WASM
bridge must reserve the expanded circuit and use shared completion models.

## Validation obligations

Check exact reduced powers in F16/F32/F64/F128 and exponent62 custom format.
Check symbolic assigned values for signed zeros, ordinary fractions, reduced
powers, infinities and NaNs with an explicit exceptional value. Reject invalid
or unsupported metadata. Native full tests, isolated controls and actual WASM
exposure remain separate gates.
