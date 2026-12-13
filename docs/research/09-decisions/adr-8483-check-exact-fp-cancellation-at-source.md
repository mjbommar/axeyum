# ADR-8483: Check the sign of exact FP cancellation directly in source

Status: proposed
Date: 2026-12-13

## Context

The exact-cancellation regression carries a checked term-level
refutation over lowered terms and still relies on FP translation.
Its source contradiction follows from the IEEE exact-zero sign rule.

## Decision

Recognize a negated negative-sign predicate on an active FP sum.
Require the two operands to be exact-width reinterpretations of
literal words in one FP format. Decode their signs, magnitudes
and exponent fields directly. Require opposite signs and equal,
finite, nonzero magnitudes. Under round-toward-negative the exact
zero has a negative sign, contradicting the assertion.

Retained and fresh replay repeat the same source checks. The rule
accepts decimal indexed, binary and hexadecimal word literals.
The ordinary report paths still handle other roundings, unequal
magnitudes, infinities, NaN and symbolic addition.

## Evidence and boundary

The original decimal-word case and an equivalent hexadecimal
case verify. Changed rounding, unequal magnitude, and opposite
infinity controls are satisfiable and are rejected by the proof.
This direct rule discharges the cancellation query without
granting general FP translation credit.
