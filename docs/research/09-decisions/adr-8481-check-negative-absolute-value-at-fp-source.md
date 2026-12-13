# ADR-8481: Check negative absolute value directly in FP source

Status: proposed
Date: 2026-12-13

## Context

A checked BV miter validates the final circuit but leaves the
SMT-LIB FP translation assumption visible. The original
`abs-unsound2` regression has a direct refutation from the FP
sign rules.

## Decision

An asserted active conjunct of the form
`(fp.isNegative (fp.abs x))` is inconsistent when `x` is a
declared Float constant or an explicitly typed chain of its sign
operations. For finite values, infinities and signed zeros, the
absolute-value sign is nonnegative. For NaN, the sign predicate
is false. This exhausts the carrier.

Bind the evidence to the retained original commands and repeat
the rule on a fresh source parse. Recognize only an unscoped
single query and ordinary FP constant declarations. A term-arena
view alone does not establish this source proof. A declined shape
keeps the existing lowering and evidence paths. The optional
source read is limited to small scripts containing the rule token.

## Consequences

The direct proof has no Fpa2Bv reduction step. This does not grant
translation credit for other FP expressions, including rounding,
comparisons, equality or quantified uses.
