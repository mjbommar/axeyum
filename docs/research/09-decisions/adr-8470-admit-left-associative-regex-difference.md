# ADR-8470: Admit left-associative regex difference

Status: accepted
Date: 2026-12-13

Index-summary: Subtract the union of subsequent operands in n-ary SMT-LIB regular language difference.

The [SMT-LIB Unicode Strings theory](https://smt-lib.org/theories-UnicodeStrings.shtml)
declares regular language difference left-associative. For three or more
operands, left-associated difference subtracts the union of all operands
after the first. Require at least two operands.

Use this rule in the packed regex compiler, empty-word membership,
symbolic interval matching, and derivative-based membership. Construct
one complement over the excluded union. The binary packed and interval
paths use their existing direct excluded operand. Symbolic interval
matches use the existing balanced Boolean union construction.

The original `issue5428-re-diff-assoc` checks the empty word against a
difference with two exclusions. Its final exclusion removes the empty
word. Replacing that exclusion with the single-character language leaves
the empty word admitted. The same rule must hold for nonempty words and
symbolically specified exclusions.
