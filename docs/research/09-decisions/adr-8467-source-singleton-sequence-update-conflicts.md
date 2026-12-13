# ADR-8467: Check singleton sequence update conflicts against source

Status: accepted
Date: 2026-12-13

Index-summary: Replay conflicting singleton writes at a source-proven in-bounds index of an integer sequence.

The vendored sequence update fixture equates two updates of one declared
integer sequence at the same index. A separate assertion fixes the
sequence length. The bounded packing can search for models, but a packed
refutation alone cannot justify an unbounded source verdict.

Extend the source rewrite certificate from ADR-8464. A witness cites
two guaranteed active conjuncts. One equates the length of a declared
integer sequence with a nonnegative numeral. The other equates two
updates at the same nonnegative numeral index of that sequence, each
with a singleton of a different integer numeral. The index must be below
the stated length. The output at that position is exactly the replacement
element, so equality would force the distinct numerals to agree.

The decision and replay paths use the same typed source admission and
rule checks. Discovery indexes the greatest asserted length per sequence
and visits the equality candidates in source traversal order. Replay
revalidates the original commands and the two cited conjuncts without
packing or invoking a solver. The existing source context bounds apply.
The rule declines an out-of-bounds index, a length premise under a
disjunction, and incremental scopes.
