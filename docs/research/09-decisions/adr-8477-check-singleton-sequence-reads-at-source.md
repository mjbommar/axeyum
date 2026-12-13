# ADR-8477: Check singleton sequence reads at source

Status: accepted
Date: 2026-12-13

Index-summary: Replay in-bounds reads from a sequence equated to an explicit singleton.

A sequence equal to `(seq.unit u)` has length one and contains `u`
at index zero. The source checker accepts a disequality between `u`
and the read of that same sequence at zero or at one minus its length.
It verifies both conjuncts and the exact occurrences of the sequence
and element. An out-of-bounds read can return an arbitrary element and
gives no such contradiction.

The source type checker verifies nested integer sequence sorts and
non-nullary uninterpreted function signatures. The inference uses the
result sort of the function application and never encodes the argument
domain or the sequence elements. Discovery bounds the number of
candidate pairs, and replay checks the two recorded premises directly.
Read bounds arise from the original singleton equality.
