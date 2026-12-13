# ADR-8495: Skip quantifier instance search with unbound ground assertions

Status: proposed
Date: 2026-12-13

## Context

A pinned UF input reaches UNSAT through the ordinary portfolio. The evidence
report then spends time in the optional portable instance-set producer.
That producer may split or extract conjuncts before matching. A ground
term introduced by that extraction has no position in the source anchor.

## Decision

Check initial ground membership after extraction for the portable retry.
If a working ground term is absent from the original anchor, stop that
retry and let evidence production keep its existing result. A term present
at initialization has no derivation, enters the seen set, and cannot be
admitted as an instance later. Eviction only removes derived instances.
The ground derivation collector therefore cannot certify a ground set
containing that term.

The ordinary verdict and in-arena derivation entry points keep their
current search. An extracted universal alone does not trigger the
guard. The existing portable producer and replay checker still validate
all candidates that pass the guard.
