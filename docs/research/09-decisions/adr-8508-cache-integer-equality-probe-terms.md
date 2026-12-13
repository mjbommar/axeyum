# ADR-8508: Cache integer equality probe terms

Status: proposed
Date: 2026-12-13

## Context

Three debugger snapshots of the pinned arith_prp input found the online
integer engine cloning or dropping a term arena in its cold LP equality
probe. Every probe rebuilt the same strict branch term, including
probes used to minimize an asserted-only explanation.

## Decision

Intern the two strict branches of each tracked integer equality in
the theory's owned arena during construction. An equality probe adds
one branch term ID to the current live conjunction. Both branches
still need independent LP refutations before the theory can propagate
the equality. Missing branch terms decline the corresponding probe.
The constructor uses at most two extra terms per tracked equality and
allocates no branch table for an order-only theory.

The existing arena-clone counter measures scratch clones for live
terms. It excludes the theory's initial owned arena and retains an
explicit positive control through the test-only scratch builder.
