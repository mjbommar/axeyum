# ADR-8466: Check one layer of bit-vector distributivity

Status: accepted
Date: 2026-12-13

The generated routing comparison found three multiplication-distribution
refutations that time out in both raw bit-blast arms and through the
production front door. The source formulas express identities in the
ring of integers modulo the declared bit-vector width.

Extend the existing term-identity checker to recognize the disequality
between `a * (b + c)` and `a*b + a*c` in a single typed BV sort. Allow
explicit swaps of the equality sides, product operands and summands.
Compare the original typed operands by identity. Match a single
distribution layer and allocate no expanded terms. A component can be
a compound term as long as the exact same typed component appears on
both sides. The contract does not require polynomial canonicalization,
division, integer conversion or normalization across widths.

The structural certificate keeps the original assertion and term
handles and records the identity kind. The existing checker rederives
the match from the original assertions. Fresh text replay performs
that check on a reparsed source query. The SAT front door still
returns models through the normal solver for mutated formulas. This
certificate supplies source replay within Axeyum. External Lean proof
export is outside this change.

Accept the structural matcher after the original three inputs decide
at their fixed deadline, fresh and retained checks agree, a changed
factor yields SAT and rejects the certificate, and the pinned
regression audit finds no correctness regressions. A more general
ring normalizer would need independent work limits and proof coverage.

At `ca3198008`, all three original sources decided with fresh and
retained replay. The changed-factor control returned SAT and rejected
the original refutation. All 101 prior UNSAT reports retained their
evidence kinds and trust flags, and the 221-source solve categories
and model replay outcomes matched the previous archive.
