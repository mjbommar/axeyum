# ADR-8448: Replay arithmetic universals by exact half-line coverage

Status: accepted
Date: 2026-12-12

## Context

Discharging a quantified assertion and checking the remaining ground constraints
can produce a model with no certificate for the original binder. Five small
[review C](../../plan/notes/solver-review-c.md) cases reached SAT through
valid-universal elimination, vacuous elimination or Fourier-Motzkin. All failed
source model replay. Trying one value for the binder would be unsound.
Re-running the same eliminator would duplicate its assumptions.

## Decision

On unsupported-domain evaluation of a single top-level Int or Real universal
without an attached certificate, check a sufficient condition independently
of the dispatch path. Admit only total arithmetic over scalar constants,
the binder and typed free assignments. Bound the syntax walk at 4,096 tree
occurrences and depth below 128. Refuse nested binders, missing values,
partial operations and arithmetic failures. Never fix a universal binder to
the model's entry for that symbol.

Normalize a comparison into an affine difference below or at zero, recording
strictness. Specialize the free symbols to their returned values. Zero slope
gives a constant truth value. Otherwise the sign of the slope determines a
half-line and exact rational division gives its endpoint. Two opposite rays
in a disjunction cover the line if they overlap, or touch with at least one
closed endpoint. A single nonnegative square also succeeds when the two
factors are the same term. This uses the arithmetic checker and IR only.

## Consequences

The real coverage condition suffices for integers. It can decline a true
integer formula with a gap containing no integer. A decline does not refute
the model. Existing source certificate checks retain priority and a failed
certificate is never rescued. There is no change to search or public proof
formats. The 400 ordered pairs of real half-lines on five endpoints have
independent evaluator checks in all induced cells. Negative controls cover
changed assignments, gaps, strict endpoints, binder shadowing and squares.
