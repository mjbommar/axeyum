# ADR-8455: Share the remaining budget with quantified proof search

Status: accepted
Date: 2026-12-12

## Context

After solving a query, the evidence front door can repeat quantified
search to recover a portable instance set. The retry used the full
original solver timeout even when the decision had consumed part of it.
The induction budget probe measured the decision and report separately.

## Decision

Pass the report's original evidence deadline to the optional quantified
retry. Check expiry before existential elimination and measure the
remaining time again before starting the search. Leave the decided
verdict intact if the retry declines. The unbounded path keeps its
original search configuration.

## Limits

The retry shares time with the initial decision. This change does not
interrupt preprocessing, portable certificate construction or Lean
reconstruction. It also does not modify the report validator or make
the original solver timeout a strict wall-clock limit. Timed and offline
evidence availability remain separate. See [the review record](../../plan/notes/solver-review-record.md).
