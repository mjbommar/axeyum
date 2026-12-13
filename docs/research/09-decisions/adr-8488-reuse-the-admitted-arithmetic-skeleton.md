# ADR-8488: Reuse the admitted arithmetic skeleton

Status: proposed
Date: 2026-12-13

## Context

Arithmetic admission builds the exact Boolean skeleton and initial theory
lemmas. When the online probe declines, the fallback used to rebuild the
same state before starting its first search round.

## Decision

Retain the admitted solver for fallback. The online probe borrows the
arena and assertions, so it cannot invalidate the stored term identities
or mutate the fallback state. An oversized preflight drops its temporary
solver before invoking the existing bounded probe. An expired build does
not start search. Both online and fallback work draw from the caller
deadline.

This removes duplicate construction when fallback runs, at the cost of
keeping the admitted skeleton live during the online probe. The evidence
producer still uses its certificate-specific constructor.

## Verification

A real-arithmetic contradiction reaches fallback and the phase counters
require one skeleton build and one fallback solve. The full arithmetic
DPLL unit suite checks admission, deadlines, initial lemmas, proof replay
and incremental controls. Release comparisons must report peak memory
and decisions in addition to wall time.
