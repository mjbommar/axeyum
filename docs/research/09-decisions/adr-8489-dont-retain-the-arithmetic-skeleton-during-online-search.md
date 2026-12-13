# ADR-8489: Release the admission skeleton before online search

Status: proposed
Date: 2026-12-13

## Context

ADR-8488 removed a duplicate build but kept fallback state live while the
online engine allocated its own state. The 221-input regression sweep
established no latency gain. A repeat on the complete 27-input historical
QF_LIA loss list found the same verdicts in all 24 complete pairs, with
peak RSS higher on 20 and a median increase of 8.7%. Both revisions hit
the worker watchdog on the remaining three inputs.

## Decision

Restore the earlier lifetime in which preflight drops the Boolean
skeleton and the fallback rebuilds on demand. Preserve the oversized
probe's recorded outcome from ADR-8487. Add opt-in phase breadcrumbs
around the integer-box and linear-integer dispatch stages so an
interrupted search can report the work that was active.

## Verification and follow-up

The historical population is a development comparison. The new phase
breadcrumbs identify integer-box bound proving on RC-09 and RC-11,
and Diophantine elimination on RC-15. Those phases need deadline
coverage independently of arithmetic skeleton admission.
