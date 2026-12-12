# ADR-8453: Reuse word decompositions within one arrangement leaf

Status: accepted
Date: 2026-12-12

## Context

The search collected free atoms by expanding each representative. It
expanded those same roots again for each output symbol on every model
attempt. On two pinned QF_S instances a one-second budget failed to
stop the worker within sixteen seconds. Sampling found normalization
during word expansion. The candidate loop had no deadline poll.

## Decision

Retain the root decomposition for each original symbol class during that
leaf only. Start each expansion with an empty visiting set. A recursive
result can depend on the path through a cycle, so keep recursion private
to its root. Preserve the ordered free atoms, candidate order and fresh
assignment per attempt. Check the original equalities and disequalities
on every candidate. Poll the deadline between roots and attempts and
propagate expiry as unknown. Preserve the attempt cap.

## Consequences

The leaf retains the sum of the output roots' expanded cell lengths until
it returns. Repeated attempts still allocate values and evaluate the input.
A single expansion or replay can overrun its time budget. Callers still
need a watchdog and must record incomplete outcomes separately from
checked models and refutations. See the [paired runs](../../plan/notes/solver-review-b.md).
