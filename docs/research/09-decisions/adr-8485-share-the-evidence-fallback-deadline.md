# ADR-8485: Share the deadline with evidence fallback search

Status: proposed
Date: 2026-12-13

## Context

The evidence front door establishes a deadline before ingestion. In the
generic evidence path, speculative proof attempts ran first, then arithmetic
DPLL and automatic solve each received the original relative timeout. A
caller could spend time producing evidence and then start a second full
search budget.

## Decision

Compute the remaining duration at entry to the arithmetic DPLL probe and
again at entry to automatic solve. Skip the probe when the deadline has
expired and return a timeout if automatic solve has no time left.
Preserve the caller's requested timeout in report provenance. Calls without
a deadline retain their untimed behavior.

## Evidence and boundary

An expired-deadline regression starts from the Gauss source's parsed
assertions and requires an explicit timeout before automatic search. This
addresses the timeout reset at those two fallback boundaries. Cooperative
deadline overshoot inside individual phases remains measurable.
