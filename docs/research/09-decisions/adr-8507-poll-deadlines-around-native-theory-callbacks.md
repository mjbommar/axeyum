# ADR-8507: Poll deadlines around native theory callbacks

Status: proposed
Date: 2026-12-13

## Context

The native CDCL(T) driver's search and conflict counters poll the clock
on a fixed cadence. A theory round can submit a whole trail to the
theory between clock polls. On a short search with an expired deadline
it can also reach a final theory check before the next cadence poll.

## Decision

Poll before starting a theory round, every 64 assertions submitted in
the round, and before starting theory propagation and final checking.
After propagation, consume the proposals and any fresh registrations
before yielding at the round boundary. A deadline refusal returns the
existing interrupted outcome without producing a proof. Preserve the
Boolean-only cadence and the behavior of completed theory callbacks.

These are cooperative boundaries. A single theory callback and the
committed proposal batch can still run past the caller time.
