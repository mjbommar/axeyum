# ADR-8501: Acknowledge successful session scope changes

Status: proposed
Date: 2026-12-13

## Context

The session contract audit saw successful push, pop and
reset-assertions commands yield no response even when
print-success was enabled.

## Decision

Emit the existing success response for these three recorded
source commands after the transition succeeds, when running the
full session with print-success enabled. A failed pop keeps its
error response and does not acknowledge a transition. The
verdict-only helper still emits only check results.
