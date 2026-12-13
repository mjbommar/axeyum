# ADR-8503: Keep source acknowledgements through array lowering

Status: proposed
Date: 2026-12-13

## Context

Full sessions accept declarations and assertions without acknowledging
them when print-success is enabled. Constant-array substitution can
remove both source commands from the lowered script, so the term stream
alone cannot recover their response positions.

## Decision

Capture removed source positions during array lowering for session
parses. Record payload-free acknowledgement events in source order while
print-success is enabled, for typed assertions and newly registered
constant or function declarations. Emit those events in full sessions.
Repeated declarations that reuse an existing ID still require a
separate recoverable error path. Source-only fallback, sort and
datatype declarations, and definitions remain outside this increment.
