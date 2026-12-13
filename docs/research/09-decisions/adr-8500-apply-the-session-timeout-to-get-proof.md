# ADR-8500: Apply the session timeout to get-proof

Status: proposed
Date: 2026-12-13

## Context

Standalone Alethe proof export uses a deadline. The session has a
separate emitter sequence that ignores its effective timeout. In
Node WebAssembly a pinned BV proof request under a three-second
setting reached a twelve-second worker watchdog.

## Decision

Use the standalone exporter's checked fragment sequence for session
proof requests. Each get-proof command uses the effective session
timeout as its own budget and the exact eligible assertion stack of
the preceding UNSAT check.

Return the existing unsupported response, with a timeout detail,
when the exporter runs out of time. Keep the earlier UNSAT response
and its proof eligibility. A later get-proof can retry with a
different timeout without re-solving the assertion stack.
