# ADR-8513: Share deadlines inside the source-string ladder

Status: proposed
Date: 2026-12-13

## Context

The word, online, membership and length routes previously received
the original timeout duration independently. If several routes
declined, each could start a fresh timer. The concrete source search
also used only an assignment cap.

## Decision

Start one deadline for the source ladder and pass remaining time to
each configured route. Check the deadline at assignment boundaries
in concrete witness search and before returning a replayed witness.
Retain the node and assignment limits and the existing source checks.
This change does not set the source-first scheduling policy or
replace the outer request's deadline accounting.
