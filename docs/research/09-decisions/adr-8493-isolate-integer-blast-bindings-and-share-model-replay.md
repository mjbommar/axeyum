# ADR-8493: Isolate integer blast bindings and share model replay

Status: proposed
Date: 2026-12-13

## Context

The pinned evidence sample found an AUFLIRA input on which a second
integer blast attempted to declare a fresh 11-bit helper using a name
already occupied by a 32-bit helper. A QF_RDL worker hit its watchdog
while evaluating an original assertion against a fixed projected model.
The combined replay created a new evaluation memo for every assertion.

## Decision

Skip occupied internal names whenever the integer blast chooses a fresh
symbol. Each invocation keeps its own source-to-helper map, including
when two calls use the same width. The user namespace stays separate.

Reuse one evaluation memo across the original assertions under the
same projected assignment. Keep the original short-circuit on a failed
assertion and release the memo before constructing the returned model.
The change shares work between assertions without changing the
evaluation rule or the scope of the replay.

## Verification

The repeated-blast control keeps distinct bindings across three calls
at widths 32, 11 and 11 in one arena. Integer blast and combined solver
tests pass. The original AUFLIRA and QF_RDL inputs remain the release
controls for the two changes.
