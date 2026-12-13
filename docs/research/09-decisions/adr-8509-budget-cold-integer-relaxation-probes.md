# ADR-8509: Budget cold integer relaxation probes

Status: proposed
Date: 2026-12-13

## Context

After removing arena copies from equality probes, snapshots of the
pinned arithmetic input reached the cold LP simplex loop. The online
theory checked its deadline before the probe, but the LP collector
and simplex each received an unbounded call.

## Decision

Pass the online theory's absolute deadline through both cold integer
LP feasibility entry points, including the opaque-application
relaxation. Charge constraint collection and simplex to the same
deadline. An expired or interrupted probe contributes no theory
propagation or conflict. Existing untimed LP core extraction and
self-checking callers keep their explicit unbounded policy.
