# ADR-8499: Share the SMT-LIB proof export deadline

Status: proposed
Date: 2026-12-13

## Context

The SMT-LIB proof exporter could start an emitter after an earlier
stage exhausted the budget. Its string gate and confirmation could
also receive fresh copies of the full timeout.

## Decision

Pass the original deadline through ingest. Compute each string
sub-call's remaining budget from that deadline. Before starting an
emitter or checking a generated proof, decline if the deadline has
already expired. Keep the existing absent-proof result for ingest
timeouts.

These admission checks retain the existing checker and emitter
ordering. Individual untimed emitter calls still need their own
cooperative deadline handling where they can run for substantial time.
