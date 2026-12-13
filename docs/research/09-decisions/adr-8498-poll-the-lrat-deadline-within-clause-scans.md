# ADR-8498: Poll the LRAT deadline within clause scans

Status: proposed
Date: 2026-12-13

## Context

The instrumented export worker spent more than three seconds on a
BV input and returned no Alethe proof. A stack sample placed it inside
RUP hint reconstruction. The existing deadline poll between DRAT
steps cannot interrupt one expensive active-clause scan.

## Decision

Use the existing deadline and poll cadence within RUP propagation
sweeps and RAT candidate discovery. Propagate expiry as interrupted
elaboration, without emitting a partial proof or treating an
interrupted RUP search as a failed RUP check. Use the same engine
without limits for untimed elaboration.
