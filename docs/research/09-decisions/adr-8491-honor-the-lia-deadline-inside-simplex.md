# ADR-8491: Carry the LIA deadline through each simplex solve

Status: proposed
Date: 2026-12-13

## Context

After Diophantine elimination began honoring its deadline, RC-15 reached
branch-and-bound and still hit the worker watchdog. The old B&B loop
checked time between nodes but called the exact-rational simplex without
a deadline. One node could continue pivoting after the caller's budget.

## Decision

Use the caller's absolute deadline in tableau creation, the pivot loop,
row updates and concrete model extraction. If the call gives up after
the clock expires, preserve the timeout classification. The existing
untimed relaxation and core callers continue to pass no wall-clock limit.
A cancelled pivot discards its local tableau.

## Verification

The expired inner-call control declines; its untimed counterpart yields
a rational model. Existing Gomory and relaxation-core controls still
exercise exact integer reasoning. The original RC-15 trace is the release
test for the composed deadline.
