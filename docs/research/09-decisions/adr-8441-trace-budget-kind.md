# ADR-8441: Preserve solver budget causes in route traces

Status: accepted
Date: 2026-12-12

## Context

The [feedback question](../08-planning/research-questions.md#solver-trace-feedback)
arose while checking the [solver review](../../plan/notes/solver-review-record.md).
A time budget, work limit, memory refusal and preflight refusal require
different remedies. Combining them confounds estimates of the benefit of
allocating more search time.

## Decision

Map each resource-bearing `UnknownKind` to a separate `Budget` variant
with the original detail. Use the existing schema 3 budget `name` member
for `timeout`, `resource-limit`, `memory-limit`, `node-budget` and
`encoding-budget`. Keep the other named local gates and the unclassified
`other` value. Both timed and deterministic forms retain the same shape.
Continue recording `Incomplete` and `Other` unknowns with their kind.
When a shared stop poll observes cancellation, the affected routes use
`Other` with an explicit stop detail. A cancellation is censored for timing.

## Evidence

Six archived regression sweeps contain 448 budget observations labeled
`other`. They include repeats of the same subjects. A test with identical
prose for five distinct limits produced the same label in all five cases.
`identical_detail_does_not_collapse_distinct_resource_causes` now checks
normal and deferred recording in both serializers. The resource-capped
nonlinear query also exposed a producer calling elapsed time a work limit.

## Alternatives

Inferring limits from wording would silently change labels with diagnostics.
A parallel array of causes would require maintaining positional alignment
through every merge, deferred attempt and residual decision correction.

## Consequences

Downstream exhaustive Rust matches on `Budget` need five additional arms.
Closed name validators need the five spellings. Existing captures remain
readable. Their original causes cannot be inferred from `other`. Neither a
decline nor a timeout implies that the formula is unsatisfiable. Restrict
comparisons to explicit cause, route, limits, version and replay status.
