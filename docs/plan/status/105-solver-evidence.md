# Lane: solver-evidence — proof replay, quantifiers and telemetry

<!-- plan-section: lane-status -->

**Solver review C (`WIP`, solver-evidence, 2026-12-12).** The [evidence review](../notes/solver-review-c.md) verifies 73/88 previously unchecked UNSAT paths with timed production and two more offline. Eight lack a faithful subject, one array remains bare and four induction claims have only residual checks. Keep export, replay and kernel admission separate. Reconcile joint measurements after integration.

<!-- plan-section: landed-changes -->

| 2026-12-12 | `f5af35925`, `32bfcbae0`, `207c4f73e`, `e1b02b30c` | Reject foreign array indices and stabilize DL, LIA and LRA replay on fresh arenas. |
| 2026-12-12 | `64e5bb3ea`, `0c092ef21`, `a7082e65e` | Bound expanded multiplier folds and timed BV proof work, then repeat the 88-source sweep under process limits. |
