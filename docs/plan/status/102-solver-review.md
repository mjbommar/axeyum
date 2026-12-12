# Lane: Solver review and evidence quality

<!-- plan-section: lane-status -->

**Solver review (`WIP`, solver-review, 2026-12-12).** See the [review record](../notes/solver-review-record.md) and [open checklist](../notes/solver-review-checklist.md). Direct explained dispatch respects the memory limit. Quantified UF replay recovered 83 missing source checks over 150 seeds. All 136 SAT models now pass Axeyum replay. The paired diagnostic distinguishes missing evidence from a failed check. The release census found 30 process deadlines in 8,618 paths and two digests shared across populations. Failed source replay no longer credits the residual solver in the tested quantified handoff. Follow the remaining entrances and record each mode before ranking changes. Time-limited attribution, mixed theories, broad workspace, release and browser gates remain open.

<!-- plan-section: landed-changes -->

| 2026-12-12 | `5330aae0e`, `4628ddfa9` | Check source decision attribution, reconcile memberships and expose duplicate hashes for data splitting. |
| 2026-12-12 | `9f6e6581d`, `e53f459e5` | Lift pure UF models after quantified reductions and preserve certified replay across SMT-LIB and Python. |
| 2026-12-12 | `ed728b291`, `32d782873`, `74e193ff8` | Enforce direct explained resource limits, search shared conjunctions once and report actual finite finder attempts. |
