# Lane: solver-sessions — inputs and application semantics

<!-- plan-section: lane-status -->

**Solver review B (`WIP`, solver-sessions, 2026-12-12).** See [lane B evidence](../notes/solver-review-b.md). All seven previously unpaired string SAT paths pass source replay in two release runs. The 57 flat passes remain separate. All seven altered assignments failed. The next audit follows Python replay and scoped commands. The 55 errors and unchecked UNSAT remain open.

<!-- plan-section: landed-changes -->

| 2026-12-12 | `62a93a5cb`, `d66540f51` | Replay active string assertions on the returned words and distinguish source coverage from flat coverage in the benchmark and audit. |
