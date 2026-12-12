# Lane: Solver architecture and SMT-LIB performance

<!-- plan-section: lane-status -->

**Solver architecture (`WIP`, solver-architecture, 2026-12-12).** Reviewed the end-to-end solver path and measured a wide-list traversal improvement. The freshness checker now reads the complete ledger and reports 16 stale divisions. Full walks on 20 pinned QF_UFLRA inputs took 12.7–12.8 ms versus 36.7–38.5 ms previously. Word-only fallback now shares the prepared forms and all 98 SMT-LIB library tests pass. A typed-parse sample reached 80/80 across four datatype divisions. Refresh the paired board on one solver revision. See the [implementation plan](../notes/solver-architecture.md).
