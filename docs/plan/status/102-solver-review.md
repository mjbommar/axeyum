# Lane: Solver review and evidence quality

<!-- plan-section: lane-status -->

**Solver review (`WIP`, solver-review, 2026-12-12).** See the [review record](../notes/solver-review-record.md) and [open checklist](../notes/solver-review-checklist.md). Direct explained dispatch respects the memory limit. Quantified UF replay recovered 83 missing source checks over 150 seeds. All 136 SAT models now pass Axeyum replay. The paired diagnostic distinguishes missing evidence from a failed check. Lexical scoping corrected wrong SAT and UNSAT results. Indexed bindings and scalar call reuse reduced observed 12-second ingestion timeouts from 30 to two across 8,618 paths. Two digests cross populations. Failed source replay no longer credits the residual solver in the tested quantified handoff. Bulk scopes preserve assertions on invalid pop. The command matrix covers 32 keywords and the typed census observed 76 of 82 IR operators. Bounded optimization now declines uncertified results. The release sweep now replays 57 of 64 SAT files. Seven string cases lack flat witnesses. A second timing block exposed startup bias. Quantified deadlines preserve the expiring stage. Clausal, arithmetic and Alethe controls reject mismatched premises. The frontier repeat passed 12 tests with BV timing advisory. Local debug and release Node and Chromium runtime cases passed at a8cc7f86b. Shared deadlines and local scoring reduced two measured overruns with no new decision. Real DPLL abstraction handles 20,000 shared levels on 256 KiB. Four regression sweeps yield 53 unflagged SAT replay diagnostics and zero preferences. Follow the remaining entrances and record each mode before ranking changes. Time-limited attribution, mixed theories, string premise binding, broad workspace and final release gates remain open.

<!-- plan-section: landed-changes -->

| 2026-12-12 | `590e037d4`, `4b3ed3f51`, `5583cd2d2` | Bound real abstraction stack use and audit repeated route observations by source digest. |
| 2026-12-12 | `ab56a6f54`, `d7a5beb56` | Check Gaussian clause inclusion and typed Alethe premises, including negative query and symbol controls. |
| 2026-12-12 | `39464860b`, `a8cc7f86b`, `8d4abeb10`, `c4a0cdbf6`, `a6790224b` | Share UF budgets, exercise browser controls, limit witness scoring and bind six proof checks to source assertions. |
| 2026-12-12 | `fe71e9f5d`, `187afe5f0`, `36c60bbab` | Recover isolated integer witnesses, retain deadline causes and measure route coverage and timing bias. |
| 2026-12-12 | `34847d327` | Guard string optimization and attribution, check declared logic names and reconcile all assurance tiers. |
| 2026-12-12 | `3f8c149c3`, `3cf8b76da` | Compress bulk scopes, keep invalid pops atomic and trace typed command roots over 8,618 input paths. |
| 2026-12-12 | `3380ecf4b`, `dc59142ce`, `c9665a176` | Isolate macro bodies, bound repeated work, sample deadlines during term conversion and compare three admission runs. |
| 2026-12-12 | `5330aae0e`, `4628ddfa9` | Check source decision attribution, reconcile memberships and expose duplicate hashes for data splitting. |
| 2026-12-12 | `9f6e6581d`, `e53f459e5` | Lift pure UF models after quantified reductions and preserve certified replay across SMT-LIB and Python. |
| 2026-12-12 | `ed728b291`, `32d782873`, `74e193ff8` | Enforce direct explained resource limits, search shared conjunctions once and report actual finite finder attempts. |
