# Lane: solver-finite — search, encodings and ground theories

<!-- plan-section: lane-status -->

**Solver review A (`WIP`, solver-finite, 2026-12-12).** The [lane record](../notes/solver-review-a.md) covers the first BV comparison, query replay and the XOR fallback. Forty QF_BV sources yielded seven SAT and 33 UNSAT decisions. Ten unsupported bvite inputs have separate translated controls. The review found DIMACS overflow, a structural key collision and a zero-conflict fallback bypass. Integer optimization now requires a checked ray for unboundedness. Multi-predicate Horn refutations need a source derivation. Offline cover certification rechecks every accepted row. The interpolation checker tests actual vocabulary and nested sort scanning preserves sharing. The release solver run passed 2,390 tests and search passed 156. Ground theories, CAS, distributed search, full kernel testing and integration remain open.

<!-- plan-section: landed-changes -->

| 2026-12-12 | `3fbdfbbb9`, `c304e8f42`, `6811b822b`, `beacdcd42` | Reject overflowing DIMACS numbers, compare native BV routes with source controls, preserve symbol namespaces in query keys and honor caller limits across XOR fallback. |
| 2026-12-12 | `5c6f9ee1d`, `53a6a0c5c`, `17d0f8061`, `d353b1c94` | Check objective rays and remaining budgets, cardinality sorts and MaxSAT witnesses. Require original Horn clauses for multi-predicate refutations. |
| 2026-12-12 | `49b88464b`, `10da56954`, `837a50d60` | Check interpolant syntax, scan shared sort components once and replay offline cover proofs even for rows marked passed. |
