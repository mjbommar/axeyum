# Lane: solver-finite — search, encodings and ground theories

<!-- plan-section: lane-status -->

**Solver review A (`WIP`, solver-finite, 2026-12-12).** The [lane record](../notes/solver-review-a.md) covers the first BV comparison, query replay and the XOR fallback. Forty QF_BV sources yielded seven SAT and 33 UNSAT decisions. Ten unsupported bvite inputs have separate translated controls. The review found DIMACS overflow, a structural key collision and a zero-conflict fallback bypass. Integer optimization now requires a checked ray for unboundedness. Multi-predicate Horn refutations need a source derivation. Offline cover certification rechecks every accepted row. The interpolation checker tests actual vocabulary and nested sort scanning preserves sharing. All 5,184 linear arithmetic calls agreed with independent expectations. All 496 tests across 42 ground suites passed. The release solver run passed 2,390 tests and search passed 156. Review paused after e0a8bac67. Remaining ground theories, CAS, distributed search, full kernel testing and integration remain open.

<!-- plan-section: landed-changes -->
| 2026-12-12 | Nested array scaling | Measure insertion and typed admission through depth 16,384 and verify the shared solver feature scan. |
| 2026-12-12 | Nested array sort admission | Cache component validity and reject malformed nested IDs through declarations and UF signatures. |
| 2026-12-12 | SMT-LIB float reinterpretation | Reuse checked IR validation at the textual cast entry point and run the parser integration suite. |
| 2026-12-12 | Floating-point format admission | Reject malformed IR sort widths consistently across builders and validate valid boundary formats. |

| 2026-12-12 | `3fbdfbbb9`, `c304e8f42`, `6811b822b`, `beacdcd42` | Reject overflowing DIMACS numbers, compare native BV routes with source controls, preserve symbol namespaces in query keys and honor caller limits across XOR fallback. |
| 2026-12-12 | `5c6f9ee1d`, `53a6a0c5c`, `17d0f8061`, `d353b1c94` | Check objective rays and remaining budgets, cardinality sorts and MaxSAT witnesses. Require original Horn clauses for multi-predicate refutations. |
| 2026-12-12 | `49b88464b`, `10da56954`, `837a50d60` | Check interpolant syntax, scan shared sort components once and replay offline cover proofs even for rows marked passed. |
| 2026-12-12 | `4da8fc5a6` | Compare four native linear arithmetic paths over 1,296 formulas and retain 496 ground regression outcomes. |
