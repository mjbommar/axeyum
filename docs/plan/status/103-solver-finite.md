# Lane: solver-finite — search, encodings and ground theories

<!-- plan-section: lane-status -->

**Solver review A (`WIP`, solver-finite, 2026-12-12).** The [lane record](../notes/solver-review-a.md) covers the first BV comparison, query replay and the XOR fallback. Forty QF_BV sources yielded seven SAT and 33 UNSAT decisions. Ten unsupported bvite inputs have separate translated controls. The review found DIMACS overflow, a structural key collision and a zero-conflict fallback bypass. Broader search, ground theories, CAS, advanced reasoning and integration remain open. C owns the combined checklist, including the new finite_review.rs test path.

<!-- plan-section: landed-changes -->

| 2026-12-12 | `3fbdfbbb9`, `c304e8f42`, `6811b822b`, `beacdcd42` | Reject overflowing DIMACS numbers, compare native BV routes with source controls, preserve symbol namespaces in query keys and honor caller limits across XOR fallback. |
