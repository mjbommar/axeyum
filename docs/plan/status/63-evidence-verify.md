# Lane: evidence-verify — evidence is checked against the problem it certifies

<!-- plan-section: lane-status -->

**Evidence binding (`WIP`, evidence-verify, 2026-11-27).** `Evidence::check`
for `UnsatArithDpll` and `UnsatLraDpll` now runs `verify_for`: the carried
skeleton must equal the rebuilt abstraction of the checked assertions, and every
lemma literal must be its own proposition's atom (term, polarity, theory).
Before, a refutation of P was accepted for any satisfiable Q in the same arena
(ADR-2170, proposed; 7 tests in `tests/evidence_assertion_binding.rs`, 5 failed
before). Next, still unbound to the checked assertions: DRAT `Unsat(Some)` (a
bound `recheck_for_bool_terms` exists), Alethe and arith-Alethe `assume` steps,
`UnsatFarkas` atoms, and Sos/Diophantine evidence without a Lean module. Detail:
[ADR-2170](../../research/09-decisions/adr-2170-lazy-smt-evidence-is-bound-to-the-checked-assertions.md).

<!-- plan-section: landed-changes -->

| 2026-11-27 | `a50579397` | Lazy-SMT unsat evidence bound to the checked assertions (ADR-2170): a refutation of P no longer certifies Q. |
