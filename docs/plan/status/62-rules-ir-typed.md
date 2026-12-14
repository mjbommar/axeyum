# Lane: rules-ir-typed — typed rules IR v2 and the solver work its obligations needed

<!-- plan-section: lane-status -->

**Typed rules IR (`WIP`, rules-ir-typed, 2026-12-14).** `scripts/rules_ir.py`
compiles `axeyum.rules-ir/v2` (ADR-2160, proposed): dates, durations with units,
money in cents and exact rationals lowered exactly to QF_LIA, Kleene
three-valued rules with a known/value dual rail, and code and semantic gates
settled by a witness or a checked `unsat`. Six Title 2 regression packs and
three vacuous packs are committed; `rules_as_code_examples` decides every
emitted obligation with checked evidence. Solver work those obligations needed:
top-level `and` flattening in preprocessing, unit-equality elimination and an
extended Gomory pass in integer decisions, and a 2,000-node budget for
deletion-minimization trials. Still open: the 3 s evidence on 357 comes from
arith-DPLL search (10,412 lemmas), not preprocessing; 4579 Diophantine evidence
takes 5 s; unbounded slabs still spend the full 50k-node budget first. Detail:
[`docs/rules-as-code/typed-ir.md`](../../rules-as-code/typed-ir.md).

<!-- plan-section: landed-changes -->

| 2026-12-14 | `a9ab91e93` | Integrated the arithmetic changes with iterative search and deadline handling. All 95 rules tests passed. |
| 2026-11-27 | `aa4fc941c` | Typed rules IR v2 (ADR-2160): dates, units, money, unknown; six Title 2 regression packs decided with checked evidence. |
| 2026-11-27 | `d33ec68a4` | LIA: top-level `and` flattening, unit-equality elimination, extended Gomory, bounded minimization trials (s6314 31 s to 0.17 s). |
