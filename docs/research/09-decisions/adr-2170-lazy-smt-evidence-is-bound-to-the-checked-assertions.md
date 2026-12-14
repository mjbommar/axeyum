# ADR-2170: lazy-SMT `unsat` evidence is bound to the checked assertions, lemma by lemma

Status: proposed
Date: 2026-11-26
Index-summary: `Evidence::check(arena, assertions)` for `UnsatArithDpll` and `UnsatLraDpll` now runs `verify_for`, which rebuilds the Boolean abstraction of `assertions`, requires the carried skeleton to equal it, and requires every lemma literal to be its own proposition's atom (same term, polarity and theory) before re-running the internal `verify`; before this both variants re-ran `verify(arena)`, which never reads `assertions`, so a refutation of P was accepted for any satisfiable Q in the same arena. Comparing the skeleton alone (the old `verify_for`) was not enough: propositions are numbered by first-seen order, so `[x>=1, x<=0]` and `[x>=1, y<=0]` share a skeleton and P's lemma closes Q's. The lazy-real producer self-checks with the same bound check.

## Context

`Evidence::check(arena, assertions)` is documented as re-validating the
evidence *against the original assertions*. Most certificate kinds do that:
they recompute from `assertions`, or look their premises up in them. Two
lazy-SMT kinds did not:

- `Evidence::UnsatArithDpll` dispatched to `ArithDpllRefutation::verify(arena)`.
- `Evidence::UnsatLraDpll` dispatched to `LraDpllRefutation::verify(arena)`.

`verify` checks that each lemma's literals are theory-unsat and that the
skeleton together with the lemma clauses is propositionally unsat. It never
reads `assertions`. A refutation of P was therefore `Verified` for any Q
checked in the same arena, including a satisfiable Q.

`ArithDpllRefutation::verify_for` already existed, and the producer used it to
self-check. It compared the skeleton with a rebuilt abstraction of the
assertions. That closes one attack and leaves a second open:

- **Different shape.** P = `[x >= 1, x <= 0]` and Q = `[x >= 5, x <= 0 ∨ y <= 0]`.
  The skeletons differ, so the skeleton check rejects Q.
- **Same skeleton, different atoms.** Q = `[x >= 1, y <= 0]` is satisfiable.
  Atom propositions are named `__atom_<n>` / `!lra_atom_<n>` in first-seen order
  and declared idempotently, so P and Q both abstract to `[p0, p1]`. P's lemma
  maps `p0 ↦ 1 <= x` and `p1 ↦ x <= 0`. Replayed against Q, that lemma is still
  theory-unsat, and its clause `¬p0 ∨ ¬p1` still closes the skeleton. Nothing
  checked that `p1` means `y <= 0` in Q.

The soundness argument for these certificates needs both bindings. Every model
of the checked assertions induces an assignment to the propositions through
*the checked problem's* atom map. The skeleton holds under that assignment only
if the skeleton is that problem's abstraction. A lemma clause holds only if
each of its literals is the literal of its proposition's atom *in that map*.

## Decision

**For both lazy-SMT kinds, `Evidence::check` runs `verify_for(arena, assertions)`.
`verify_for` (1) rebuilds the abstraction of `assertions` on a cloned arena and
requires the carried skeleton to equal it, (2) requires every lemma literal's
proposition to be an atom of that abstraction, with the literal equal to the
atom term (`truth`) or its negation (`¬truth`) and, for arith-DPLL, the same
theory, and only then (3) runs `verify`.**

- `LraDpllRefutation::verify_for` is new. It returns `Ok(false)` for
  assertions outside the pure Bool/Real fragment the certificate covers.
- The lazy-real producer (`finish_certified_unsat`) now self-checks with
  `verify_for`, as the arith-DPLL producer already did. If the producer and the
  consumer's binder ever disagree, the result is a `Backend` soundness alarm at
  production time instead of a silent `Failed` at check time.
- The theory field is bound because it chooses the decider. An integer decider
  proves `0 < x < 1` unsat and a real decider does not, so a lemma whose atom
  is relabelled from Real to Int would be unsound.

Every lemma literal comes from the abstractor's atom table. That holds for the
loop's conflict lemmas (`record_lemma`) and for the static bound lemmas
(`static_lemma_literal`), and no producer path adds atoms after the
abstraction. Condition 2 therefore rejects no certificate an honest producer
emits. The producer-side self-check enforces this on every run.

## Consequences

- `tests/evidence_assertion_binding.rs` holds the soundness-negative tests. For
  each kind, a refutation of P is presented for a satisfiable Q, both with a
  different shape and with the same skeleton. The same-skeleton test also runs
  against `ArithDpllRefutation::verify_for` directly. Before this change five
  of the seven tests failed. The two positive controls (each certificate checks
  for its own problem) passed both before and after.
- Mutation controls. Skipping the lemma-literal loop in both `verify_for`s
  kills exactly the three same-skeleton tests: arith evidence, lra evidence,
  and arith `verify_for`. The different-shape tests still pass, because the
  skeleton check rejects them. Deleting the `theory` comparison kills no test:
  `dpll_lia::tests::verify_for_binds_the_lemma_theory_to_the_atom` still
  passes, because the integer decider declines real-sorted literals on its own.
  The comparison is defence in depth, and that test does not guard it.
- Checking one of these certificates now costs one arena clone and one
  abstraction pass on top of `verify`. Measured on the 126 `unsat-arith-dpll`
  checks in `tests/rules_as_code_examples.rs` (debug build, one thread, same
  host, before and after): total 24.08 s → 24.59 s (+2.1 %), median per check
  6.04 → 6.51 ms. The total is dominated by `verify` on the largest files
  (max 4.92 → 4.94 s).
- Out of scope, recorded for follow-up. These checks still do not bind to
  `assertions`:
  - `Unsat(Some(UnsatProof))`: `recheck` checks only the carried DIMACS.
    `recheck_for_bool_terms` exists, but the encodings producers use are not
    all the plain bit-blast of the checked assertions.
  - `UnsatAletheProof` and `UnsatArithAletheProof`: `assume` steps are not
    matched to the assertions.
  - `UnsatFarkas`: the atoms are not re-derived from `assertions[origins[i]]`.
  - `UnsatSos` and `UnsatDiophantine` without a Lean module.

  The string kinds (`UnsatWordClash`, `UnsatRegexEmptiness`,
  `UnsatStringLength`) are self-contained by design (ADR-0061) and are not on
  this list.
