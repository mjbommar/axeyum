# ADR-7840: Array equality needs domain coverage and owning component sorts

- Status: Accepted
- Date: 2026-12-12

## Context and measured findings

Review for structured WASM arrays reproduced five native evaluator failures.
Complete Bool and small BV index domains can have equal pointwise values but
unequal backing defaults. Derived representation equality reports false for
these equal arrays. Separately, constant-array evaluation infers FP and rounding
mode element sorts from physical BV payloads, losing their owning sorts. A wide
BV index with a narrow BV element enters the compact u128-key representation
and valid store/select evaluation panics. Before-fix tests built and ran: two
finite-domain equality failures, then three owning-sort/wide-index failures.
These are evaluator findings, not an observed wrong solver verdict.

## Decision

Keep native backing-value representation equality separate from ground term
array equality. Compare array terms extensionally: check values at every
represented index from either side. Equal defaults complete the argument.
Different defaults require the finite union to cover the entire index domain;
a different default alone is not a witness over a fully overridden domain.

The evaluator knows Bool, BV, rounding-mode and valid FP domain cardinalities.
Int and Real are infinite. For valid FP formats the carrier identifies all NaN
encodings, retains both signed zeros, and has cardinality
`2^(exp+sig) - 2^sig + 3`. Large finite cardinalities need no domain enumeration.
Opaque or nested index carriers without cardinality context return an explicit
unsupported result when defaults differ and represented points do not decide
equality. Empty override sets with unequal defaults already differ because SMT
carriers are nonempty. Do not assume a carrier size from observed model tokens.

Compare compact BV and generic representations as total maps. Compare scalar
Real keys/values through the existing exact numeric equality, and recursively
compare array-valued components. Ambiguous duplicate semantic keys with differing
values decline rather than inventing an update order absent from the value.

Evaluate constant arrays with the owning result sort from the typed arena.
Use compact u128 storage only when both BV component widths fit. FP and rounding
mode remain semantic component sorts; wide BV indices use generic storage.
Keep one native construction body; do not infer semantic sorts from payloads.

## Admission and exposure

These changes repair legacy native ground evaluation. Admitted evaluation still
refuses array sorts until copying, lookup, update, key comparison, normalization,
extensional comparison and retained overrides have explicit cumulative budgets.
No structured WASM array API or kernel-proof claim is introduced by this repair.
The full migration retains arrays, nested sorts and model workflows in scope.

## Required verification

Re-run the five failures with nonzero populations and discriminating negatives.
Check complete finite Bool/BV/rounding/FP domains against pointwise references,
including FP NaN aliases, compact/generic representations, missing points, wide
indices and infinite-domain defaults. Run native library and integration gates,
Clippy, MSRV and relevant solver gates. Isolated guard/routing removals must kill
the corresponding regressions; no mutation in a shared worktree.

Selected finite passes establish only their stated cases. They do not prove all
array semantics, solver completeness, bounded evaluation or WASM exposure.
