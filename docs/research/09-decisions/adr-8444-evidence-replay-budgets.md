# ADR-8444: Preserve certificate identity across reparsing and bound BV proof attempts

Status: accepted
Date: 2026-12-12

## Context

The [evidence review](../../plan/notes/solver-review-c.md) found three ways
for a check on a new arena to disagree with retained replay. An array premise
could index outside the arena. A speculative difference-logic scan left an
internal symbol behind. Arithmetic searches could allocate negated literals
in a different order from replay. Two more inputs exhausted the worker during
Alethe production although the direct clausal proofs were small.

## Decision

Check certificate term indices before array matching. An in-range ID is
only a candidate. Keep all existing premise checks. Run numeric DL evidence
probes in scratch space, committing extensions on success. Intern negative
arithmetic atom literals in abstraction order during certificate generation
and checking. Keep the proposition, polarity, theory and term comparisons.
Decision-only arithmetic calls need no additional negative literals.

Bound each Alethe multiplier fold by 100,000 result bit-tree nodes. Recompute
the count using the shift-add recurrence with projected operand sizes before
constructing the tree. Even two bare symbols produce 77,256 nodes at width
eight and 370,285 at nine. The cutoff preserves the former and excludes the
latter. Width ten already exceeds the cutoff even with one-node operand bits.
The producer declines and the checker refuses over-budget steps. Share only
the resource check. Each side still builds the expected terms independently.
This applies to the expanded representation and imposes no bit-width limit
on clausal proofs.

The integrated reconstruction sweep at `ee75bd092` also exhausted an 8 GiB
worker on the 65-bit multiply. The lowered proof and its prefix checker
replace multiplication with additions, bypassing the direct fold limit.
Charge each distinct reachable width-w multiply 2w²(w−1) operand projections
before lowering. A ripple-carry output bit i uses two inputs plus four
per preceding carry stage. Summing over bits gives 2w² for each of w−1
adds. Decline above 100,000 projections per query or on count overflow.
This allows one 32-bit multiplier (63,488) and declines two distinct
ones or a single 65-bit multiplier (540,800). This estimate excludes the
size of projected operands and is specific to this expansion.

For timed QF_BV evidence give the optional Alethe attempt half the remaining
budget. Reserve the balance for clausal proof generation. A direct get-proof
request has no clausal fallback and can spend the full deadline on Alethe.
Thread the deadline into the BV decision, both proof searches and forward LRAT
elaboration. Consume only completed elaborations. Preserve untimed calls and
the separate source-prefix reconstruction path.

## Consequences

Scratch space costs one arena clone on the numeric path. Interning costs at
most one extra negation per atom. Sharing the deadline can change proof type
and trust steps. A DRAT proof checked against regenerated CNF still trusts
bit-blasting. The half split is a policy choice, with no claim of optimality.
The node cap covers one fold, excluding command copies, label bytes, other
operators and aggregate memory. The deadline is cooperative. Parsing,
construction, rechecking, reconstruction and rendering can still overrun.
Retain process limits for diagnostics. A compact representation with
independent checking would permit larger multipliers without expanding
the same subtrees. Falling back by accepting an unchecked Alethe step or
equating arena-local IDs across queries would weaken the evidence contract.
