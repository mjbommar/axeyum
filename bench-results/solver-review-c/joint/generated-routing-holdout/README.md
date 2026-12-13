# Generated QF_BV routing evaluation

This registration freezes four mathematical families before either
routing arm sees the inputs. It evaluates eager versus lazy bit-blasting
on new generated subjects. Earlier public hardware and regression
results serve as development diagnostics. This cohort supports claims
about the four selected families under these settings.

Each family has one identity and one single-bit mutation at widths
8, 16, and 32. Modular addition followed by subtraction is invertible,
bitwise De Morgan rules hold pointwise, multiplication distributes in
the word ring, and opposite rotates cancel. Negating each identity
is UNSAT. In the mutation, flipping the right side's low bit makes
the disequality true, with the all-zero binding a witness. Width and
mutation neighbors stay in the same group.

Use the [membership file](membership.json) and the locked release
runner from the [hardware protocol](../../../../docs/plan/notes/solver-review-hardware-routing.md).
It uses one process per trial, ABBA or BAAB order, the same solver,
encoding and wall limits for eager and lazy, and an independently
timed source certificate check for UNSAT. Reproduce the source bytes
using `python3 scripts/solver-review-generate-routing-holdout.py`.

Run from the repository root.

```sh
python3 scripts/solver-review-hardware-routing.py OUTPUT_DIRECTORY \
  --membership bench-results/solver-review-c/joint/generated-routing-holdout/membership.json
python3 scripts/solver-review-hardware-summary.py OUTPUT_DIRECTORY \
  --membership bench-results/solver-review-c/joint/generated-routing-holdout/membership.json
```

Retain all 24 inputs and report per-family results. A candidate must
improve mean paired PAR-2 in every family, lose no repeated verified
decision, and produce no expected-verdict disagreement or failed
replay. A passing result qualifies the candidate for more diverse
validation. Preserve zero human preferences and no training approval.

## Results

At `bd3a42c26` the [120 raw trials](trials.tar.gz) and
[validated summary](summary.json) contain no expected-verdict
disagreement or failed replay. Both solve arms replayed all 12 SAT
models in both repetitions and proved nine UNSAT cases in the
separate proof run. The three multiplication-distribution
refutations timed out at every width in both solve arms and in
the eager proof arm's prerequisite solve.

| Family | Eager mean PAR-2, ms | Lazy mean PAR-2, ms |
|---|---:|---:|
| Add/subtract inverse | 1.618 | 2.202 |
| De Morgan | 0.144 | 0.847 |
| Multiplication distribution | 3,002.659 | 3,000.516 |
| Rotation inverse | 0.109 | 0.532 |

Lazy routing increased mean PAR-2 in three families and fails
the registered criterion. Keep the default route. These are
raw-query results with rewriting off, so exercise the product
front door before using the multiplication timeouts to justify
a rewrite change.

The [production-front-door repeat](frontdoor.json) returned a
structured timeout on all three multiplication refutations at the
same three-second limit. Source evidence also returned undecided.
This confirms a product-route gap on these particular identities.
It does not determine whether a prospective word rewrite would be
cheaper than alternate encodings after accounting for proof replay.
