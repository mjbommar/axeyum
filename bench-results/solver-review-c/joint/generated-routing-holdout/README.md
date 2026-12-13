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
