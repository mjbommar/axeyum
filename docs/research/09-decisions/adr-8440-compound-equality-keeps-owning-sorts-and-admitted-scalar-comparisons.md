# ADR-8440: Compound equality keeps owning sorts and admitted scalar comparisons

- Status: Proposed
- Date: 2026-12-12
- Depends on: ADR-7840, ADR-8040

## Finding

Four native probes on the typed-array parent produced one positive scalar
control and three failed congruence checks: two independently represented equal
algebraic Reals became unequal inside a sequence and datatype constructor;
pointwise equal finite Bool-index arrays became unequal inside a datatype.
These are ground-evaluator results,not observed wrong solver verdicts. The
before log is retained outside the checkout. No analytic-series certificate is
involved.

## Decision

Compare compound values using their owning term sort and arena metadata. Reuse
the existing array extensional algorithm through its comparison policy;do not
copy domain-coverage mathematics. Datatype fields use constructor-declared
sorts;sequence elements use the declared component sort. Real fields use exact
numeric equality;Float and RoundingMode fields retain their canonical semantic
encodings. Different constructors and unequal fields remain unequal.

Admitted flat-sequence equality must return a checked Boolean using the shared
admitted scalar comparator for each pair. It must not fall through to a legacy
structural or unbounded numeric comparator after an aggregate reservation.
Keep vector/visit admission explicit. Datatype/nested-compound admission and
WASM declaration/model formats remain separate pending work;this repair does
not make those unadmitted routes public.

## Required evidence

Retain the three failing probes and scalar control,then exercise unequal
constructors/fields,FP NaN and signed-zero semantics,RMode completion,nested
fields,malformed arities and cumulative admitted comparison refusal with a
positive control. Run nonzero IR/binding suites and Clippy/MSRV checks. Remove
selected guards only in snapshots and require exactly one test to fail. Keep
existing frozen typed-array runtime evidence separate from the later repair.
