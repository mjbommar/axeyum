# ADR-8040: Admitted flat arrays share scalar checking and extensional equality

- Status: Accepted
- Date: 2026-12-12
- Depends on: ADR-7840

## Decision

Provide native admitted array construction, copying, select, store and equality
for all six existing admitted scalar component sorts. Preserve owning index and
element sorts, including physical BV encodings of FP and rounding modes. Wide
BV components use generic storage. Nested and opaque components remain on the
migration queue; this increment does not claim their admission or JSON exposure.

Use the existing scalar validator, canonical copier and exact equality under one
Budget, including algebraic Real checking/comparison and shared rational-pool
behavior. Copying a legacy map rejects contradictory semantic aliases whose
original update order is absent. Admitted stores implement semantic last-write
behavior and remove values equal to the default at the owning sort.

Keep the ADR-7840 extensional comparison body shared between legacy and admitted
execution through an explicit comparison/admission policy. The bounded policy
must not fall through to an unbounded numeric comparator. Known domain sizes and
finite-coverage decisions have one native implementation.

Admit addressable entry/temporary vectors and nominal retained slots before
allocation, scalar payloads before copies, each comparison before numeric work,
and normalization keys/sort work before rendering and sorting. Normalization
retains the native deterministic display-key order. A bounded formatter enforces
its reserved output size; numeric component limits apply independently of total
formatted bytes. These are cumulative logical accounts, not heap/time quotas.

Enable admitted evaluator array nodes only once every array copy/operation path
has a bounded implementation. Constructor result sorts remain the authority;
no semantic sort is inferred from a physical scalar payload. Existing memo
reuse remains assignment-scoped. Unsupported domains and exhausted allowances
remain explicit declines, with no partial successful value.

## Required evidence

Compare constant/store/select/equality against native evaluation across all
36 scalar index/element pairs, including wide values and FP/RMode ownership.
Exercise finite-domain coverage, missing points, signed-zero/NaN aliases,
algebraic key aliases and independent assignment copies. Discriminate address,
retained-storage, comparison, formatting and cumulative-budget refusals with
same-kind positives. Run nonzero native suites,Clippy,MSRV and actual portable
integration checks for the later binding. Remove each selected guard only in a
snapshot and require the corresponding regression to fail.

No new typed JSON array route, solver-completeness result or kernel proof is
established by this decision record. The full 27-provider migration remains open.
