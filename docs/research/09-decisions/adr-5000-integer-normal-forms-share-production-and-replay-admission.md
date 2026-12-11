# ADR-5000: Integer normal forms share production and replay admission

Status: implementation in progress
Date: 2026-12-10

## Context

Homology requires integer Smith forms and independent replay of their source
boundaries. Native normal forms already produce transforms and check identities,
unimodularity and canonical shape. Their reduction cap and checked dimension
products do not admit retained transforms, conversion, arithmetic, fallbacks or
replay. The foundational DAG requires semantics, representation and evidence
contracts before new exposure.

## Decision

Implement reusable admitted integer normal-form production and checking before
WASM normal-form/homology routes. Preserve the native mathematical obligations:
Hermite U*A=H with integral unimodular U and row-style Hermite shape; Smith
U*A*V=D with integral unimodular U,V and nonnegative diagonal invariant factors
with the divisibility chain and trailing zeros. No kernel admission is implied.

One caller-owned allowance spans input scans/conversion, search, independent
replay, retained matrices and output projection. Charge work and storage before
the corresponding loops, clones, grids and temporaries; check target dimensions
and addressability separately. Count square transforms as well as the rectangular
source. Quotas are cumulative and dropping a temporary does not refund them.
Logical admission is not a hard heap or CPU limit.

The initial arithmetic domain matches native machine-integer reduction, with
checked coefficient extraction and arithmetic. Unrepresentable inputs and
intermediates receive typed representation declines, separate from work/storage
refusals and invalid receipts. Do not enter symbolic multiplication/determinant
fallbacks under an integer-only cost model. Wider exact arithmetic needs its own
admission implementation; pool availability does not establish it.

Bind complete expected source dimensions and entries before expensive replay.
Recheck product identity, integral unimodularity and canonical shape independently
of pivot search. Producers recheck before returning a certified result. The
same allowance supports multiple matrices/degrees; caller reuse cannot replenish
it. Homology additionally requires canonical complex identity, full dimension
coverage, boundaries, chain compositions and all claimed invariants.

Keep existing native algorithms available while the admitted path is completed.
A reusable budget alone is a prerequisite, not an admitted algorithm or exposed
WASM operation. No arbitrary small-dimension cap substitutes for accounting.

## Validation and completion

Use ordinary matrices/complexes, unchanged genuine receipts, scalar/quota
predicates and positive controls. Validate both guard predicates and entry-point
calls with isolated deletions, each killing exactly one designated test. Native
check/Clippy/focused/fullCAS and broad/kernel integration gates precede exposure.
Actual wasm32 debug/release, Node/browser and worker UI checks establish their
finite observed outcomes, never universal correctness or a benchmark speedup.

The broad WASM expansion remains active. This ADR establishes no new public
WASM route or completed admission claim.

## WASM wire contract

Use the integer_normal_forms family with capabilities, smith_normal_form,
hermite_normal_form and check operations. Matrices have u32 rows/cols and
row-major signed i128 decimal strings; outputs use canonical decimals. Version
receipts as axeyum.integer_normal_forms.v1, with separate Smith/Hermite claims
and complete source/transformation matrices. Imported checking requires an
independent expected source. Wire receipt fields alone establish no conclusion.

Share one native allowance across conversion, production, native and imported
replay, and projection. Admit raw scalar bytes before scanning/parsing, matrix
cells/native expression storage before growth, and encoded payload before
projection. The existing outer CAS byte cap precedes raw JSON parsing; normal-
form limits govern subsequent typed conversion. u64 limits use decimal strings.
Output admission uses a conservative serialized-size estimate; diagnostics have
a separate bounded envelope. These are logical estimates, not hard heap or
wall-clock limits. Unknowns carry no partial certified receipt. Recheck produced
wire receipts through the imported checker before returning them. All results
explicitly distinguish native replay from kernel admission.
