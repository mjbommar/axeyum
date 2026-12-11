# WASM homology and integer normal-form admission review — 2026-12-10

Source-only review; no new route, execution result, acceptance counterexample,
certificate construction or performance claim. Existing dated timing comments
are historical measurements, not measurements of this WASM package.

`SimplicialComplex::from_maximal_simplices` clones/sorts/deduplicates each input
vertex list, then enumerates every nonempty subset. Its 62-vertex check protects
the u64 representation; it is not a request work or retained-face budget.
Admission must precede copying/sorting and subset traversal, account for repeated
faces even when deduplication discards them, and track retained vertex slots,
keys, dimensions and output bytes. Target addressability is separate.

`boundary_matrix` clones canonical face lists, clones row-index keys and
allocates a dense row-by-column matrix. Checked rows*cols prevents address
arithmetic overflow but does not establish a memory allowance. Charge these
structures, face-deletion temporary lists and lookups before allocation/work.

`homology` retains each boundary plus U,D,V for every degree through dim+1.
Smith reduction uses checked i128 arithmetic and a pivot-refinement cap, but
allocates work and square transformation grids and performs row/column/gcd
work inside each step. A shared budget must span every degree, native admission,
output conversion and imported replay. Numeric overflow remains a typed decline;
the loop cap is not sufficient byte or cumulative arithmetic admission.

Replay rebuilds boundaries and checks consecutive composition zero, boundary
identity, U*boundary*V=D, unimodularity, Smith shape/divisibility, Betti/torsion
values and Euler consistency. Wire replay must bind canonical expected complex,
coefficient ring Z and full dimension range, require exact key populations and
matrix shapes before arithmetic, and distinguish full homology from an explicitly
requested degree range. The current top-level sequence derives its traversal
from the receipt dimension; a future full-complex contract must separately check
that dimension against the expected complex. This is a source observation and
prospective contract obligation, not a reproduced invalid acceptance.

`is_unimodular` tries Bareiss then generic determinant; multiplication can fall
back from checked integer to symbolic computation. An admitted route needs
explicit costs/refusal for fallback paths as well as successful integer paths.
Imported arbitrary symbolic matrix entries must not silently widen an integer
receipt contract. Reuse admitted exact integer matrix primitives where their
actual source/budget contracts fit; compatibility is not established by this
review. Relative/cohomology/cup-product/induced/persistence siblings need separate
source reviews and cannot inherit full exposure from an absolute Z route.

No native certificate check here is a new kernel theorem. Validate ordinary
complexes, unchanged genuine receipts against independent expected complexes,
quota boundaries, and isolated ordinary admission predicates before actual
wasm32 debug/release, Node/browser/UI and broad/kernel validation.

Existing matrix consumer catalog directly enumerates 24 operations, including
Bareiss determinant, RREF/rank and numeric matrix operations. It contains no
Hermite/Smith operation. This catalog observation is narrower than a full
indirect-call absence proof. General matrix max_cells/Evaluation accounting
should not be assumed to admit native Smith transformation grids or homology
face expansion. Source and parsed catalog retained in the review manifest.

## Integer normal-form prerequisites

Source review, not implemented admission or a performance measurement. Inputs
are the current normalforms.rs, matrix.rs, ntheory.rs and homology.rs.

Existing Smith production copies an integer source grid and creates square
left/right transforms before reducing pivots. Hermite similarly retains a work
grid and left transform. Row/column combinations mutate both work and auxiliary
grids, so charging only source rows*cols omits square transform volume and work.
Smith pivot refinement has a dimension-derived cap, but scans, gcd work, row/
column traversals, swaps, sign normalization and divisibility fixups occur
within that cap. The count alone is not a request resource allowance.

Normal-form admission subsequently constructs CAS matrices, multiplies transforms
by the source and checks equality, unimodularity and canonical shape. Integer
products have a symbolic fallback; unimodularity tries Bareiss then generic
determinant. A shared work/storage profile must include these branches or
provide an explicit checked arithmetic refusal before entering an unsupported
branch. It cannot advertise a numeric-only cost model while permitting an
unaccounted symbolic fallback. Constructor and checker costs remain distinct
even where they share exact arithmetic primitives.

The gcd adapter calls native extended_gcd. That routine includes a wide exact
producer at signed representation boundaries, so an admitted machine-matrix
contract must account for that conversion/producer or choose a checked bounded
implementation with explicit refusal. This is a source obligation, not a
reported crash or an operational reproduction. No special input is constructed.

A reusable admission layer should provide one mutable cumulative allowance for
conversion, production, independent replay and retained projection. Required
quantities include target-addressable matrix dimensions and row metadata, all
input/work/transform/replay cells and temporaries, numeric width, scalar work
and iteration limits. Overflow checks on dimension products must precede
allocation; numeric intermediate failures must remain distinct from exhausted
work/storage limits. Logical accounting does not promise a hard heap or time
limit. Any retention release semantics must be explicit, so callers cannot
implicitly reclaim budget while retaining certificates.

Replay binds complete expected source dimensions and entries before expensive
work. It checks U*A=H or U*A*V=D, integral unimodularity and canonical shape/
divisibility, independently of pivot search. These normal-form claims can be
useful standalone as well as for homology. Homology then adds canonical expected
complex, complete dimension coverage, all boundaries, chain compositions and
Betti/torsion/Euler checks, sharing the same allowance across degrees. Import
and publication each need admitted wire decoding/projection and replay; no
resource refusal carries a partial certified full-complex result.

The existing native matrix domain is machine integer reduction. A future wide
integer implementation is a separate capability obligation, not something a
shared rational pool automatically establishes. Reusing generic matrix budget
primitives is a compatibility hypothesis until their precise scope is traced
and tested. Existing timing comments do not measure this package or prove a
new speedup. Native checking is distinct from kernel theorem admission.

Before exposing new normal-form or homology operations: record semantics and
evidence contract in an ADR, implement admitted producer/replay, test ordinary
matrices/complexes and quotas, use unchanged genuine receipts against explicit
expected sources, verify both guard predicates and call sites with isolated
deletions, then validate actual wasm32 debug/release Node/browser/UI artifacts
and the appropriate native/workspace/kernel gates.

Arithmetic review obligation: the admitted path must cover signed division and
remainder as well as checked multiply/add/negation. Existing normal-form source
contains direct division/remainder operations alongside checked helpers; their
preconditions must be established or replaced by explicit checked refusal in an
admitted API. This observation is not a report of an executed failure.

## Isolated source-binding implementation checkpoint

The source review above records the admission obligations. The isolated
b2a041274 implementation now checks full expected dimension before receipt-
bounded traversal. Independently audited native release check/Clippy,36focused
checks/1ignored,2306CAS/11ignored and one ordinary guard deletion PASS on its
recorded source. A followup adds caller-regression coverage and a second deletion;
that followup requires fresh validation. These finite results establish neither
admitted homology execution, WASM exposure, a kernel theorem nor performance.
[Execution status](../../plan/notes/wasm-homology-binding.md).
