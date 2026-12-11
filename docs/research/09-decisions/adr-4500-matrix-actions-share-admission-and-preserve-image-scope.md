# ADR-4500: Matrix actions share admission and preserve image scope

Status: implementation in progress
Date: 2026-12-10

## Context

The native matrix-group bridge performs determinant/inversion work and point
construction before entering permutation-group machinery. Its point ceiling
alone does not admit those phases. Direct signed products also require an
arithmetic argument that reduced inputs alone do not supply. Vector and
projective actions have different order scopes. The foundational DAG requires
semantics, replay and resource contracts before public exposure.

## Decision

Build a reusable admitted native matrix-action path before its WASM adapter.
Start with modular arithmetic, field validation and determinant work; then
complete point/action construction, independent action replay and downstream
group queries. These prerequisites are increments, not the completed exposure.

A caller-owned matrix budget owns the downstream GroupBudget and matrix-specific
usage/limits. All matrix arithmetic, scans and copies charge the same work
allowance used by group construction/checking. Provide a narrow crate-internal
work-charging bridge rather than exposing all private group primitives.
Track actual i128 coordinate/matrix-cell storage and row/map headers separately
from permutation image slots, with checked counters and target addressability.
No dropping temporaries refunds cumulative admission. Logical quotas do not
promise heap or wall-clock quotas.

Use overflow-safe modular arithmetic across the represented prime domain,
reusing existing arithmetic primitives where their preconditions are satisfied.
Do not substitute an arbitrary small-prime cap for that arithmetic work.
A field conclusion requires exact primality: the native deterministic predicate
is usable only within its documented correctness domain. Wider field claims
require independently checked exact evidence; absent such evidence, return a
typed undecided result, not a composite verdict or an assumed field.

Admit primality, elimination/inversion and all copies before work/allocation.
Typed results distinguish invalid shape/residues, nonprime input, unavailable
exact field evidence, representation limits and resource refusal. A singular
matrix has determinant zero; it cannot produce an invertible group action.
Preserve the empty determinant convention for a standalone determinant operation
while retaining positive dimension for an action.

An action receipt binds prime, dimension, action kind, ordered source matrices,
canonical points and corresponding ordered permutation images. Independent
replay reconstructs those obligations under the same request allowance before
publication. It then uses the remaining GroupBudget for admitted construction
and complete property replay. Imported receipts follow that same path.

Vector-action order is the order of the generated matrix group; projective
order is the order of its image on lines. Determinant-one generators establish
a containment property, not generation of a full named classical group.

## Validation and completion

Use ordinary matrices, genuine produced receipts and scalar/quota predicates.
Keep a positive control beside each refusal; isolated guard deletion must kill
exactly one test. Verify full source-bound native/CAS/host populations, Clippy,
actual wasm32 debug/release Node and Chromium/worker paths, workspace/fullsolver
and fresh kernel gates at integration. Preserve independent existing native
paths until their replacement obligations are explicitly discharged.

No new public WASM operation is established by this ADR. Implementation and
fresh validation remain required. No forged receipt, failure trigger,
performance measurement or kernel theorem is supplied here.

## Canonical point enumeration

The admitted projective path generates each representative with first nonzero
coordinate one directly. Iterate that coordinate from last to first and its
free tail in base-p ascending order, preserving legacy lexicographic output.
Count first using N_(d+1)=p*N_d+1; the vector count uses V_(d+1)=p*V_d+p-1.
Compare each multiplication/addition against the degree allowance before
forming it, then check target conversion and complete coordinate/header storage
before allocation. Do not require p itself to fit usize when no such conversion
is mathematically needed. No raw-vector set/deduplication is required by this
algorithm. Equivalence tests on ordinary fields and scalar/quota controls are
required; any measured performance benefit remains unestablished.

## Standalone action data and source-bound replay

Expose native admitted action construction independently of group-order
construction. A valid action can be useful even when downstream group search
or its representation limits decline. Construction returns data; acceptance
requires independent canonical-point and matrix-image replay. Complete
action/order replay also checks that the receipt degree and ordered source
permutations equal the action images before replaying the order certificate.
Matrix-group verification additionally binds its stored permutation-group
source. All phases consume the same request budget; a refusal remains typed.
This does not establish kernel admission or full named-group generation.

## WASM adapter admission and publication contract

The pending adapter must keep the field modulus and matrix entries as decimal
strings on the wire; JavaScript numeric conversion cannot carry the native
i128 domain exactly. Dimension, point indices and array lengths use checked
target conversions. Bound raw decimal length and total nested items/bytes
before parsing or cloning input matrices. Canonical residues are checked by
the native admitted route, rather than silently reducing arbitrary integers.

Keep matrix workspace bytes, permutation image/word/node counters and wire
materialization usage separately visible. Construction, action replay and
order replay share one MatrixBudget/GroupBudget; do not restart the native
allowance for the second phase. Wire conversion/output admission must be
cumulative across the request and checked before their allocations. If wire
work is reported separately, state that distinction explicitly; native usage
must never be presented as a total allocator or time measurement.

The action-only operation publishes independently replayed encoding data with
no order claim. The order operation binds the original field/dimension/action
and ordered matrices, independently replays the action, binds the ordered
permutation images to the order receipt, and replays that receipt. For
projective actions label the conclusion as image order. No arbitrary set of
determinant-one generators may acquire a full-SL/PSL generation claim.
Imported action/order data must use the same replay and cumulative admission
path. A resource or exact-primality-evidence refusal publishes no partial
verified claim. The existing permutation order wire codec should be reused
where practical, rather than defining a second order-checking calculus.

This is the adapter contract, not implementation or evidence of WASM exposure.
Actual debug/release host/browser/worker checks and isolated guard controls
remain required after implementation.
