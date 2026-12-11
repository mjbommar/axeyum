# ADR-3500: Permutation-group exposure requires complete admitted chains

Status: implementation in progress
Date: 2026-12-09

## Context

Native permutation groups provide deterministic Schreier–Sims construction,
order and membership receipts, and orbit/stabilizer operations. Enumeration caps
on later group operations do not bound construction or signed-word expansion.
The pre-exposure source review also found missing checking obligations: local
word/orbit consistency and an orbit-size product alone do not establish a
complete stabilizer chain; a non-membership residual needs its fixed-prefix
condition; a stabilizer needs inclusion in the ambient group and a common action.
No forged certificate or operational reproduction is required for this review.

## Decision

Use one deterministic Schreier–Sims producer behind legacy and admitted
construction. Admit degree, nominal work, cumulative temporary image slots,
word/index-code handling and collection entries before growth. Counts are shared
across construction, checking and queries, with no refunds. Target vector
headroom remains independent of configured limits. Keep unknown/resource refusal
separate from mathematical rejection. Avoid identity-image allocations for
identity tests and avoid copying generators solely for orbit traversal.

Construction caches transversal permutations and inverses within each pass and
indexes existing strong generators deterministically. It retains the sifted
residual as new strong information. The residual's origin word prepends the
inverse of the removed transversal factorization to the Schreier word; adjacent
inverse pairs are reduced while streaming this expansion. Certificates still
carry actual origin words, not producer-only caches or completion flags.

The order checker independently recomputes canonical basic orbits from strong
generators selected by the base prefix. It checks original-generator inclusion,
triviality of the terminal stabilizer, and every canonical Schreier generator's
reduction through later levels. Canonical representatives are words in the
appropriate filtered generators; supplied representatives are still checked for
provenance, fixed prefixes and images, but are not trusted to establish the
chain's completeness. Schreier's lemma and the trivial terminal stabilizer then
justify the orbit-size product. Producer completion flags and producer sifting
are not reused by the checker.

Non-membership replay also requires the recomputed residual to fix the earlier
base prefix. Orbit/stabilizer replay checks a common action, both complete order
chains, generator membership in the ambient group, fixed-point action, orbit
closure and the order identity. Signed-word inversion/decoding use total bitwise
complement for the existing signed-index convention, avoiding intermediate
signed negation overflow without changing the representation.

New controls use valid native-produced group receipts and ordinary mathematical
membership/fixed-point/subgroup questions. The latter test the independent
predicates without assembling, serializing or submitting forged proof artifacts.
Lower/raised resource controls and isolated guard deletions validate admission.
No trigger construction or malformed-certificate reproduction is introduced.

## WASM contract

Expose bounded native group order, membership, orbit and stabilizer functionality
through a dedicated CAS domain after the native prerequisite gates pass. Preserve
all original generators, base, strong generators and origin words, transversals,
subjects and relative distinctions in replayable wire receipts. Use decimal
strings for wide orders/counters and signed word codes. Admit input, output and
verification work; verify receipts independently before returning certified
conclusions. Further group routes retain their own admission obligations.

These are logical volume/nominal-work controls, not hard heap/time quotas.
Native legacy entry points retain unconfigured profiles; checked targets and
counter widths can still decline. No benchmark speedup, kernel theorem or
complete WASM-goal claim follows from the counters.

## Validation required

Valid native group order/membership/orbit/stabilizer replay, negative mathematical
predicate questions without forged certificates, lower/raised cumulative budgets,
isolated mutations, native CAS and workspace library tests, and actual debug/
release WASM in Node/Chromium with playground checks. A new native kernel
dependency frame is required after CAS changes; the earlier completed frame is
historical evidence, not validation of this changed CAS source.

## Native checkpoint

Implementation269b43454 passes89 focused group tests, all-target CAS Clippy,
and source-matched full CAS2191/0/11 over2202 actual test names. All25 isolated
mutation controls each kill exactly1 test, with nonzero baselines11/6/1/1/1.
Source frame
`2be09385db736f14fa2cf4660d6a75e20318188fb7cedd003e3cc2562584a8c8`
and exact binary/case audits are recorded in the lane notes. This is native
local validation, not completed workspace/kernel/WASM validation. Standalone
admitted orbit receipts remain to add before the next native dependency freeze;
orbit queries must not depend on the order fitting u128.


## Standalone orbit and WASM codec implementation

Standalone admitted orbit receipts now recompute the action closure directly,
without a BSGS or a representable order. The WASM group domain implements order,
membership, orbit, stabilizer and receipt checking. Its v1 codec preserves the
ordered original generators, full order chain and all membership distinctions.
Orders and signed word codes use decimal strings; terminal residual points use
null. Exact source-statement comparison precedes publication. The projected wire
receipt is decoded and checked by the imported-receipt checker under the same
cumulative native budget. Codec payload admission is separate and cumulative.
Native receipt checking does not claim kernel admission.

The current native orbit checkpoint has93 focused tests and full CAS2195/0/11
across2206 names. Five standalone-orbit mutations each kill one test. The current
WASM bridge has13 focused passing host tests. Full target/browser/workspace
validation and the new live native kernel frame remain pending; the lane tracks
those jobs and preserves their source frames.


## WASM runtime checkpoint

Both debug and release target builds and target Clippy pass. Actual Node and
Chromium each pass7292 runtime checks per profile; playground154 passes per
profile, including receipt replay. The source-bound release artifact audit is
valid. All5 isolated replay mutations kill exactly1 test from baseline1.
Codec controls, workspace checks and the full native kernel frame remain in
progress; this runtime checkpoint does not imply their completion. Exact source
and artifact identities are recorded in the lane notes.


## Direct abelianness extension (isolated implementation)

Abelianness need not require group-order construction or enumeration. The next
admitted native route validates every source permutation's action degree, then
compares generator products pointwise. This avoids allocating either product
per pair. The checker independently tests all pairs for an abelian claim or the
witness pair for a nonabelian claim. Producer and replay consume the same native
work budget; dimension checks precede unchecked group primitives. WASM exposure
will bind the explicit degree and ordered source generators to the receipt.
This extension is developed separately while the earlier source-bound gates run;
it is not yet integrated into the validated main checkout or browser artifact.


The isolated branch now implements the `abelianness` wire operation and claim
variant. Source degree and ordered generators are preserved; nonabelian witness
indices are u32. It uses the existing v1 receipt schema and post-wire replay
pipeline. Two new examples, host checks and shared runtime/browser cases cover
both conclusions and budget refusal. Host and actual WASM validation remain
pending on this branch; earlier main runtime results do not cover this extension.


## Cayley source binding prerequisite (isolated source review)

Before bounded Cayley-table exposure, source review found an explicit original-
generator inclusion obligation absent from native replay. A separate isolated
branch adds that guard: the supplied closed table must contain the original
source generators as well as have the independently verified source order.
Together those establish equality with the named generated group. Existing
product and group-law checks remain. The new control compares ordinary element
sets and uses a guard deletion; no altered certificate is constructed. This is a
source-level finding and unvalidated isolated implementation, not a demonstrated
acceptance or a completed WASM route. Enumeration/storage admission still remains.


### Admitted enumeration primitive

The isolated enumeration branch also adds enumerate_group_admitted. It borrows
source generators, checks their explicit common action degree, and shares native
work/image/key/node admission with later operations. An independent element
ceiling declines before retaining another element. Canonical image order is
obtained by moving indexed permutations into BTreeMap order, rather than cloning
permutations or allocating comparison keys during sorting. Degree/order-chain
construction is unnecessary. This is native infrastructure for several future
routes, not a new WASM endpoint or a completed table/coset admission contract.
Validation remains pending; no performance improvement is established here.


### Cayley action degree before projection

The first isolated enumeration snapshot passes106 focused tests, Clippy,5 guard
controls and full CAS2208/0/11 over2219 names. Its source/binary are preserved in
lane notes. Further source review found per-element action-degree admission must
precede table image-key projection. The follow-up adds that explicit guard and
failure reason, with ordinary-permutation predicate coverage. Focused107 passes;
fresh Clippy/control/full CAS gates remain pending. No altered certificate or
acceptance reproduction was constructed. This native prerequisite still does
not establish a bounded public WASM Cayley or coset route.

### Admitted table and coset methods

Add native producer and checker variants taking an explicit element ceiling and
a shared GroupBudget. Legacy fixed-bound entry points retain their contracts;
the admitted variants may use a different caller-selected ceiling. Table cells
are native index-vector slots and consume the existing word/index volume budget.
Enumeration, key maps, temporary products, retained representatives and order
receipt copies are admitted before growth. Resource refusal and invalid evidence
remain distinct typed results.

Cayley replay checks the complete source order, common action, unique cardinality,
source-generator inclusion and every exact product/entry. A nonempty finite
closed set of permutations is a group; containing the source generators and
having the independently verified source cardinality identifies exactly the
source group. Its multiplication inherits identity, inverses and associativity.
Thus the new admitted checker does not repeat the legacy cubic associativity
loop. This is a checking-algorithm decision, not a benchmarked speedup or kernel
admission. Coset replay independently enumerates both sources and verifies the
representative cosets are disjoint and cover the ambient group exactly.


### Admitted table and coset wire routes

The WASM v1 claim union adds Cayley tables and cosets. Both use the admitted
native producers and checkers, sharing cumulative native admission through
construction, production and post-conversion replay. The wire profile adds
max_elements (default10,000), used only for enumeration routes; it is an element
ceiling, not a guarantee of feasibility under the other quotas. Conversion
admits table rows/cells and both native order receipts before allocation.

A coset source statement appends subgroup_generators; serde omits that optional
field for all earlier statement kinds, preserving their old source hashes.
Both ordered generator lists, including duplicates, are bound for cosets. Host
compatibility uses an actual previously generated empty-order receipt hash.
New receipt tests use valid native outputs and budget boundaries. They do not
construct altered certificates or claim kernel admission.


### Admitted center prerequisite

A separate center extension uses canonical admitted enumeration to compute Z(G)
by commutation with the ordered source generators. Its native receipt retains
both complete order certificates. Replay must establish their common action
degree, independently enumerate their generated groups, and compare the claimed
center to exactly the commuting elements of G. Independently valid order
receipts alone do not establish their relationship. Work, retained vectors,
enumeration keys and receipt copies share the caller's cumulative budget.
Pointwise composed-image comparison is permitted only after common-degree
validation. Element ceilings remain configurable. This decides the native
admission contract; a WASM codec still requires source binding and post-wire
replay before exposure. No performance or kernel-admission claim is made.


The isolated center binding adds operation/claim kind center to the v1 union.
Its wire payload carries complete group_order and center_order receipts, measured
and converted through the existing admitted order codec. The source statement
binds only the ordered ambient generators and degree: the center is determined
by that source, not supplied as another input. Shared max_elements applies to
production/replay. The common publication path decodes and independently checks
the new wire receipt before returning a certified result. Existing claim
serialization remains unchanged. This implementation still awaits native, host,
real wasm32 and browser gates; it is not an integrated runtime checkpoint.


## Conjugacy replay prerequisite

A partition into conjugation-closed blocks does not by itself establish that
each block is one conjugacy class. Native replay must check a single orbit of
generator conjugation for each block, together with the existing complete source
order, exact cover, disjointness and class-size checks. Bind every member's action
degree before key projection or composition. This is a source-review obligation;
no altered certificate or acceptance example is provided.

The isolated conjugacy work first adds this mathematical prerequisite to legacy
replay, with ordinary orbit-predicate and genuine native-output tests. That
helper bounds its frontier by membership in the supplied finite set; it does
not establish cumulative resource admission. WASM exposure additionally needs
admitted orbit generation, retained images/keys/frontiers/class vectors, complete
source binding and conversion/replay accounting before a public route. Neither
this prerequisite nor source formatting establishes executed test results.

The isolated admitted conjugacy implementation shares GroupBudget across
canonical ambient enumeration, generator-conjugation orbits, retained class
images/keys/frontiers, source order copies and replay. Replay independently
recomputes the exact partition and indexes each element by its expected class;
it checks presented class cardinalities, class membership, disjointness and
complete coverage. Class/member presentation order does not affect semantics.
Resource refusal and explicit element ceilings remain distinct from a failed
mathematical obligation. The isolated WASM route adds complete class projection, aggregate class-member
volume admission and common native replay for production and imports. Focused
native/host validation has passed; real wasm32 and broad validation remain
pending. This is not a kernel-admission or performance claim.


## Admitted derived subgroup extension

Add an admitted producer/checker using the existing two-order
DerivedSubgroupCertificate. Enumerate the ambient group canonically under an
explicit element ceiling and one GroupBudget. Compute every ordered-pair
commutator, caching admitted inverses and retaining only distinct image keys;
charge all products/temporary keys/lookups and collection growth before use.
Construct the resulting subgroup through admitted Schreier–Sims and charge
both complete order copies. No speedup is claimed for deduplication.

Replay checks a shared action degree and independently verifies both complete
orders, recomputes the full commutator closure, enumerates the claimed subgroup
and compares canonical element sets/cardinalities. Resource refusal remains
distinct from failed evidence. Existing legacy producer/checker is unchanged.
WASM publication must bind both complete orders and replay after wire projection
with the same native allowance and a separate cumulative wire allowance.
No public WASM label is added until its codec and runtime checks exist.


## Admitted normality and quotient order extension

Use the existing normal/non-normal NormalityCertificate variants. Production
and independent replay enumerate both finite actions canonically with an
explicit element ceiling. Require a common action and subgroup containment;
charge enumeration, canonical keys/lookups, every conjugation product/inverse,
complete order copies and witness copies to one GroupBudget. Replay verifies
both complete orders, then checks all conjugates for the positive branch or
membership and escaping conjugate for the negative branch. No partial search
may become a normality conclusion. Resource refusal is distinct from a failed
mathematical obligation.

Quotient-order production/replay composes admitted normality using the same
budget, requires the normal branch and exact nonzero divisibility, and returns
only the scalar quotient order. WASM exposure additionally needs complete
source/witness binding, admitted wire conversion and post-projection replay.
Existing legacy methods remain unchanged. No new public WASM labels yet.

The isolated WASM extension adds `normality` and `quotient_order` to the v1
operation/claim union. Both statements bind ordered ambient and subgroup
sources. Normality carries both complete orders and either the normal tag or
two complete witness permutations. Quotient order nests that complete
normality payload plus a decimal u128 scalar. Conversion, response measurement
and independent native replay share their existing wire/native budgets; no
publication bypass is introduced. Host/resource tests, two playground examples
and registered scratch-only guard controls accompany the codec. Runtime and
broad gate results remain separate requirements before integration.


## Admitted normal closure extension

Use the existing three-order NormalClosureCertificate. Require common action
and subgroup containment before production. Enumerate the ambient group under
an explicit element ceiling, compute every conjugate of every source subgroup
generator and retain distinct canonical images. Admit all inverse/product/key
work and collection growth before use, construct the generated subgroup through
admitted BSGS, and charge three complete order copies to the same budget.

Replay verifies all three complete orders and action dimensions, containment,
the regenerated conjugate closure and the claimed subgroup's complete canonical
element set. Resource refusal remains separate from failed evidence. Native
legacy methods remain unchanged. WASM exposure requires both ordered source
lists, all three complete orders, admitted conversion/measurement and common
post-projection replay. No new public WASM label before that path exists, and
no measured optimization claim is made.

The isolated binding adds `normal_closure` to the existing v1 operation/claim
union. Its payload carries complete `group_order`, `subgroup_order` and
`closure_order`; statements bind both ordered input generator lists. Encoding,
decoding, response measurement and shared native replay use the common admitted
publication/import path. A refusal returns no partial claim or receipt. Three
host tests exercise genuine receipt transport, resource refusal and separately
measured publication replay. Runtime/browser and broad gates remain required.

## Sylow admission extension (implementation in progress)

Before exposing Sylow subgroup/count routes, independently check the prime
precondition and full prime part using cumulative arithmetic admission. The
native replay extension uses charged trial division after an explicit finite
order ceiling instead of unconfigured factorization. Both complete source and
subgroup chains and generator containment share the same allowance. A count
route must additionally establish the same-input Sylow premise before treating
a conjugate-subgroup count as a Sylow count. Production, retained candidate and
conjugate-set storage, wire conversion and publication replay remain part of
this contract; implementing replay alone does not expose a completed route.

The in-progress native count extension explicitly replays a same-input Sylow
premise before exact counting, including its receipt copies in shared admission.
It then enumerates both groups, materializes and sorts each conjugate subgroup's
canonical image keys and counts distinct sets with admitted retained-key and
comparison volume. The existing count receipt format remains unchanged. This
implementation checkpoint has parsing/format checks only; validation and the
WASM codec are still pending.

The isolated Sylow WASM codec candidate binds the canonical decimal prime in
its source statement and keeps both complete order receipts in subgroup/count
wire data. Counts additionally bind ordered supplied subgroup generators.
Production/publication and imported replay use shared native/codec admission.
The optional prime statement field is omitted for earlier route statements;
existing serialization/hash contracts require regression validation. This is
uncompiled candidate code, not a validated or integrated exposure checkpoint.

## Admitted invariant composition

The next native composite uses one GroupBudget for abelianness, center,
derived subgroup, conjugacy partition, cycle/checked-LCM element orders,
histogram and sorted class sizes. Independent replay checks every component
and its complete source-order identity before comparing every tuple field.
Comparisons and retained copies are charged, including handled word/index
volume. Source degree applies per group; a future two-group comparison need
not require equal action degrees. Tuple agreement establishes no isomorphism.
Native producer/replay implementation and genuine/ordinary-source/quota tests
are written; not yet compiled. Distinction and WASM exposure remain pending.

Admitted distinction composes two independently admitted/replayed invariant
tuples under the same allowance and charges each comparison before traversal.
It preserves the fixed native field priority and allows different source
action degrees. A missing difference means tuple agreement, never isomorphism.
Four genuine/scalar/quota tests and a difference-guard control are written;
fresh compilation and WASM exposure remain pending.

## Positive isomorphism replay admission

Extend the existing positive `IsoCertificate` with admitted replay before any
isomorphism WASM route is exposed. Preserve all three complete order checks,
ordered image-source binding, target membership, element-order preservation,
regenerated Schreier relations and full image order. Reuse the admitted cycle
order and trace primitives; derive signed relations with admitted temporary word
volume and conservative sorted-set comparison work. Representation overflow is
a decline, separate from mathematical rejection. Distinct source action degrees
remain supported. This adds checking under a shared budget, not admitted search,
negative-search exhaustion, presentation production, kernel admission or a WASM
operation. Genuine native receipts, ordinary image-list predicates, finite
legacy relation comparisons and exact/lower/shared budgets are the validation
population; no certificate alteration is needed.

## Admitted search and negative replay

Use iterative lexicographic candidate-index traversal over canonical target
enumeration, preserving distinct invariant-negative and exhausted-search
receipts and the existing above-bound unknown outcome. Check the invariant
receipts before reusing their conjugacy data for necessary-condition pruning.
Admit key caches (including two-u128 entry headroom on WASM32), candidate and
position slots, assignment images, relations, subgroup construction and receipt
copies. No recursion is required. This is an implementation choice, not a
measured memory or speed improvement.

Private search outcomes distinguish Found and Exhausted; resource,
representation and prerequisite refusals remain typed errors. Negative replay
checks both complete orders, rebuilds both sources and verifies freshly derived
class data before repeating the admitted search. Equal source orders and the
explicit finite ceiling are prerequisites of this exhausted-search route;
ordinary invariant differences remain their own negative route. A positive map
cannot satisfy the exhaustion predicate. Genuine native receipts and a finite
independently cross-checked group pair supply tests without certificate
alteration. These native routes still require their focused/full/control gates
and consumer/kernel validation before any WASM exposure.

## Admitted presentation and coset replay

Implement an admitted deterministic coset engine alongside the legacy engine,
preserving eager coincidence processing, smaller-index survivors, relation
order and lowest-undefined-transition completion. Admit relation-column caches,
retained optional-transition rows, redirects/alive markers, pointer visits,
coincidence queues, compaction overlap and receipt copies before growth. Use
checked doubled-column arithmetic and target addressability headroom. The
configured coset ceiling is bounded by the existing native ceiling; shared
work/storage refusal remains a typed error distinct from algorithmic decline.

Admitted completed-table checking combines structural closure with deterministic
re-enumeration and exact table comparison. A declined presentation establishes
checked relations in its source group, and its carried bound observation must
also replay to decline under the admitted checker. It carries no completed
presented-order argument. Preserve the existing receipt representation and
legacy behavior. Genuine finite legacy/new comparisons and ordinary row,
decline-policy and table-equality predicates provide validation without altered
certificates. Same-engine replay is not kernel admission, and parallel source
implementations/finite comparisons do not establish universal algorithmic
correctness or measured optimization. No WASM route is added at this checkpoint.

## Complete isomorphism/presentation wire consumer

Expose admitted isomorphism decisions with separate complete positive,
invariant-negative and exhausted-search receipts. Preserve native ceiling
unknown without a mathematical certificate, and keep shared resource refusal
separate. Bind both independent source actions and ordered generators to the
statement. Positive import/replay checks all three source/image orders;
negative exhaustion repeats complete admitted search. Tuple agreement is not
a negative or positive isomorphism conclusion.

Expose admitted presentation with all signed relators, source order and full
completed table or carried bounded decline. Bind requested max_cosets into
the source statement; omit the new optional field on existing route statements.
Publication and import both recheck under cumulative native/codec budgets.
Completed same-engine coset replay and checked-relations/bound-decline scopes
remain explicit, with no kernel-proof or performance claim. Genuine ordinary
source receipts and quota predicates suffice for host/control/runtime tests;
no altered certificate fixtures are required. Written candidate codecs still
require fresh host/actual WASM/broad/kernel validation before integration.
