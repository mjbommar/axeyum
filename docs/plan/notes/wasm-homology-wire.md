# Integral homology WASM contract

Prospective adapter; native engine source9f648f85d. No implementation or runtime pass yet.

**ring**: Z only; ordinary unreduced integral homology, matching native empty-complex convention

**source**: Maximal simplices with u32 vertex labels; independently admitted expansion for expected and carried sources. Canonical equality includes labels; caller representation order is not mathematical identity.

**certificate**: Versioned schema, complete carried source, claimed maximum dimension, ordered Smith receipts for every boundary through dimension+1, complete simplex counts/Betti/torsion/Euler report.

**numeric wire**: i128 signed decimal strings for matrix entries, torsion and Euler; decimal strings for potentially wide counters. Dimension and label conversions checked on wasm32.

## Admission

- One caller-owned NormalformBudget across wire conversion, both complex expansions, boundary rebuilding, all Smith transformations, chain checks, report derivation, output projection and imported publication replay.
- Outer raw JSON byte cap precedes deserialization; separately admit list headers, vertex slots, numeric payloads and typed target-addressability before native conversion allocations.
- Source and degree population checks must precede native transformation decoding; compare admitted canonical expected/carried complexes before importing all Smith matrices.
- Pre-admit numeric and string projection, complete output estimate and final serialization bytes. No reset between stages and no partial certificate on quota/range/arithmetic refusal.

## Checking

- Native HomologyCertificate::verify(expected, budget) is final authority after full import.
- Production must project then import and check its wire receipt against the independently retained submitted expected source using the remaining allowance.
- Complete boundaries are rebuilt from expected source; all native Smith receipts, adjacent boundary products and complete independently recomputed reports are checked.
- Native verified conclusion is distinct from kernel admission; expose kernel_admitted:false.

## Required evidence

- Host check/Clippy and nonzero focused/full test populations.
- Ordinary empty/point/circle/sphere and torsion examples; unchanged genuine receipts replay against original and independently different sources.
- Positive/zero cumulative quota controls and typed addressability predicates without oversized allocations.
- Independent guard-deletion controls outside the shared tree.
- Actual debug/release wasm32 execution in Node and Chromium, playground source-retention replay, workspace/kernel and full solver integration gates.

## Open implementation choices

- Share integer matrix/limit codecs with normalforms using a private helper module versus a narrowly scoped sibling API; avoid duplicating admission arithmetic.
- Represent carried canonical source explicitly or re-expand a retained maximal-simplex representation; in either case require complete canonical native source equality.
- Expose a separately budgeted native complete-source predicate or implement equivalent early equality in the wire layer; preserve final native replay.

## Source review hashes

- crates/axeyum-cas/src/homology_admitted_engine.rs: 3715449ada1227690d5fed301fa234bef17de12a2232f7c8313b332071f33cf1
- crates/axeyum-cas/src/homology_admitted.rs: 4edba3979a34ae4720fe40834491dd6995e04e950541503b6278dea63a6bee1f
- crates/axeyum-wasm/src/cas_normalforms.rs: 65f180daf47d9aa273f0842cd90668dd2387de461b7b8a244bd5700a9506f985

## Shared codec implementation checkpoint

Made WireMatrix, Limits and the existing scalar/matrix/projection/admission
helpers visible within the private CAS parent module. This grants sibling access
without changing any executable body or exposing a Rust public API. An exact
normalization check confirms the file is byte-identical to its parent after
removing pub(super) prefixes. No homology adapter is wired yet; compilation and
combined guard validation are still required after composition.

## Initial adapter implementation

Added integral_homology discovery/production/check with complete source, degree
population, all boundary Smith matrices and complete invariant report. Labels
are u32; entries/torsion/Euler and wide counts use decimal strings. A shared
NormalformBudget spans wire source copies, admitted expansion, native production,
projected receipt import and full native replay. Import binds canonical source
and expected degree population before converting transform matrices. Production
replays the actual wire receipt through this checker before returning it.
Native complex public count accessors allow equality work admission without
allocating copied face populations; native implementation remains unchanged.

Four tests cover known empty/point/circle reports, unchanged genuine-receipt
replay/source mismatch, quota refusal with positive controls and canonical
source semantics/discovery. Only formatting and diff review completed so far.
No forged/altered certificate is constructed. New source needs fresh host,
guard, WASM and broad validation; prior parent passes do not establish it.

## Shared actual-runtime cases prepared

Integrated homology cases into the existing shared Node/Chromium runtime suite.
Fixtures are empty/point/edge/circle/filled triangle/tetrahedron boundary/six-
vertex projective plane. Independent JavaScript reconstructs all oriented
boundaries and checks each genuine Smith matrix identity and unimodularity
using BigInt products and exact Bareiss determinants (small fixture matrices).
It also checks source labels, full degree populations, known Betti/torsion/Euler
reports, unchanged genuine import and resource refusals. No receipt is altered.

JavaScript syntax checks pass. Eleven standalone reference-helper assertions
passed, including empty/edge/triangle boundary signs, boundary composition,
zero-size/unit/nonunit/singular determinants. These are helper checks only,
not native or WASM execution. Retained control receipt:
/var/tmp/axeyum-wasm-homology-reference-controls-v1.json.
Runtime module SHA256: 3426fc087b93353bb06874df398785489e62112f5ca6c727cc35bd8714287439.

Host-v1 was still waiting for the parent independent audit with no source frame
when these JS changes were made; its eventual capture includes this commit.
Normal-form runtime and parent native validation sources were untouched.

## Playground composition

Added circle and integral-torsion examples. The existing algebra receipt button
now retains the submitted domain as well as independent source/limits; returned
schema must match that domain before enabling replay. Homology checking uses
the same worker busy/reset controls. Sixteen added UI assertions cover known
reports, native assurance and retained source despite editor edits. These are
written assertions, not an executed UI result. Existing normal-form replay
coverage remains in place. Host validator still has no captured source frame.

## Adapter guard controls prepared

Separated wire import/conversion from final native verification so an ordinary
genuine receipt can measure conversion cost independently. A caller with exactly
that work allowance must still fund full native replay; unchanged receipt and
source are used throughout. Added direct ordinary canonical-source and degree-
population predicates plus source-copy and genuine projection admission tests.
Nine host tests and five suites/ten deletions are now written, not executed.
Each suite selects one baseline test; exact mutation anchors are unique.

Host-v1 was deliberately interrupted while queued before source capture or any
measurement to include these controls. Its terminal result is preserved in
/var/tmp/axeyum-wasm-homology-wire-controller-refinement-v1.json; it is neither
a test failure nor a pass. Host-v2 will capture the completed candidate.

## Candidate user documentation

Carried forward the separate runtime candidate's normal-form guide, then added
the homology source/report/schema, independent replay, empty-complex convention,
shared admission/refusal and native-versus-kernel assurance contract. Playground
docs describe source-retaining algebra replay. Candidate validation remains
explicitly pending; this does not claim a deployed or integrated homology route.
Host-v2 was still queued without a captured source frame for this update.

## Integration closure — 2026-12-11

The component is included in corrected candidate0873f7272, imported in this
commit. Candidate source frameb4589f2e: actual debug/release Node8715 and
Chromium8715 each, UI372 per profile; workspace8949passed/16ignored over26libs,
kernel2654passed/1ignored, explicit fullsolver2010passed, all-target26libs/1067
artifact units and six front-door suites170passed independently audited.
Original failed controls remain recorded; the copy-test correction has two fresh
one-test guard kills and the other controls retain their explicitly scoped
source bridges. This is not a fresh all-native mutation run or final-primary
aggregate pass. Primary package rebuild and full gates remain in lane96.
