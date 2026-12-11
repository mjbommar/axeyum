# Admitted homology engine

## 2026-12-10 design checkpoint

Separate branch agent/wasm/homology-engine from3c4ff62db, preserving frozen normal-
form runtime and homology-admission validation worktrees. The foundational DAG
was read before the admitted API work. Implementation follows ADR-5000/5100.

One caller-owned NormalformBudget must span canonical-complex clone/binding,
all boundary/Smith containers, arithmetic, independent replay and projection.
The native receipt should carry the complete canonical complex, max dimension,
counts/Betti/torsion for0..dim and Smith data for0..dim+1, plus Euler value.
Verify exact populations and the independent expected-complex dimension first;
bind the complete expected complex before expensive replay. Rebuild canonical
boundaries with admitted construction and verify every native Smith receipt
against its rebuilt source. Check consecutive compositions with checked integer
multiply/accumulate, prepaid work and scratch, with no symbolic fallback.

Recompute diagonal ranks; derive n_k-rank(d_k)-rank(d_(k+1)) with checked integer
conversions/subtractions and torsion factors from d_(k+1), following existing
native conventions. Independently compare the complete claimed arrays and
checked Euler sums from source counts and Betti values. Producers recheck the
whole receipt before return. No result is kernel admission. Refusal publishes
no partial homology result. Construction/checking need ordinary empty, point,
edge, circle, filled triangle, sphere and torsion-bearing fixtures with known
results, unchanged genuine receipts against independent source complexes, quota
positive controls and isolated ordinary shape/arithmetic guards. No fabricated
certificate is needed. All execution/validation remains pending.

## Native implementation written

Added homology::admitted::engine with complete canonical source and full degree
coverage, independently bound Smith boundary receipts, checked integer chain
compositions and independently recomputed invariant reports. Source clone,
containers, scans, arithmetic scratch and both publication derivations spend
one allowance. Native refusal carries no partial receipt. Eight ordinary-source,
unchanged genuine receipt, scalar/shape/report and quota tests are written,
including the existing ordinary six-vertex RP2 fixture with Z/2 torsion. Only
rustfmt has run; native validation and control registration remain pending.

## Ordinary native guard registration

Five suites/seven deletions cover complete canonical-source equality and its
verifier call, the verifier's population call, ordinary exact-population/chain/
report predicates and full publication replay. Each selects one existing test;
source negatives use unchanged genuine receipts against independent ordinary
complexes. Predicate negatives are plain dimensions, matrices and reports,
not constructed certificates. Controls are written, not executed. Native v2
waits for the prerequisite's independent audit; none of its source is pinned yet.

## Chain work accounting source correction

Review of the newly written chain helper found its nominal arithmetic-only
estimate omitted outer loop visits. Corrected the checked cost to include
dot-product, row and column visits before arithmetic. Added a scalar cost/
overflow predicate and zero-work positive-chain refusal to ordinary tests;
no large allocation, certificate or operational acceptance example was built.
Nine tests and six suites/nine deletions are now written. Engine native v2 and
its queued controls/auditor were stopped before source capture or measurement
to include this correction. No executed failure or runtime bug is claimed.

## Independently completed native checkpoint (2026-12-11)

Native-v3, controls-v3 and independent-v3 all exit0. Check/Clippy pass;
9focused/2342fullCAS tests pass with11 ignored. Actual retained executable
lists2353 tests, preserving the parent population and adding exactly9. All
six control baselines pass; each of9 deleted guards kills exactly one test.
Source frame:65d79cb38ec7d08be369ec89e7fe62e5e40d3d33b496085e425515297b4f6d2b.
Audit:/var/tmp/axeyum-wasm-homology-engine-independent-v3-audit.json.
No altered receipt or reproduction was introduced by these controls.

After source pins released, static trust registry write/check passed. Four
artifact-returning signature additions preserve every old row and the previously
accepted normal-form registry: Smith/Hermite producers, homology producer and
HomologyCertificate::verify (returns the independently recomputed report).
The parser's certified class names a signature contract, not mathematical
correctness or kernel admission. Only SmithCertificate/HermiteCertificate add
vocabulary rows; homology report/certificate names already exist in vocabulary.
Registry audit:/var/tmp/axeyum-wasm-homology-engine-registry-v1-audit.json.

Separate homology wire host and coefficient population jobs now unblocked.
Their source frames retain their original inputs; this metadata update changes
only this released native checkpoint, not any active validation worktree.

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
