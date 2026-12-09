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
