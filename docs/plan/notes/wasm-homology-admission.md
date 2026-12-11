# Bounded homology prerequisites

## 2026-12-10 implementation checkpoint

Branch agent/wasm/homology-admission, NAS worktree from4f38be4b8. Read the
foundational DAG before adding the admitted child API. Six tests are written,
not compiled: ordinary canonical complex parity; work/storage positive controls;
repeated-call cumulative work; canonical boundaries including empty axes; dense
cell refusal with a positive control. No receipts are constructed by this work.

The initial constructor uses shared nominal work/storage admission and a Boolean
subset counter without a machine-mask width cap. Duplicate insertion attempts
spend budget. Boundary indexes borrow canonical face keys. Native numeric-cell
admission plus separate CasExpr payload admission conservatively charges the
flat expression boundary grid; later normal-form conversion is a separate charge.
These costs are intentionally cumulative and not a hard allocator/time bound.
No benchmark, full homology claim, kernel theorem or WASM execution is claimed.

## Admission controls

Added one-point/one-edge fixed resource profiles with positive controls and a
scalar target-addressability predicate that allocates no list. Four control
suites cover nine deletions of copy/counter/face/index/grid/scratch/cell/address
admission. Nine tests are now written. Native v1 was interrupted while queued,
before source capture or compilation; it is not a test failure or pass.

## Independently completed native prerequisite

Native-v3, controls-v2 and independent-v2 all exit zero. Check/Clippy pass;
9 focused tests pass with no ignored cases; full CAS2333 passes with11 ignored.
The retained executable lists2344 actual tests, preserves the parent population
and adds exactly the nine admission tests. All four control baselines pass and
each of nine deleted admission guards kills exactly one test.
Source frame: 02a850d62a3577dfed8137562bc66673a2ebc877bd415f92d4d15202edb8cd94.
Retained binary SHA256:
9c5e3a9812116ccf7a59da1098bbd0b98a41457af1576083b6d8b3d88e728dbe.
Audit: /var/tmp/axeyum-wasm-homology-admission-independent-v2-audit.json.

This validates native construction admission and ordinary controls, not full
homology or WASM execution. Separate homology engine9f648f85d is validating
source-bound Smith composition and report replay. These completed source pins
are released; no files in the active engine/runtime frames were changed.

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
