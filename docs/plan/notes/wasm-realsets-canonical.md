# Real-set canonical endpoint follow-up

Isolated worktree from combinedb2168f79e; no running component or combined
validation source was edited.

## Confirmed ordinary constructor regression

Source review initially labeled canonicalization an unverified hypothesis.
The committed ordinary constructor test5364f82b2 ran before any production
change:0passed/1failed/2354filtered; cargo101 from that exact failed test.
`/var/tmp/axeyum-wasm-realsets-canonical-red-v1-receipt.json` verifies the
actual failure and unchanged source. This confirms a native canonicalization
issue in structural set equality; no WASM acceptance or certificate was tested.

## Fix and pending checks

Normalization clears the inclusion flag for each absent endpoint before
filtering, sorting and merging. Finite endpoint inclusion is preserved.
The regression covers the whole line and both half-line directions, plus a
bounded open/closed distinction.

`realsets-canonical-green-v1` applied only this six-line change after red-v1
confirmed the exact failure. It runs check/Clippy, focused interval-set tests
and full native CAS tests in a separate8G target.16focused and2344CAS/11ignored
are expected counts, not observed passes yet. `realsets-canonical-independent-v1`
waits for green, compares164unchanged native files, checks the parent population
plus the single regression, and lists the retained actual full-suite binary.
The fix and all receipts remain separate from the combined candidate.

Next: inspect actual post-fix results, update this lane, then carry the validated
change through integration. A future interval-set WASM adapter still needs
shared rational conversion and admission for sorting, intersection products,
intermediates and output; this native fix does not provide that adapter.

## Observed native validation checkpoint

Post-fix `realsets-canonical-green-v1` and independent-v1 both exited0.
Check/Clippy PASS; focused16passed/0failed/0ignored; fullCAS2344passed/0failed/
11ignored in85.04s. Independent audit preserved all prior2354native test names
and added exactly the ordinary constructor regression (2355listed total),
compared164unchanged CAS files, and listed the retained full-suite binary.
Source SHAe1ebb625401c1eda2543c3d6695ef87954a05eb22cdd44d1b667a8b9abd8afeb.
These are finite native results; no interval-set WASM route, universal proof,
performance gain, combined candidate or aggregate pass follows from them.

The native fix is ready for integration review. Preserve the separately frozen
combined candidate; carry this additional delta explicitly at integration and
validate the resulting primary source/package.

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
