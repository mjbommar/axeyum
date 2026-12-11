# Coefficient homology complete source population

Source review of homology_coefficients.rs: verify first checks the wrapped
integer receipt, then rebuilds and compares F2/Q ranks and Betti maps under
self.max_dimension; UCT also uses that outer dimension. The wrapped integer
verifier establishes its own complete expected-source dimension. No invalid
coefficient receipt was constructed or run, and no invalid acceptance is claimed.

The new private complete_population predicate binds the outer dimension to
complex.max_dimension(), rank keys exactly through dimension+1 and Betti keys
exactly through dimension. It rejects missing/extra/shifted populations before
rank work and retains the existing wrapped source/label verification. Checked
population arithmetic rejects address overflow. One test uses ordinary maps
at dimensions0/1/2 and scalar overflow cases, never altered certificates.
One isolated guard deletion must kill exactly that test before completion.

This prerequisite does not expose F2/Q homology. Its bit-grid elimination and
rational RREF still need one cumulative admitted allowance, typed refusal,
independent expected-source import and publication replay. The new admitted
integer homology engine is separate and does not automatically validate these
older coefficient routines. No benchmark or kernel theorem is claimed.

## Native-v1 lint correction

Native-v1 cargo check passed. Clippy failed only range_plus_one on the
ordinary Betti-map test fixture. Changed 0..dimension+1 to 0..=dimension;
checker bodies and mutation anchors are unchanged. No focused/full test or
mutation stage was reached. Dependent controls/independent-v1 exited nonzero
on the failed prerequisite without measuring controls. Failed frames/logs
remain retained; v2 will validate a fresh committed source snapshot.

## Independently completed native checkpoint

Native-v2, controls-v2 and independent-v2 all exit0. Check/Clippy pass; one
focused test and2343CAS tests pass, with11 ignored. Actual retained executable
lists2354 tests and preserves its parent plus the one ordinary population test.
One isolated baseline passes; deleting the new guard kills exactly that test.
Source frame03c5c89ee017cec13d501ad120264c9b024f174e1610100a42a7d378f7634510.
Audit:/var/tmp/axeyum-wasm-homology-coefficient-binding-independent-v2-audit.json.
The v1 lint failure remains retained; it reached no test/control measurement.

After source pins released, carried forward the previously accepted native
170-signature registry fromf708f8dbe; static check passes and all original rows
are preserved. This private guard adds no public artifact-returning signature.
Static classification is not mathematical correctness or kernel admission.
No coefficient WASM path was added; admitted rank work and wire/runtime gates
remain prerequisites. Integration is still pending.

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
