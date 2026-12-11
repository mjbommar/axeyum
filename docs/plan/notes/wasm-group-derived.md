# Admitted derived-subgroup work

Base eb90ae5d8, isolated worktree /var/tmp/axeyum-wasm-group-derived.
The legacy producer stores all |G|² commutators under a2000-element cap;
that cap does not establish cumulative work/storage admission. New route
will retain only distinct commutators, admit every temporary product/inverse
and retained key, construct the subgroup through admitted native machinery,
and bind/replay both source and result orders. Deduplication is a storage
design choice, not a measured speedup. Native and wire budgets remain distinct.

Before implementation: read foundational DAG and ADR3500; existing group
semantics/receipt format reused, exact subgroup equality is the result claim.
No malformed receipt construction is authorized or needed.

Native implementation adds DerivedError, shared-action/cardinality/set
predicates, admitted all-pair commutators with inverse cache and distinct keys,
admitted subgroup construction and independent exact closure replay. Four
tests use genuine receipts, resource ceilings and ordinary predicate inputs.
Named-file rustfmt and diff checks pass. Focused release job14096 currently
waits for serialized slot1 before Cargo; no compile/test result claimed.
Target /var/tmp/axeyum-wasm-group-derived-target is isolated from all evidence
binaries. No new40G runtime scheduled.

WASM implementation adds derived_subgroup operation/claim, complete two-order
codec, cumulative wire measurement, source statement and native error mapping.
Both imported and production wire-projected receipts use native admitted replay.
Three host tests cover genuine/source ordering, refusal/imports and independent
publication replay allowance. Added genuine runtime cases, S3 UI example and
five registered guard deletions (three native predicates, wire replay/publication).
Registry sites are unique; controls not run. JS/Python syntax and diff checks pass.

Wrapper14096 deliberately retired before Cargo after confirming only sleep
children and empty log; rescheduled one8G build with SLOTS3 to coexist with
one40G kernel. Controller62729/PID2835313 runs native then host release tests,
using isolated target and pinned Rust/Cargo source hashes. Compilation live, no
result yet. Frozen center/conjugacy/main source unaffected.

Native focused4/0/0 passed; exact four-name binary/source audit valid:
source4f1a69480e1d0e2e182322dd4f399d93e59f71d6e2eb20723976d3ce0feb62e6,
binaryc246b451d4bf585b9dc5cb5c18ebf942430d3a445c23d57b6669728c5c45961f.
Host compile remains live. Followup2838178/35256 waits focused0 then both
Clippy, five guard controls and fullCAS/host. It always joins preceding
broad2790650 even on failure, and is now main aggregate latest-PID prerequisite.
No full/WASM/control results inferred from native focus.

Derived target controller2839325/81957 queued: source frame includes frozen
Rust/Cargo, mutation registry, runtime/UI/worker scripts. Waits followup
stages0 (not final join), then builds/checks both wasm32 profiles and generates
Node/web glue, runs Node/Chromium and playground checks on local8770. HTTP
server11071 serves isolated tree; no primary pkg mutation. Every exit joins
followup2838178, retaining broad2790650/kernel2790458 dependency even on
failure. It is latest main aggregate prerequisite. No target results yet.
Host compile advancing through solver dependencies; kernel partial384/0/0.

Focused62729/controller2835313 terminal0. Host3/0/0 passes exact three-name
audit on4f1a6948; binaryfac588856b8d5fc896e4ffd9f7f5ad58fa8c0be5d66c47164508e1029789e2ab.
Native4/0/0 previously audited separately. Followup executing native all-target
Clippy; remaining stages pending. Conjugacy kernel independently448/0/0,
incomplete. No browser or guard-control pass inferred from focus.

First native all-target Clippy failed comparison_chain in the new expected-order
test. Native and host expected values now use match; production/checker logic
unchanged. Focus4/host3 receipts on4f1a6948 remain historical. Followup stages
exit1 and target stages exit1 correctly stop downstream work; their controllers
remain alive only to join preceding broad/kernel before aggregate admission.

New focused v3 2842574/64130 recompiles the changed source. Followup v2
2842671/23830 waits focused0, then bothClippy/5controls/fullCAS/host; finally
joins oldtarget2839325 and broad2790650 even on failure. Newtarget v2
2842745/61290 waits newfollowup stages0 and always joins newfollowup. Main
aggregate latest-PID points newtarget. Logs/prefixes preserve first failure.
No newsource correctness/runtime pass claimed before rerun.

Corrected-source focus v3 terminal0; independent audit62323 valid on
268074128aecba7c93135e13fc3fb761ee65fd8de76c9da202eac1e1b459b5c7:
native4/0/0 binarybf0b2106cd68dfb1498066c899944529b8a5cad72c100854aa99ea6aad8a4592;
host3/0/0 binary0f0be32e1219a20af4980d9d9b2e6480415529774811bac98b34e1a38691f425.
Exact binary-derived filtered name populations match all log outcomes; all
pinned Rust/Cargo files unchanged. Native all-target Clippy terminal0,23.45s;
host Clippy compiling dependencies. Guard/full/runtime stages remain pending.

Host all-target Clippy terminal0 in1m38s; both native/host Clippy now pass on
current26807412 Rust frame. Five isolated guard controls executing under
followup v2; buffered empty control log is not a terminal result. No full
CAS/host or actual wasm32/runtime result yet. Earlier kernel partial832/0/0.

All five guard controls baseline1/killed1 each; independent audit12854 valid
on92a20bf938065af9dad4df4bc8927c48a11d9bc93334d54553bb586a30fcc7b4
(frame includes Rust/Cargo, registry and runtime/UI sources). FullCAS2238/0/11
over2249 actual binary names and fullhost169/0/0 pass exact population, binary
and unchanged-source audits22305. Binary identities remainbf0b2106/0f0be32e.
Followup v2 stages exit0; its controller now only joins preceding dependencies.
Target v2 has begun real wasm32 debug build, no runtime result yet.
Next after target success: workspace/fullsolver/minimum compilation and
source-bound kernel validation; no second40G runtime before prior kernel and
primary aggregate complete. No integration or full-goal completion claim.

Broad controller2855499/3744 queued after target v2 stages0/audit: workspace25
excluding separately required kernel, independent binary/name audit, fullsolver
features full/audit, then minimum all-target compilation metadata coverage.
Always joins target2842745 even on failure before releasing main aggregate.
Target joins newfollowup2842671, oldtarget2839325, oldfollowup2838178 and
conjugacy broad2790650/kernel2790458. No new40G runtime; derived kernel must
wait prior kernel and primary aggregate. Queue scripts adapted to isolated
root/target/prefix; not test results. Primary aggregate latest PID2855499.

Initial actual debug wasm32 build/Clippy passed, then Node failed at exact
operation-catalog expectation because derived_subgroup was omitted from the
expected list. Added exactly that label; no Rust source or mathematical
expectation changed. Native focus26807412 and full/controls92a20bf9 remain
validated on their recorded source populations; runtime JS has a new frame.
Oldtarget v2 and oldbroad stages1 preserved, controllers only retain joins.

Target v3 2857982/20975 regenerates source pin/glue and reruns profiles;
debug Node7597 PASS, Chromium running, no final profile result yet. Source
6363570fb3f6b73e9adba0cf459bd7a9dc9e5b970d9c91a5ecc283c0bf2ae0eb.
Broad v2 2858249/41539 waits newtarget stages0/audit with current runtime
source pins, then workspace/fullsolver/minimum compilation. It finally joins
newtarget, which retains oldbroad/target/followup/kernel dependencies. Main
aggregate latest PID2858249. No new40G job.

Debug profile complete on6363570f: wasm32 build/Clippy,Node7597,Chromium7597,
UI207 PASS. Independently matched all source and JS/WASM artifact identities
against debug receipt. WASM45129469/gzip9143844 bytes, SHA
251a7b81fb21ec619c5cd4adf3c7d3661313e236b3ca1496f855ba1db4af7c17.
Release now compiling; primary pkg unchanged. Conjugacy kernel independently
partial1887/0/1 across1888 names,59 batches; incomplete. No release/broad claim.

Both actual wasm32 profiles complete on6363570f: build/targetClippy,Node7597,
Chromium7597 and UI207 per profile PASS. Independently rechecked every source
and JS/WASM artifact hash, counts and compressed sizes. Release15861674/
gzip4560318 bytes, SHA536ea05880a10feda138f14f7490944ae830213b9e7bbaf8d40f6ad0bcd6451d.
Isolated ignored pkg matches release; primary pkg untouched. Target stages0;
controller now only joins prior dependencies. Broad v2 workspace compiling.
Kernel source-bound validation still required; compile may queue with SLOTS1,
but no new40G runtime until preceding kernel and primary aggregate terminal0.
Earlier conjugacy kernel partial2015/0/1 over2016 names,63 batches.

Fresh derived kernel controller2866080/26467 queued on native dependency frame
969af7c6a968780c2d330911480a101fc0a0fa2b5e260f16d24bac6e787a845a.
Separate target /var/tmp/axeyum-kernel-derived-target; build8G/SLOTS1/one
compiler worker/incremental0. No binary/test result yet; waiting serialized
lock. After compiling/listing actual authority, runtime40G/SLOTS1 waits both
prior kernel2790458 and primary aggregate2776030 terminal0, plus their
receipts and current derived broad/target stages0. It deliberately does NOT
replace aggregate latest PID2858249, preventing an aggregate dependency cycle.
Final independent auditor6320 waits same handle; partial helper only usable
after artifact manifest exists. No new40G runtime overlapped.

Workspace complete:25 metadata-derived nonkernel library populations,
6133/0/15. Independent exact binary/name audit rerun valid on Rust/manifests
d05882eaec47f2b3e5f69b85060017b010768e72975e71fa0366a922750b323b.
Kernel remains a separate required population, not counted in this total.
Fullsolver --features full release compiling; minimum all-target check pending.
Conjugacy kernel partial2239/0/1 over2240 names,70 batches, incomplete.
Derived kernel8G build still queued on serialization; no artifact/test result.

Fullsolver2010/0/0 PASS; independent audit rerun valid on d05882ea, binary
7f1dd68f774eba0790e71c373e5470beaa93c4380577ec55d9a6ca654bee36af.
Minimum all-target compilation now running. Fresh derived kernel build complete
in15m25s after lock admission, source969af7c6, binary
dc293c7b1aab41a6fa0e641b7831e27931495797cf1940ecdad4927680431cf6.
Readiness audit independently matches source/binary and actual2655-name list;
zero batches executed. Runtime still waits prior kernel/primary aggregate0.
Conjugacy kernel partial2399/0/1 over2400 names,75 batches, incomplete.

Minimum default-feature all-target compilation passed:26 metadata-derived
workspace libraries,952 compiler artifact units, build-finished success and
unchanged6363570f source. Broad v2 stages/final exit0; target v3 final exit0
after all prior joins. Preceding conjugacy kernel final audit rerun valid:
2654/0/1 over2655 names,83 batches, sourcef73ed0ac/binary24fcb479.
Primary aggregate2776030/63136 now actually running just check; current
log starts cargo fmt --all --check and check-fmt-complete. Root link gate
also passed independently. Derived kernel remains zero executed batches,
waiting primary aggregate0. No aggregate/kernel/integration pass claimed.

Kernel v1 terminal1 at failed main aggregate prerequisite, zero batches;
not a kernel-test failure. Main Spivak comment relocation9ad215f24 passes
checker/nine tests. Aggregate v5 PID2913657/tool92005 running; runtime-only
kernel v2 PID2913687/tool98939 revalidates969af7c6/dc293c7b and2655 names,
waits aggregate0. Independent auditor89651 queued; failed receipts retained.

Primary v5 aggregate terminal1: registry missing three previously integrated
admitted functions. Main fix2dd7b1143 adds three FN/one VOCAB, floor151→154,
retains prior entries; checker/27 tests PASS. Kernel v2 prerequisite1/zero
tests. Aggregate v6 PID2935516/tool21356 running. Runtime-only kernel v3
PID2935541/tool11862 revalidates original source/binary/2655-name list, waits
aggregate0; auditor60575. Preserved failures, no new native source change.
