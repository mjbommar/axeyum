# Admitted Sylow exposure

2026-12-10: new isolated worktree `/var/tmp/axeyum-wasm-group-sylow`, based on
normal-closure ee7f0569f. Root primary aggregate and earlier branch validations
remain frozen and live. Foundational DAG and ADR3500 reviewed before API work.

Native `SylowCertificate::verify_admitted` and `SylowCheckError` are written.
Replay checks both complete order chains with the shared budget, requires a
common action, explicitly establishes prime domain by charged trial division,
computes the full prime part by charged divisions and checks containment with
admitted sifting. The caller's element ceiling bounds both claimed orders before
prime arithmetic. No unconfigured factorization is called. Existing legacy
producer/checker stays unchanged. Tests use genuine native-produced S3/S4 receipts,
known subgroup orders, independent scalar predicates and lower/exact cumulative
budgets. No forged certificates or reproduction procedures are introduced.

Only rustfmt parsing and diff whitespace checks completed. Native compilation,
tests, Clippy, controls and all broader/runtime/kernel gates remain pending.
Production and Sylow count admission and the WASM binding remain to implement.

Native production now added before initial compilation: exact canonical ambient
enumeration, explicitly charged repeated powers for element orders, retained
prime-power candidates, admitted membership/candidate BSGS, copied generators
and both receipt copies share one budget. No unconfigured element-order or
factorization helper is called. Known S3/S4 subgroup tests use the admitted
producer and legacy/independent admitted replay; production and replay each
have exact/lower cumulative dimension controls. Three tests written, unrun.
The initial focused-v1 controller was intentionally retired while still waiting
(no build log/no tests), to validate this extended native source together.
Version-v2 will pin the changed source. Count/WASM remain to implement.

### Count extension in a child worktree

`agent/wasm/group-sylow-count-admission` at
`/var/tmp/axeyum-wasm-group-sylow-count` starts from366a04c5f, preserving
queued parent source. Native count production/replay explicitly construct and
independently check the same-source/prime Sylow premise with charged receipt
copies. Prime arithmetic, both complete orders, containment, both enumerations,
conjugations, nested keys, conservative sorting/comparison work and final
receipt copies share the budget. Arithmetic count conditions and exact count
equality are separately testable ordinary scalar predicates.

Three new tests cover known S3/S4 counts, ordinary non-Sylow/different-action
subgroup requests, scalar predicates, and exact/lower cumulative dimensions for
both count production/replay. All receipts tested are genuine native output;
no forged artifacts/reproduction. Rustfmt parsing and diff checks pass. Six
combined tests remain uncompiled; WASM binding, controls and broader/runtime/
kernel gates remain pending. No performance or kernel theorem claim.

### Guard controls registered, not executed

Registered five scratch-only guard-deletion controls: prime domain, primality,
same-input Sylow premise, count cofactor and exact-count equality. Each selects
one ordinary scalar or genuine subgroup-question test. Harness anchor check
reports317suites/1440anchors/zero stale; Python parsing passes. No baseline or
mutant has run, so exactly-one-death remains unverified. Rust/manifests unchanged
by registration, preserving the queued six-test source frame. The count
congruence guard still needs its own discriminating scalar control in a future
source frame; existing scalar rejections can also fail at cofactor divisibility.
Do not claim comprehensive guard coverage from these registrations.

### WASM codec in a separate child worktree

`agent/wasm/group-sylow-wasm` in `/var/tmp/axeyum-wasm-group-sylow-wasm`
starts from3562f5655, keeping both queued native source frames untouched.
Subgroup/count operation and claim wires carry both complete order receipts,
canonical decimal prime, u32 exponent or decimal count. Optional prime source
field skips absent values, intended to preserve existing statement serialization;
existing hash pins still need tests. Subgroup input binds ordered ambient
generators/prime; count additionally binds ordered subgroup generators.
Production uses admitted native routes. Publication/import invokes native
admitted replay through shared codec/native budgets before acceptance.

Three host tests written: genuine S3/S4 output/import/hash/source checks;
ordinary subgroup and cumulative refusal questions; independently measured
producer work insufficient for publication without additional replay work.
Rustfmt parsing/diff checks pass; no native or host compile/test result yet.
Runtime cases/UI/docs/controls and all target/broad/kernel gates remain pending.
Candidate code is isolated and unvalidated; no integrated WASM release claim.

Runtime cases now cover genuine S3/S4 subgroup/count production/import, exact
orders/counts, prime/ordered-source digests and cumulative production/import
refusals. Two playground samples explicitly select CAS mode, display known
subgroup order2/count3, and replay both hashes. Docs describe exact finite
assurance and logical resource limits. Three scratch WASM replay/publication
guards registered in addition to five native guards. JS/inline HTML syntax
checks and mutation anchor checks pass; no browser, native, host, baseline or
mutation execution result yet. Native source bytes match frozen count branch.

### Full v1 libraries validated and retained; congruence control completed

Frame80c88160ecc5f3b4a1534998bbb324c22008c9a75a20b03872076c46a5685940
passes focused host3/0/0, both all-target release Clippy, fullCAS2252/0/11
over2263 actual cases and full host178/0/0. Independent current-source/binary/
actual-name/log audits completed; validated binaries and old count source retained
under `/var/tmp/axeyum-wasm-sylow-frame-v1-retained/audit.json`. CAS binary
fc26044b2cdab0aa3eb6b95a75b352c88756d4dc724e545ac11fead5a9dbc3b4; host
3aa5df8eaf863afe125d0a51130a33bb1c135a1ac1383132cec42fed254dd0e3.

The scalar count test now includes a cofactor-dividing value that fails only
prime congruence, and a ninth scratch control removes that guard. Earlier
examples could reject through cofactor divisibility too. No receipt constructed
or altered for this negative scalar question. Production prefix before the test
module is identical; actual retained-source comparison verified it. This changes
the Rust test source frame, so prior80c results remain historical, not silently
relabeled. Anchor authority321suites/1444anchors/zero stale PASS; baseline/mutant
executions unrun. Followup-v2 pins fresh source including the control registry,
checks every prior source hash except this test-only file and the identical
production prefix, then runs current native6/Clippy, host3/Clippy and full
CAS/host. Runtime/controls/broad/kernel gates remain pending.
