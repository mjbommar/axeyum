# Admitted matrix-group actions

## 2026-12-10 — implementation boundary recorded

Base combined3af9f9623. Read foundational DAG and architecture review before
choosing internal admission interface. ADR4500 reserves complete matrix-action
scope, starting with arithmetic/determinant prerequisites. Shared caller-owned
budget owns GroupBudget; narrow internal work charge and actual i128 storage
accounting precede upstream work. Exact field evidence and safe arithmetic are
separate obligations. No arbitrary small-prime final shortcut. Vector order
and projective image order retain distinct scopes. Current primary/combined
validation unchanged; implementation/validation still required.

## 2026-12-10 — admitted determinant prerequisite written

New matgroup_admitted module exports MatrixBudget/Limits/Usage/Error and
determinant_mod_p_admitted. Caller-owned budget owns downstream GroupBudget,
with narrow crate-internal external_work bridge. Matrix allocation estimates
use actual i128/Vec sizes and checked cumulative bytes/addressability before
clone. Work, including field validation, is shared with downstream groups.
Primality uses documented exact native domain; beyond it returns exact-evidence
required, not composite. Thirteen-round bit-width work/workspace estimates are
precharged. Modular elimination reuses unsigned nt mul_mod with its nonzero,
below2^127 modulus precondition; inversion uses admitted Fermat powering to
avoid signed Euclid coefficient intermediates. Empty/singular results retain
mathematical conventions. Computed determinant only, no proof receipt.

Five tests written for ordinary sign/singular/empty determinants, invalid vs
unavailable field evidence, shared work refusal with positive control, fixed
copy-byte refusal with same-profile empty positive, and modular arithmetic.
Two isolated controls delete primality-work and copy-byte guards separately.
Registry-v1 passes165floor/all-held; five new public functions classified
uncertified. Single-file format and whitespace checks pass. Native all-target
release check-v1 submitted (tool session49352), waiting existing heavy jobs.
No compile or native execution pass yet.

Harness-v1 failed2of36tests due one inherited stale LRA completeness anchor
(index+1 changed to rest by connected search). Refreshed both original/mutated
anchor bodies to rest, harness-v2 passes36tests. Isolated LRA controls replay
submitted to verify behavior, not merely anchor presence. This incidental
repair remains isolated; main/combined pinned source unchanged. Logs under
`/var/tmp/axeyum-wasm-matrix-*`. No source-trigger/certificate construction.

All-target release native CAS check-v1 actual tool exit0,44.51s; receipt0
retained. Native followup-v1 starts source-pinned registry/Clippy/five focused/
fullCAS, targetmatrix-action-target,8G/slots3/jobs1. Controller
`/var/tmp/axeyum-wasm-matrix-native-followup-v1.py`. No native execution pass yet.
Refreshed LRA completeness control behavior passes:192baseline,54controls all
kill nonzero, specific completeness guard kills1. Independent log audit retained.
Harness-v2 36PASS; initial stale-anchor failure preserved. Native source frozen
for followup; action construction and WASM exposure remain unimplemented.

## 2026-12-10 — guard queue and archive space recovery

Native followup source5a3bde58 confirmed frozen. Correct focused5-count audit
and fullCAS execution/list equality remain required. Matrix controls-v1 waits
that source-matched native0, then runs two independent suites, baseline1 and
each deletion kills1. Controller `/var/tmp/axeyum-wasm-matrix-native-controls-v1.py`.
Clippy still live/waiting; no terminal failure inferred from empty log.
Archive recovery-v3 audits two inactive predecessor targets (group integration/
invariant wire), no active command/environment/supervisor references. Removed
470static compiler archives/3072767690nominal bytes; preserved322artifact hashes
and relisted7nonzero test binaries. Actual free6729560064→9682673664. Receipt
`/var/tmp/axeyum-wasm-idle-static-cache-recovery-v3.json`. No source, receipt,
metadata, executable/shared library or WASM removal. Main manifest genuine
native dump remains active, and all existing target/control queues unchanged.

## 2026-12-10 — Clippy documentation fix and fresh frame

Followup-v1 terminal1: Clippy doc_markdown requires backticks around GroupLimits
in new MatrixLimits documentation. Exactly one reported lib lint; no focused/
fullCAS execution followed. Dependent controls-v1 terminal1 before baseline on
failed prerequisite, not a guard survivor/test failure. Retain all old logs.
Corrected one doc comment, no algorithm change. Fresh followup-v2 repeats
all-target check/Clippy then5focused/fullCAS under newly pinned source; fresh
controls-v2 queues both guard deletions after native0. No pass inferred.
Controllers `/var/tmp/axeyum-wasm-matrix-native-{followup,controls}-v2.py`.
A liveness poll raced supervisor termination; terminal receipt/log identified
actual failure before new run. No restart merely for an observation timeout.

## 2026-12-10 — fresh compilation and Clippy independently pass

Native followup-v2 source671b9e86 unchanged, all-target release check exit0
27.33s and Clippy exit0 44.29s independently rechecked from logs/exits/source
hashes. Receipt followup-v2-compile-independent-audit.json. These are native
compilation/lint results, not executed determinant tests.5focused/fullCAS now
building; two scratch controls wait native0. Original doc-lint failure remains.

## 2026-12-10 — complete determinant native frame independently passes

Followup-v2 terminal0: native all-target check/Clippy plus5focused and fullCAS
2292passed/0failed/11ignored over2303actual names. Independent audit verifies
source671b9e86, binaryce5b514b, every executed name, listing and ignored set;
full population exactly equals checked combined parent union plus five new
determinant cases. Retained focused/full binaries and listings in matrix-action-
frame-v2-retained. Receipts followup-v2-{focused,full}-independent-audit.json.
This covers ordinary determinant/field/refusal/arithmetic cases, not universal
correctness, point-child execution or action/WASM/kernel exposure. Two native
primality/copy guard controls now eligible/running; no guard pass inferred.

## Native prerequisite scope complete

Both scratch guard deletions independently pass (baseline1/kills1 each), source
671b9e86/log/exit audit `/var/tmp/axeyum-wasm-matrix-native-controls-v2-independent-audit.json`.
Native check/Clippy/5focused/2292CAS11ignored had already passed independently.
Archive native scope. Point/bridge successors complete; adapter actual WASM and
final integration/aggregate remain successor work, not claims of this gate.
