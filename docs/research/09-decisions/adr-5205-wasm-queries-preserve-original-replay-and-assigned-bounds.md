# ADR-5205: WASM queries preserve original replay and assigned bounds

Status: Accepted
Date: 2026-12-11

## Decision

Expose native Query construction, full/support/exact planning, structural
keys and original-assignment replay through query_json. Reuse the owned typed
DAG language and native constructors. Scopes record provenance: every assertion
and assumption remains active. Native role IDs map back to exact request entry
and node indices, including aliases. Native IDs remain diagnostic, never handles
accepted from another request. A changed native term requires an explicit
projection before this identity projection can expose it.

Native empty target lists select a full plan; support plans also select full
when their targets have no symbols. Exact targets can omit query conjuncts
only when a nonempty target set does not contain those native term identities.

Planning and assignment checking are separate from structured solver search.
The latter, complete model/evidence projection and additional typed sorts remain
required follow-ups in the same top-down implementation. This boundary preserves
the native query object and the replay needed by those consumers.

## Source association and keys

Return SHA-256 of the canonical serialized source object, including scope and
label data, and a separate digest of raw request bytes. A supplied expected
source digest must match before native construction. Native FNV64 structural
keys retain their native role/term semantics and decimal-string u64 counters;
labels can change the source digest while leaving the cache key unchanged.

A native regression observed seven passing tests and one promoted-rational
fingerprint failure. Wide normalized rational components use a separate tag and
length-delimited signed byte encodings. Existing small-rational encoding stays
unchanged. Pool handles never enter the fingerprint. This is an availability
repair; no wrong verdict or accepted invalid evidence is established.

## Assignment and evaluation admission

Accept explicit Bool/BV/Int/rational-Real literal bindings to source variable
nodes. Reject duplicate native-symbol assignments, including aliases, and
inconsistent sorts/widths. Preserve native rational division-by-zero choices
through explicit normalized numerator/quotient pairs; duplicate normalized keys
are rejected. Native completion applies where no choice was supplied.

Before native construction, combine source nodes, binding literals and both
literals per division choice in the shared node/storage/work ledger. Bound
scopes, parent depth, entries, targets and label bytes. Plan traversal estimates
include reachable native expansion, values, symbol names and repeated roots.
Source references are exhaustive over the typed node enum; forward/cross-arena
handles cannot bypass preflight.

Symbolic construction metadata does not bound assigned arithmetic. For replay,
propagate admitted literal bounds through live original-query dependencies and
reserve their resulting precision, depth, storage and repeated evaluation work.
Unused symbolic subgraphs remain unevaluated. All original dependencies must
have explicit values; no unassigned-symbol default is invented. Division-choice
quotient bounds widen possible zero-division results before downstream floor or
integer arithmetic. A fresh assignment and memo are local to the request.

Replay always calls the native plan's replay_original over every original
assertion and assumption. Slicing never authorizes accepting only the submitted
subset. Outcomes distinguish verified assignments, unsatisfied originals,
unassigned/evaluation declines and resource limits. These are native checking
results with kernel_admitted false; no theorem admission or solver verdict is
introduced by planning.

## Validation

Require scope/role/alias/source checks; all four scalar assignment sorts;
original-term rejection after slicing; complete dependency and precision
admission; shared rational interpretations and normalized-duplicate rejection.
A scratch deletion of original replay must kill exactly its dedicated test.
Native key regression, full binding tests, real Node/Chromium execution in both
profiles and complete generated declarations/packages remain gates. Finite
comparison populations and static reachability are not full migration coverage.

Build caches must be private to a source worktree or independently prove the
same source/artifact frame before reuse. Cross-worktree shared-cache runs
observed stale release WASM and a zero-test filtered old binary. Those failed
runs are preserved; later combined-source validation supersedes them without
claiming the historical source was validated. The rational UI expectation is
406: parent396 plus eight explicit assertions and two shared busy/idle checks.
