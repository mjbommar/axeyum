# ADR-3400: Warm CNF derivations have lifetime admission

Status: accepted; implemented and validated
Date: 2026-12-09

## Context

WASM CNF sessions bound source clauses, literals, variables and conflicts.
Conflict counts alone do not bound retained learned literals. The clause arena
keeps deleted clauses as tombstones, so a live-clause count is insufficient.

## Decision

Add opt-in lifetime derived-addition/literal admission to the native Boolean
incremental solver's discarding sink. The existing sink callback precedes
permanent learned-clause allocation. Charge an addition atomically before
acceptance, including terminal empty clauses. Deletion and solve boundaries do
not refund usage. Default and proof-recording constructors remain unbounded.
The bounded constructor is Boolean-only: theory lemmas bypass the DRAT sink and
are not covered by this quota. Inputs remain caller-controlled.

Admission also checks target contiguous-vector addressing against actual
existing physical clause/literal slots plus additions in the current solve,
including capacity-growth headroom. Public storage counts distinguish physical
slots, including tombstones, from live learned clauses and cumulative admitted
additions. This is a logical storage/admission model, not a heap/time quota.
Analysis scratch space, source copies and allocator overhead remain separate.

A refused sink step can leave a consumed conflict on an incomplete retained
trail. Capture counters, then reset assignments after sink failure before a
later solve can reuse them. Keep valid learned clauses and heuristics. Refusal
returns an undecided result. Tests use valid SAT/UNSAT queries and check retry
behavior and original-source models; no false proof is required.

WASM selects the bounded constructor, exposes immutable instance limits and
usage, and maps typed quota refusals to unknown reasons. Input records and native
storage growth are checked before addition. Both the cold source-proof search
and one-shot CNF producer use a shared bounded proof sink, with source-plus-
derived addressing checks before recording/allocation. One-shot proof-step
admission previously occurred only after recording; it now stops production
before exceeding step/literal/byte caps. One-shot inputs gain a literal cap and
variable-table address admission. SAT and UNSAT evidence retain ADR3300's source
binding and replay requirements.

## Required validation

Focused and workspace tests, full solver-feature tests, actual debug/release
WASM in Node/Chromium, source evidence replay, lower/raised admission controls,
and isolated guard deletions. The separately running kernel dependency frame
contains no CNF dependency and stays frozen; no kernel/CAS/IR/arith changes are
part of this increment. No speedup or mathematical proof claim is made by the
resource counters.

## Validation

The current Rust/manifest source capture is
`059434376739ccfc986f3e01d97d9934f503adc92d74829cb6100aa780191a3e`.
Workspace library tests outside the independently running kernel population:
6,027 passed, 0 failed, 15 ignored across 25 authority-derived populations;
CNF contributes 652 and WASM 128. Full-feature solver tests pass 2,010 and the
frontier suite passes 12. Actual binary test lists, recorded cases, binary hashes
and unchanged sources were independently audited. Frontier measurements are
comparable but not ratchetable on this host; no speedup is claimed.

Native/WASM all-target Clippy and debug/release WASM builds and target Clippy
pass. Node and Chromium each pass 7,037 runtime checks in both profiles;
the playground passes 119 in both. Isolated mutation baselines contain 4 native,
4 recorder, 4 one-shot and 14 session tests. All 28 deliberate guard deletions
cause exactly one failing test each. Detailed logs and artifact fingerprints
are recorded in the WASM lane notes. The kernel dependency population is recorded independently in the WASM lane
notes; this CNF result does not substitute for that separate coverage audit.
