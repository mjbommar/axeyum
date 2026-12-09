# ADR-3450: CNF evidence has source and proof admission

Status: accepted; implemented and validated
Date: 2026-12-09

## Context

Standalone model/DRAT/LRAT checking already binds explicit DIMACS premises and
independently checks evidence. Its step limit does not bound request decoding,
source copies, proof parsing, literal volume or LRAT references. Native proof
checking uses sparse assignments; declared variable counts alone do not imply
dense checker allocation. Producer variable-table admission is a different
requirement and must not be copied to this checker without justification.

## Decision

Preserve the existing native model evaluator, parsers and proof rules. Add an
optional strict `limits` profile to all four evidence request variants, plus a
fixed 16 MiB cap before JSON decoding. Admit source/proof bytes and conservative
target parser-vector headroom before native parsing. Binary DRAT and LRAT retain
whole-proof parsing, bounded by those byte controls; text DRAT remains streaming.
Post-parse source limits count clauses and literal occurrences. Assignment
values are admitted before model evaluation and digest serialization.

Before native proof checking, admit cumulative steps, proof literals and LRAT
references, per-step literals/references, and source-plus-added clause storage.
DRAT admission happens as the native iterator feeds the native forward checker;
LRAT admission precedes checking the parsed proof. References include ordinary
hints, RAT candidate IDs and their hints, and deletion IDs. Literal counts include
DRAT deletion steps. Deletions never refund the conservative storage accounting.
These limits govern admission to checking; byte limits govern parsing itself.

Resource refusals return `unknown` with typed reasons and never a claim.
Profiles and source digests are reported for decoded non-error results;
refusals before evidence admission can omit evidence digests. Errors can omit
this context. The fixed predecode refusal only reports
schema/status/reason. Mathematical rejection and malformed syntax retain their
existing meanings. Sparse variable namespaces remain available; no artificial
producer-style dense-table bound is imposed on proof variable IDs.

Use checked arithmetic in the common native signed-literal conversion. The
source review found an unchecked intermediate operation; no malformed-proof
payload or operational reproduction is needed. Valid signed-literal round trips
control the conversion's identity. This change does not alter proof rules.

## Limits and validation

These are logical volume and target-vector checks, not hard heap/time quotas.
Parser scratch is bounded conservatively by admitted byte length; full parsed
binary/LRAT proof arrays and checker maps still coexist. Propagation, RAT search,
allocator overhead and wall-clock work are separate. Applications can terminate
a worker for cancellation. No benchmark speedup or kernel admission is claimed.

Required checks: valid native-produced DRAT/binary/LRAT receipts, lower/raised
resource controls, isolated guard deletions, workspace/full-solver tests, native
and WASM lint, real debug/release WASM in Node/Chromium, and playground checks.

## Validation

Source capture
`7b906188588b38b67d63ae61149cb9a6354474207e81d69e105c65799e4d0f01`
is unchanged through the final gates. Workspace library tests outside the
separate kernel population pass 6,036 with 0 failures and 15 ignored across
25 authority-derived populations, including CNF 653 and WASM 136. The explicit
full-feature solver suite passes 2,010. Independent audits match actual binary
test lists, every recorded case, binary fingerprints and current source files.
The unchanged kernel dependency population separately passes 2,654 with 0
failures and 1 ignored; its exact 2,655-name coverage audit remains valid.

Native/WASM all-target Clippy and debug/release WASM build/target Clippy pass.
Node and Chromium each pass 7,081 runtime checks per profile; the playground
passes 124 per profile. All 18 isolated admission guard deletions cause exactly
one failure each from the green 8-test baseline. The native conversion identity
mutation causes one failure from its green 1-test baseline. New proof controls
use native-produced valid proofs and independent replay. No malformed-proof
reproduction or benchmark speedup is claimed. Detailed source/artifact hashes
and gate logs are recorded in the WASM lane notes.
