# ADR-3300: WASM incremental CNF returns evidence over active user clauses

Status: accepted
Date: 2026-12-09

## Context

The browser CNF entry point creates a fresh native solver per call. Consumers
also need persistent clauses, nested scopes, temporary assumptions, and learned
clause reuse. A warm search result alone is insufficient evidence for a public
SAT or UNSAT answer.

## Decision

Expose an owned `CnfSession` and a JSON batch entry point over the existing pure
Rust incremental CDCL core. User variables have a stable dense namespace;
internal scope selectors use a separate explicit map. A clause in a scope is
guarded by that scope's selector. Each solve assigns every created selector:
active scopes true and popped scopes false. Popping never deletes native clauses.
New user variables can be allocated after selectors without changing earlier IDs.

SAT publication checks the encoded assignment against every permanent guarded
clause and current native assumption, then projects it and checks the active
original user clauses plus all requested user assumptions.

For UNSAT, validate that the native failed-assumption core is a subset of the
actual native assumptions. Project its user literals and check membership in
the requested user assumptions. Run a separate bounded proof-producing search
on active original user clauses plus this subset. Independently replay its DRAT
proof before publishing UNSAT. Include this exact DIMACS proof basis, the full
query DIMACS, both hashes, the failed user assumptions, and diagnostic scope
core entries. The subset need not be minimal. An empty subset means the active
user clauses alone are inconsistent. The cold source proof removes scope
lowering and opaque warm state from the UNSAT evidence dependency.

Profiles bound operations, user/native variables, clauses, literals, assumptions,
created scopes, per-search and lifetime conflicts, proof steps/literals/estimated
text bytes, and request/response/formula sizes. Proof recording rejects a step
before copying it when its budget would be exceeded. Formula text is sized
before export allocation. These are admission/search limits, not a hard heap
or wall-clock quota. Learned clauses remain managed by the native engine.
Worker ownership and termination provide application-level isolation.

## Consequences

Warm SAT search reuses native state. UNSAT publication requires an additional
cold search and can return unknown when its proof budget is insufficient even
if warm search found a contradiction. No kernel theorem admission, core
minimality, or benchmark speedup is claimed. Standalone model/DRAT checking can
replay exported evidence without the session object.

## Validation required before landing

Host and actual WASM tests must cover nested scopes, allocation after selectors,
assumption lifetime, independent truth-table comparisons, exported evidence
replay, and lower/raised admission controls. Checker guards require isolated
mutation controls. Runtime and workspace gates remain pending until recorded.


Host116 tests and all-target Clippy pass. Debug/release WASM builds and target
Clippy pass; Node and Chromium6976 checks each in both profiles, and playground
111 checks in both profiles, pass. An isolated baseline10 passes; each of eight
admission deletions kills exactly one intended test. The first mutation run
measured seven deletions and left an eighth unapplied due to a formatting anchor;
the corrected full rerun measures all eight. Workspace validation completes with6000 passed/0 failed/15 ignored across25
Cargo-authority library targets, independently audited against actual test lists,
binary hashes and current source fingerprints. The unchanged native kernel
dependency frame separately passes2654/0/1 across2655 names. Detailed provenance
is recorded in the runtime lane notes.
