# ADR-2900: WASM direct CNF search returns replayable evidence

- Status: accepted
- Date: 2026-12-09

## Context

The WASM surface independently checks DIMACS models and DRAT/LRAT artifacts,
but direct SAT search requires translating input into SMT-LIB. The existing
pure Rust CDCL core already returns total assignments or DRAT steps and has a
deterministic conflict budget. Exposing that producer closes a useful missing
browser capability without adding a solver, proof format or trust anchor.

## Decision

Expose `solve_cnf_json` with strict `{formula, limits?}` JSON, using native
DIMACS parsing and `solve_with_drat_proof_with_limits`. Native sources and
semantics remain unchanged. The schema is `axeyum.cnf-solve.v1`.

SAT requires source-formula evaluation of the complete assignment; UNSAT
requires independent DRAT replay through the existing checker. Return the
assignment or text DRAT artifact so the separate evidence endpoint can replay
it. Bind exact formula/proof bytes with SHA-256. Neither result claims Lean
kernel admission or an SMT lowering/lift map. Revalidation failure is an error,
never a certified verdict. Search exhaustion is unknown.

Admit up to16 MiB request bytes before JSON decoding; an optional stricter
request byte limit is applied after decoding. Default variable/clause admission
is100,000/200,000 before core construction. Default search conflict limit is
100,000; zero admits no search. Default proof step admission is1,000,000 and
applies after production, before independent replay or serialization. Limits
are u32, unknown fields/types are errors, and search/admission responses carry effective limits. Declared variable counts do not allocate parser storage.
Input bytes bound parser token storage, not general heap usage.

These are scoped admission controls, not hard CPU/heap limits: conflict counts
exclude propagation cost and proof production precedes the proof-step check.
Use worker termination for cancellation. The playground includes a direct CNF
example and dedicated mode with its JSON budgets visible.

## Validation contract

Run host and actual debug/release WASM in Node and Chromium. Exhaust subsets
of a fixed clause population against independent JavaScript truth enumeration;
replay every returned assignment/proof through the separate evidence endpoint.
Include unused declared variables, empty formulas, empty clauses, tautologies,
malformed input, deterministic repeat, zero budgets and raised-limit controls.
Delete the complete-proof acceptance guard in an isolated snapshot and require
exactly one negative test to fail. Existing solver/evidence semantics and
native dependency source frame must remain unchanged.

## Consequences

Direct one-shot search becomes available with portable, source-bound evidence.
Incremental CNF sessions, assumption cores and richer native search policies
remain useful follow-up work. This adds no native oracle, ambient budget state
or new evidence checker.
