# ADR-2209: WASM CNF evidence is checked against explicit premises

Status: accepted
Date: 2026-12-08

## Decision

Expose `check_cnf_evidence_json` with a strict tagged request selecting `model`,
`drat`, `drat_binary`, or `lrat`. Every request supplies a DIMACS formula.
The binding reuses the independent native full-assignment evaluator, forward
DRAT checker (streaming for textual proofs), and LRAT checker. No search result
or proof producer is trusted as a checking result.

A `verified` receipt has `claim: sat` only after a total Boolean assignment
satisfies every premise clause; `claim: unsat` requires all proof steps to check
and an empty clause to have been derived. Native verified-false, resource-out,
and interrupted outcomes are distinct unknown reasons. An invalid inference or
false assignment is rejected, while syntax/shape failures are errors.
Rejecting a candidate model does not assert UNSAT. Checking a proof prefix that
has not derived the empty clause does not assert SAT.

Receipts use schema `axeyum.cnf-evidence.v1`, carry exact formula-byte SHA-256
and evidence SHA-256, name the evidence format, and report variable/clause counts. Evidence bytes mean
UTF-8 proof text, raw binary DRAT bytes, or compact JSON serialization of the
Boolean assignment (DIMACS variable 1 at array index 0). Digests bind receipts
to delivered inputs; they do not authenticate those inputs or attach an SMT
query's lowering/lift map. A CNF proof therefore establishes that CNF only.

## Resource and runtime contract

Proof requests require a u32 `max_steps`; zero permits no proof steps. Text DRAT
uses the existing bounded streaming checker. Binary DRAT and LRAT parse their
whole input before their step limit is applied. No time or hard memory bound is
claimed. All calls are synchronous, so the playground offers worker termination
and disables its unrelated solver timeout in evidence mode. Malformed proof
tails reached by the checker remain failures, even after a prior empty clause.

## Verification

Host and real WASM controls cover accepted text/binary DRAT and LRAT proofs,
the same proof rejected against satisfiable premises, exact premise digests,
zero-step budgets, empty/incomplete proofs, malformed tails, and total model
checking. An out-of-tree mutation removes the DRAT verified-true versus
verified-false distinction; exactly the incomplete-proof regression must die.
