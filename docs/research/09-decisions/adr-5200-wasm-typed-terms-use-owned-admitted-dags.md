# ADR-5200: WASM typed terms use owned, admitted DAGs

Status: Accepted
Date: 2026-12-11

## Context

SMT-LIB and CNF solving are already exposed, but reusable typed construction,
evaluation and inspection are distinct workflows. Query planning, transformation
and program frontends need a shared ownership boundary. Native TermId values
are valid only inside their TermArena; integers supplied by a consumer cannot
be turned into unchecked native handles. Native evaluation memo entries are
valid only for the assignment that produced them.

## Decision

Introduce a stateless typed-term projection in conservative slices. Each request
owns its arena, flat node list and evaluation memo. References are indices of
earlier request nodes; returned native indices are diagnostic, never handles
accepted by another request. Native constructors own sort checking and native
ground evaluation owns semantics. No adapter evaluator or proof calculus is
introduced. Every admitted response binds to the request bytes; oversized inputs are
declined before hashing or decoding.

The first slice constructs and inspects Bool/BitVec terms and evaluates closed
terms. Bit-vector literals/results are full-width MSB-first binary strings,
including widths above128. Symbol-dependent evaluation reports unknown; it is
not a satisfiability result. Integer/real/array/FP/datatype/quantifier families,
assignments, query solving and persistent handles require subsequent admitted
extensions. The capability response must enumerate the implemented slice.

Admission precedes native construction: bound request bytes, node count, depth,
individual widths and cumulative bit storage/work/output estimates. Reject
forward references and malformed values as input errors; resource ceilings
produce unknown. Primitive operations with additional internal expansion need
an explicit bound before they enter this slice. This contract admits neither
unbounded BigInt growth nor arbitrary operator names.

A fresh memo is local to each request. Closed terms may share it; terms depending
on unassigned symbols are reported unevaluated, conservatively even when a
short-circuit result could be computed. Output keeps request node identity and
native canonical identity distinct. Ground evaluation is not proof admission.

## Validation obligations

Verify actual native construction/evaluation on both sides of width128,
sharing, type errors, ownership/forward-reference rejection and ordinary
resource boundaries. Degenerate argument populations include zero divisors,
oversized shifts, sign corners and invalid widths. Real Node and Chromium
execution and complete generated declarations are required before integration
is called validated. Native tests are regression evidence, not universal proof.
New family additions must preserve source binding, exact values, totality,
admission and future model/proof lifting under the foundational DAG.
