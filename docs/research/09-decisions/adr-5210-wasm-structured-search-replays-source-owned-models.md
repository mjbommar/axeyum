# ADR-5210: WASM structured search replays source-owned models

Status: Accepted
Date: 2026-12-11

## Decision

Extend query_json with native scalar search over the admitted owned DAG and
native full/support/exact QueryPlan. Preserve source roles, labels, scopes and
both original/submitted keys. Use the existing pure Rust dispatcher, with
bounded conflict, node, CNF and cooperative time settings. A worker supplies
external cancellation; cooperative deadlines are not a hard runtime guarantee.
The broader typed-sort, evidence and consumer migration remains required.

An unsat result over submitted conjuncts establishes unsatisfiability of the
original conjunction by inclusion. It remains a native solver verdict: this
route does not export a proof or admit a kernel theorem. Do not promote a
configuration flag into a claim that every dispatch route exported evidence.

A sat candidate must project native symbol values to request-local source
variable nodes, deduplicating aliases by native symbol identity. Preserve the
complete rational division interpretation table. Reconstruct a new owned DAG
from the original source and projectable literal values, re-admit assigned
precision and evaluation work, and replay every original assertion and
assumption. Only verified original replay permits publishing sat and its model.
Missing assignments, nonprojectable values, resource refusals and failed replay
remain explicit nondecisions. Never complete a missing assignment in the wire.

## Admission and native interfaces

Admit source construction/planning before search. Bound model component bits,
total projected storage, combined source/binding/interpretation nodes and result
bytes. Inspect borrowed native model values before cloning/formatting them.
Expose exact rational component-bit metadata from the shared pool without
cloning its value just to measure it. Literal conversion and original replay
share the existing bounded typed IR machinery.

Native Model division interpretation ordering must compare exact normalized
components. Keep the existing small-component order; promoted values cannot be
narrowed or ordered by pool allocation identity. A native ordinary regression
observed one positive model test and one promoted-key panic before the repair.
This establishes an availability defect, not a wrong verdict.

## Validation

Require satisfiable and unsatisfiable original queries, full-width scalar model
projection, alias/source mapping, original replay after slicing, explicit model
interpretations, malformed inputs and resource refusals. Native and actual
Node/Chromium runs in both profiles remain gates. Static reachability and finite
comparisons are not migration parity. Core changes also require workspace,
full-profile solver and dispatch-frontier checks before integration acceptance.
