# ADR-2201: WASM uses the pure-Rust SMT-LIB front door

Status: accepted
Date: 2026-12-08

## Context

The browser binding selected only SatBvBackend and reconstructed the assertion
stack itself. This excluded existing pure-Rust arithmetic, UF, arrays, strings,
FP and quantified routes, as well as the session model and evidence commands.
A full wasm32 check also exposed native Instant deadlines mixed with web-time
Instant deadlines. Native std Instant reads panic at runtime on this target.

## Decision

Enable the solver's full pure-Rust feature in axeyum-wasm without any native
oracle. Route the existing single-result JSON function through solve_smtlib.
Add solve_smtlib_session_json over solve_smtlib_session, preserving response
order and every response variant. Models and values use the session renderer;
proofs use the existing checked Alethe export. Unsupported outputs remain
explicit; no new evidence claim or checker is introduced.

Use a target-aware monotonic clock for solver deadlines, the parser and shared IR stop checks: native
Instant on hosts and web-time Instant on wasm32. Native types and behavior stay
the same. Browser callers of parser deadline APIs use web-time Instant.

## Contract

The single-query response retains status, logic, expected and detail. Unknown
is distinct from errors. Expected metadata never affects a verdict. Sessions
return status ok with an ordered responses array; command-state errors and
unsupported responses are members of that array. Fatal parse/solver errors
return status error. A session timeout caps each query, not total session time.
SAT replay, model lifting, and proof revalidation remain owned by the solver.
The binding inherits documented native session limitations, including global
declarations and declining models without a representable SMT-LIB value.

## Consequences

The bundle includes more code and compilation costs more. Real WASM execution
must supplement host tests and target compilation: compilation cannot detect
unsupported runtime clocks. This increment does not claim every logic is
complete or every UNSAT has an exportable proof. Further runtime interfaces
require an inventory and independent boundary tests.

## Portability follow-up

The target audit found two remaining platform branches: local search ignored
its timeout on wasm32, and positive-universal BV reconstruction declined proof
export because of an obsolete native-clock restriction. Local search now uses
the same target-aware clock, and both single-residual and query-scoped instance
proof exports use their existing portable exporter on every target. The native
source-binding and independent replay checks remain mandatory. This extends
existing routes without adding a new proof format or trust claim.

The shared real-runtime suite includes a free-Boolean model refinement that
returned unknown on the prior release bundle and a contradictory query requiring
multiple positive-universal source instances. Native certificate tampering,
expired-deadline and admission-boundary tests accompany these browser cases.

String `SearchBudget` also carries its absolute deadline on wasm32, using the
same web-time clock as its solver callers. Word-route, regex-membership and
online-theory budgets propagate the configured timeout on every target, and
per-candidate budgets clone that deadline. The independent deterministic node
caps and no-timeout default remain unchanged. This requires a wasm32-only
web-time dependency in axeyum-strings; native dependency selection is unchanged.
