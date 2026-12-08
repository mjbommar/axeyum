# ADR-2202: WASM optimization preserves configuration and priority

Status: accepted
Date: 2026-12-08

## Context

The native SMT-LIB optimization entry points accepted SolverConfig but discarded
it and invoked default-config optimizers. That would make a browser timeout
argument ineffective. The lexicographic wrapper also continued after an
unknown, unbounded or infeasible predecessor, reporting later independent
optima even though it could not fix the predecessor at a finite optimum.

## Decision

Pass the caller's configuration into the existing Int/unsigned-BV optimizers.
Their existing cooperative timeout applies per objective, with parsing outside
that search budget. This is not a hard interruption or total-script deadline.
The lexicographic wrapper returns the finite optimum prefix plus the first
non-optimal outcome, then stops, matching the typed LexOutcome contract.
Independent (box) optimization continues to answer every objective separately.

Expose optimize_smtlib_json(input, timeout_ms, lexicographic) in axeyum-wasm.
Successful execution returns status ok, mode lex/box and ordered objectives.
Objective statuses are optimal, unbounded, infeasible or unknown. An optimal
value is a decimal string: i128 values must not lose precision crossing a
JavaScript number boundary. Fatal parse, unsupported-sort and backend failures
remain status error. A top-level ok is not an optimality claim.

The playground runs verdict, session and optimization calls in a dedicated
module worker, renders JSON responses with textContent, and exposes Cancel by
terminating the worker. A new worker loads a fresh engine. Cancellation is a UI
state with no solver verdict, and no result from the terminated instance is
accepted. This does not change the synchronous Rust ABI.

## Evidence boundary

Reuse the native optimizer's replay-checked feasibility probes; add no new
operator, encoding or trust anchor. This wrapper does not export an optimality
certificate. Supported objective sorts and widths are the native optimizer's
(Int and unsigned BV up to 127 bits); session model rendering is separate.
The new response must not imply the model from an unrelated solve is optimal.

## Validation

Regress caller budget propagation with a zero-budget query and a positive
control; distinguish independent and lexicographic interacting objectives and
stop after an unbounded predecessor. Exercise exact values beyond 2^53 in
host and real WASM tests. Preserve the existing native optimization tests.
