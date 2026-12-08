# ADR-2203: Preprocessing cost probes respect encoding and time limits

Status: accepted
Date: 2026-12-08

## Finding

The full WASM front door's 8,192-bit multiply playground example ran for over
30 seconds and reached about 2.7 GB RSS despite a one-second solve budget. The
probe was terminated. The optional reduction_shrinks_encoding cost comparison
called unbounded lower_terms twice, before the SAT backend's projected encoding
refusal. The lowerer already has a deadline-aware entry that polls inside
quadratic multiplier/divider circuits, but this call site did not use it.

## Decision

Skip this optional circuit-size comparison if either candidate exceeds the
backend's existing absolute projected clause ceiling. Keep the reduction and
its reconstruction trail and let ordinary dispatch decide or refuse it.
For candidates below that ceiling, use lower_terms_with_deadline for both
lowerings, sharing the caller's existing absolute deadline. An unsuccessful
cost probe keeps the reduction, as before. No solver verdict or proof is
inferred from a cost estimate.

This repairs a resource-boundary bypass. It does not add a logic, change BV
semantics, increase a solver limit, or weaken SAT replay. The backend still
applies caller-specific encoding/memory limits when deciding the chosen query.

## Regression

Run the oversized query through native SMT-LIB and the shared Node/browser
runtime cases. Its reduced SAT witness must remain reachable without first constructing
the oversized multiplication circuit. A budget refusal remains unknown when
no route decides the query. Preserve affordable cost comparisons and the existing
preprocessing tests. Run dispatch's progress-frontier gate in addition to the
full solver/workspace gates.
