# ADR-8459: Expose structured unknown reasons in WebAssembly

Status: accepted
Date: 2026-12-12

The WebAssembly text front door exposed a debug string for undecided
results. Consumers had to parse the display format to distinguish
timeouts, deterministic resource limits and incomplete procedures.

Add a `reason` object with the solver's stable wire kind and the
diagnostic detail on unknown solve, session and optimization results.
Keep the existing display detail. SAT, UNSAT and command errors keep
their current response shape. Route telemetry and the binding share
the same spelling function for all seven current reason kinds.

The host binding controls serialize all seven variants. The strict
review reader checks the full vocabulary against the Rust mapping.
This records the classification selected by the solver. It does not
certify a verdict or imply that a policy should learn from the result.

Python's SMT-LIB `Outcome` and `Response` expose `reason_kind` and
`reason_detail` properties. They use the same wire kinds as WebAssembly
and route telemetry and return `None` when there is no unknown reason.
Existing Python status, text and detail remain unchanged. The separate
typed solver's legacy enum labels keep their existing spelling.
