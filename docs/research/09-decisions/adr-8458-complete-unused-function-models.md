# ADR-8458: Complete unused function interpretations in model output

Status: accepted
Date: 2026-12-12

Session and typed model output applied a default to unconstrained
constants but silently omitted functions without a backend interpretation.
This surfaced when a globally declared unary function stayed in scope
across pop and reset, but the empty query's model did not include it.

Use the existing typed default interpretation for a visible function
only when the active query does not reference its ID. Include check
assumptions in that query. On the first missing interpretation, walk
distinct assertion terms once and collect applied function IDs. If a
referenced function has no interpretation, decline model output.
The retained interpretation is used whenever it exists.

Value queries use the same default when a requested application
mentions a visible unused function. Only requested functions are
completed, and only in the temporary evaluation assignment. This
leaves the solver's checked model, verdict and proof unchanged.
See [the session lane](../../plan/notes/solver-review-b.md).
