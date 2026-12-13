# ADR-8505: Check array operands before source reduction

Status: proposed
Date: 2026-12-13

## Context

Source-level constant-array reductions could erase an index or array
sort before typed lowering. Four controls with an unknown index, a
wrong index sort, a wrong value sort, or incompatible array sorts
returned SAT.

## Decision

Require ordinary typed lowering to accept the original command stream
before running the constant-array rewrite. A preflight deadline failure
returns through the normal deadline path. If typed lowering otherwise
declines, preserve the original forms for the existing fallback and
error handling. Run the extra typed pass only when an alias or a
reducible expression is present. Existing source acknowledgement
positions remain attached to eliminated commands.

The preflight reuses the current parser's typing and scope rules and
adds ingest work on affected files. Moving the identities to typed IR
could avoid that extra work. Alias elimination would also need to
retain the source bindings for model and assertion reconstruction.

The preflight stops after command lowering. The execution parse alone
exports source route summaries and records final script totals.
An explicitly selected distinct lowering policy applies to both passes.
