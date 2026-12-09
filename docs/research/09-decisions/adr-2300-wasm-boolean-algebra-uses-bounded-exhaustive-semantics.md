# ADR-2300: WASM Boolean algebra uses bounded exhaustive semantics

Status: accepted
Date: 2026-12-08

## Context

The linked CAS already implements named Boolean formulas, exhaustive truth
semantics, full normal forms and Quine–McCluskey simplification. Scalar CasExpr
is a different syntax and does not expose these operations to JavaScript.

## Decision

Add a `boolean` domain to `cas_json`, using the native BoolExpr operations.
The tagged AST supports constants, arbitrary UTF-8 names, negation, variadic
and/or/xor, implication and equivalence. Boolean names are literal names and
cannot collide with scalar CAS constants. Evaluation requires every referenced
variable, even in a branch whose other operand determines the result.

Expose inspection, evaluation, truth tables, properties, equivalence, full DNF,
full CNF and native QMC simplification. Enumeration is admitted over the complete
variable union for equivalence, capped by both native MAX_VARS (20) and caller
max_rows (default4096). Zero max_rows declines enumeration of constants too.
Rows follow the native sorted-name, ascending binary convention.

Normal-form AST size is calculated before construction. All transformed outputs
must fit max_expression_nodes (default100000), introduce no variables and pass
native exhaustive equivalence replay. Missing assignments and invalid JSON are
errors; admission limits are unknown. Full normal forms are never advertised
when the native variable cap would return the unchanged input.

## Assurance and resources

Results are computed, with explicit exhaustive replay for transformations.
They are not kernel declarations or Lean proof certificates. QMC selects a
cover using the native essential-first greedy rule; no globally minimum-size
claim is made. Limits admit row counts and output expression nodes; they do not
bound simplifier workspace, wall time, JSON parsing or process memory. Calls
remain synchronous; cancellation terminates the worker. Raising limits can make
exhaustive enumeration or prime-implicant generation expensive.

## Validation

Pin strict evaluation, all AST variants, literal variable names, table ordering,
union admission, zero and native-cap boundaries, output-node boundaries and
transformation replay. Deleting the equivalence replay guard must kill exactly
one forged-transformation test in an isolated mutation snapshot. Shared runtime
cases exercise the actual WASM dispatcher in Node and Chromium.
