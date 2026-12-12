# ADR-8449: Restore parser definitions at assertion boundaries

Status: accepted
Date: 2026-12-12

## Context

A local definition of `p` as false survived a matching pop. Both a
nullary function and an assertion named `p` could then decide a later
query as UNSAT. [SMT-LIB 2.7, pages 59–60](https://smt-lib.org/papers/smt-lib-reference-v2.7-r2025-07-07.pdf#page=59)
treats named closed terms as definitions and makes global lifetime a
start-mode option. This addresses part of ADR-0342 S3.

## Decision

Store parser-owned bindings in four namespaces for aliases, macros,
sorts and named terms. For each nested insertion log the previous value
at its exact depth. Restore bindings on pop. Clear local definitions
on reset-assertions. The declared sort map controls lookup even while
the arena retains interned sort IDs. Preserve global bindings when
explicitly requested in start mode. Validate this option on word recovery
as well. Keep assertion lifetime independent of that option.

A count is a u32, but two valid counts can exceed that range. Use u128
depth for parser state and the const-array eligibility scan. The number
of commands fits usize on supported targets. Neither scan allocates
frames for empty levels.

## Alternatives and consequences

Copying the maps at each push would scale with all visible bindings.
The undo log adds storage proportional to nested writes, including
overwrites, and ordinary top-level insertions require no log entry.
Lookup still uses the existing hash tables. A failed lookup can reject
the batch. Interactive continuation, retiring ordinary arena symbol
and function names, fresh sort IDs on redeclaration and checking named
term closedness remain open. In particular, a popped constant can still
appear in a model. No inference of session conformance or positive
training labels follows from this change.
