# ADR-8454: Preserve declaration identity across scope exit

Status: proposed
Date: 2026-12-12

## Context

The [session probes](../../plan/notes/solver-review-b.md#declaration-lifetime-matrix)
show retired names resolving after scope exit, conflicting redeclarations,
and historical model signatures leaking into subsequent queries. Terms in
earlier queries continue to refer to the original declaration IDs after
the whole batch has been parsed.

## Design

Remove an active user lookup entry by declaration ID when its lifetime
ends. Keep its record in the arena and allocate a fresh ID on subsequent
declaration. Unbinding an earlier ID again leaves the current binding
intact. Internal lookup and historical ID iteration retain their existing
behavior.

Track the active signature independently of the append-only declaration
registry. A query's signature can have holes. Preserve the prefix path
for scripts without retirements. The session must apply both name
retirement and query-specific projection for the same stack transition.

## Validation before parser adoption

Inspect passes that iterate all declarations or reconstruct terms by
name. When two IDs share source spelling, keep backend identities
distinct or select only the active query slice. Probe model replay and
serialization for both queries in a batch with a redeclaration. Include
constants, functions, scoped sorts, datatype names, packed declarations
and routes that perform their own source lowering. The arena regression
covers user and internal names, stale IDs and historical term identity.
The parser still uses its existing declaration lifetime.
