# ADR-8504: Retain array aliases under lexical binders

Status: proposed
Date: 2026-12-13

## Context

Constant-array inlining substituted the defining expression into every
occurrence of an alias. A lexical binder can shadow a free name in that
expression, or shadow the alias itself. In a paired test this changed a
satisfiable query to UNSAT and a contradiction to SAT.

## Decision

Before inlining, exclude any candidate alias mentioned within a lexical
binding form. Keep those declarations and assertions for the typed
array path. Traverse each source node at most once in the binder scan
and poll the ingest deadline. Run the scan only when alias discovery
finds a candidate. Scope-aware substitution could recover more of the
optimization after it is validated against source replay.
