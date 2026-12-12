# ADR-8446: Bind model output to declarations at check time

Status: accepted
Date: 2026-12-12

## Context

The parser interns an entire script into one arena. A backend completing
all Boolean symbols can assign a value to a declaration appearing after a
check. Session rendering previously iterated over the whole declaration
registry and could invent a default even when the raw model omitted the
symbol. A subsequent declaration also left the last query available for
requests about a different signature.

## Decision

Record declaration boundaries only after a check. Store the next command
index and the old constant and function counts. Consecutive declarations
at the same index share a boundary. Keep these positions consistent with
the insertion of the sequence congruence constraint. Track the declaration
ordinal of each late user constant once.

At a check use the corresponding registry prefixes for model rendering
and preference search. Remove future user constants from returned SAT
assignments with `Model::retain_symbols`, preserving internal symbols,
functions and certificate data. The session tracks new declarations and
definitions as changes invalidating the previous check. This applies to
model, value, core and proof requests. A fresh check restores availability.
The typed single-result request helpers decline a batch containing stale
requests of their kind. The convenience model accessor remains available
without an explicit request.

## Alternatives

Reparsing each check prefix duplicates work and changes arena IDs.
Filtering only printed names still leaks assignments through the Rust
and Python APIs. Rebuilding a model from selected symbols risks losing
certificate data. Recording complete per-query copies of the signature
takes quadratic space for alternating declarations and checks.

## Consequences

No new command variant or external solver dependency is needed. Direct
registry access continues to describe the complete script. The added
index covers declaration order. Nested declaration lifetime across pop,
global-declaration options, whole-arena effects on search and the
lifetime of internal solver state require separate checks.
