# ADR-8450: Require unambiguous assertion labels for core output

Status: accepted
Date: 2026-12-12

## Context

Two active assertions with the same label yielded a two-element core
whose entries were indistinguishable. Even when every user name was
unique, the convenience API could report the quoted symbol
`|assertion #0|` and the synthetic name of the first unnamed assertion
as the same string. A consumer cannot reliably join that output to its
source. See [SMT-LIB 2.7, section 4.1](https://smt-lib.org/papers/smt-lib-reference-v2.7-r2025-07-07.pdf#page=59)
and [ADR-8449](adr-8449-scoped-parser-definitions.md).

## Decision

Use one attribute reader for term registration and assertion labels.
Reject missing and list-valued names, repeated name attributes and
a top-level label already bound as a named term. Check before registering
the new term. A local name may be reused after its scope closes.

The direct core API checks its synthetic namespace against the active
query, including deleted assertions. Return an unsupported error for a
collision. The session protocol never emits synthetic names. It can
answer the same valid query with the original source labels alone.

## Alternatives and limits

Deduplication loses assertion identity. Renaming a source symbol would
break replay. Changing the output to typed assertion IDs would require
a coordinated API migration. The collision check uses a linear scan
and indexed lookup, with no second registry. The reader still loses
some quoting distinctions. General name freshness, nested term
closedness, macro expansion and source-only recovery require separate
coverage. This change does not certify the underlying UNSAT verdict.
