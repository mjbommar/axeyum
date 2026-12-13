# ADR-8510: Run the concrete string witness probe once

Status: proposed
Date: 2026-12-13

## Context

The SMT-LIB source-first ladder ends with deterministic bounded witness
enumeration over the parser's immutable concrete string problem. On a
miss, the packed solver can leave an unknown, and the front door then
runs the same enumeration again. The packed solver and string gate
update the arena and verdict, while the witness search reads the same
source problem and assignment cap.

## Decision

Skip the later concrete witness probe when the source-first ladder
already ran. Keep the probe after the packed solver on paths that did
not enter the source-first ladder. This preserves the original query
and witness replay check, and avoids charging the same search twice.
