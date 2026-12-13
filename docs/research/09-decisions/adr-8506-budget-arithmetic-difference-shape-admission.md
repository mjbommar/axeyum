# ADR-8506: Budget arithmetic difference-shape admission

Status: proposed
Date: 2026-12-13

## Context

The oversized arithmetic skeleton can try bounded online integer
search when it is outside the difference-logic fragment. That shape
check scanned without the active deadline and installed the zero
symbol used for model lifting. The optional pre-SAT rescue also
passed an unscoped configuration to the oversized probe.

## Decision

Share numeric and edge analysis between shape admission and solving.
Only the solve path installs the internal zero symbol. Numeric equality
analysis still interns its two comparison terms to preserve structural
atom sharing and the existing admission ceiling.

Pass the active arithmetic deadline into the shape check and into the
optional rescue. Recompute the remaining time after classification
before starting online search. Preserve the direct and evidence
solver routes and the existing oversized probe limit.
