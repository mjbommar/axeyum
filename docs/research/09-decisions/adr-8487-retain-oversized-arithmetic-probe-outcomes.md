# ADR-8487: Retain oversized arithmetic probe outcomes

Status: proposed
Date: 2026-12-13

## Context

A pre-SAT skeleton refusal can be followed by a bounded online CDCL(T)
probe. If the probe returns unknown, the caller used to discard its reason.
A trace could therefore show several seconds in arithmetic next to a
message about declining before the online probe.

## Decision

Preserve the admission reason and append the bounded probe's unknown
kind and detail when the probe runs. A skipped probe adds no outcome.
A decisive probe still returns its verdict. Preserve the outer resource
classification and the incremental rescue's existing return behavior.
The ordered probe diagnostic can also distinguish an unknown outcome
from a skipped probe.

## Evidence and scope

A paired run on the large arithmetic regression shows that widening the
envelope removes the initial admission refusal but does not recover a
verdict at three seconds. The change records the stage outcome and leaves
the envelope and search policy in place.
