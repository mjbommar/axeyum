# ADR-6940: Preprocessing cost probes use the bit-lowerer sort authority

Status: Accepted
Date: 2026-12-12

## Context

A typed string equality reached the optional preprocessing encoding-cost probe.
Its feature-based denylist omitted sequence sorts, so the probe called bit
lowering on a native sequence symbol and panicked. The ordinary lowerer already
provides a canonical unsupported-sort preflight.

## Decision

Use that sort preflight in addition to the existing bounded feature scan before
measuring either original or reduced circuits. If either is not directly
bit-lowerable, skip the optional measurement and retain the existing reduced-query
handling with reconstruction. This changes the cost probe boundary; it does not
invent string bit lowering or remove model reconstruction/replay obligations.

## Evidence obligations

A native regression checks sequence queries on both sides of the comparison and
pairs them with positive/negative supported-Boolean cost comparisons. Typed
string search remains an integration regression. Required current solver,
frontier and workspace gates remain separate. The observed defect was a panic,
not an observed incorrect SAT or UNSAT verdict.
