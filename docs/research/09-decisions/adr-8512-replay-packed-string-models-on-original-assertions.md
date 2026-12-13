# ADR-8512: Replay packed string models on original assertions

Status: proposed
Date: 2026-12-13

## Context

A packed SAT assignment can replay in the lowered arena even when a
source-string witness is unavailable. The review found four such
cases. Two exceeded the existing recursive source evaluator's depth
bound, even though their decoded words satisfy the original formulas.

## Decision

Use the solved script's own declared string bindings to decode the
packed model. Pass a complete witness to the original source evaluator
through a bounded explicit work stack. The checker uses the existing
operator semantics, including the bounded regex matcher. Structural
steps and string work share limits across the source assertion stack.

Return a separate optional source-check result. A missing binding,
unsupported expression or exhausted budget prevents verification. This
decision does not change routing, strengthen the exported certificate
kind or alter the existing bounded word and length replay contracts.
