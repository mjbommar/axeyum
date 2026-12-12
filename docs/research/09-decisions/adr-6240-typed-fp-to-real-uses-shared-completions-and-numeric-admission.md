# ADR-6240: Typed FP-to-Real uses shared completions and numeric admission

Status: accepted
Date: 2026-12-12

## Context

The normalized native FP-to-Real producer supports exact finite conversion within
its checked numeric range and an explicit Real completion on NaN/infinity.
Typed exposure must preserve congruence, model projection and numeric declines.

## Decision

Expose `fp_to_real` with `arg` and source `exp`/`sig`. Accept matching raw BV or
native Float input. Try native exact constant conversion before the symbolic
producer. Retain native unsupported-format and checked-arithmetic declines as
unknown; an out-of-range finite calculation must not use an exceptional result.

Generalize automatic completion registration to Real-valued functions. One
internal Float-to-Real function per source format is discovered through the
existing function_signatures contract. Canonical FP arguments preserve NaN
identity. Named/index model import, native signatures, sorted registration,
projection and original-source digest replay follow ADR-6040.

Reserve255 bits of logical checked Real component precision and conservative
linear node/depth bounds for dyadic normalization. Treat the bridge as deferred
numeric work during assigned-source accounting, propagating deferral through
consumers. Imported completion values and actual replay arithmetic use the
existing cumulative numeric budget; their size is not inferred from FP width.
Construction accounts are logical, not hard memory/time guarantees.

Finite ground values that fold need no completion interpretation. Otherwise the
strict evaluator may require the declared interpretation even if a particular
result is finite. Missing models or unsupported numeric work remain unknown.
This adds no kernel admission or universal IEEE coverage claim.

## Validation obligations

Check structural bounds, finite signs/zeros/reduced powers, dense FP128 rational
values, shared NaN table entries, missing interpretations, finite numeric refusal,
and mixed Real/BV completion model projection and original digest replay.
Actual WASM and isolated controls remain separate gates. Constructed model
round trips do not establish solver search discovery.
