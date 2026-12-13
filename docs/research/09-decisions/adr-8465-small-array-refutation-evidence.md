# ADR-8465: Recheck small array refutations at the source

Status: accepted
Date: 2026-12-13

Index-summary: Recheck Boolean-array enumeration and last-write value conflicts from the original array query.

Small array queries can be decided by the ordinary solver while the
evidence producer declines wider array elimination. A two-value
Boolean index domain and an explicitly shared last-write index give
two separate source checks.

For a query over Boolean and `Array Bool Bool` values, enumerate each
Boolean scalar and both cells of each array symbol. Evaluate the
original assertions under each assignment. The checker requires at
least one false assertion for every assignment. Admit at most ten
assignment bits and 256 reachable terms. Functions and quantifiers
remain outside this enumeration.

For a positive equality of two stores at the same index, read both
sides at that index. Equal arrays imply equal reads, and both reads
return the respective last stored value. Record the original conjunct
and prove the resulting scalar equality unsatisfiable with the
existing bit-vector proof exporter. Replay confirms the equality is
an active positive conjunct, regenerates the forced equality and
checks the clausal proof against its encoding. The evidence records
the bit-blast trust step separately from the checked read-over-write
step.

These routes upgrade an existing UNSAT decision after the stronger
structural certificates have been tried. A timed request shares a
proof budget of up to 250 ms or a third of its remaining time.
