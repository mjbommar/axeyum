# ADR-8494: Bound LRA certificate refinement and decline unsupported quantifier probes

Status: proposed
Date: 2026-12-13

## Context

The pinned proof audit found a QF_RDL input that reached its watchdog
after entering LRA certificate refinement. Each Boolean solve received
the original timeout. Theory checks, core derivation and the producer's
refutation self-check could continue without a deadline.

A quantified BV input reached UNSAT through ordinary auto solve.
A backtrace from the evidence path located the unsupported residual
existential in the optional e-matching certificate pass.

## Decision

Carry the absolute report deadline into LRA certificate production.
Share it across Boolean refinement, theory checks, core derivation and
the producer's self-check. Check the clock
between theory lemmas and periodically during Boolean enumeration.
Timeout during self-check yields an interrupted result. Independent
verification keeps its existing complete replay behavior.

When the optional e-matching proof search reports unsupported input,
leave the proof slot empty and continue the existing evidence fallback.
Other errors retain their diagnostic meaning. This supplies no
certificate credit for the ordinary solver's verdict.
