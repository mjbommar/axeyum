# ADR-8497: Share evidence deadlines in two pre-solve probes

Status: proposed
Date: 2026-12-13

## Context

Evidence telemetry found two reports exhausting the budget before
automatic solve while overrunning it by several seconds. Stack samples
locate repeated symbol walks in the local BV/UF certificate and
nested search in the closed-universal counterexample producer.

## Decision

Collect each pure local premise's symbol set once. Keep its position
and admit the same ordered premises for each pair. Exclude empty
sets and sets with more than two symbols as before. Check the evidence
deadline across the certificate's pair, enumeration and congruence
work. The untimed certificate checker continues to replay the same
evidence.

Use the original report deadline for the closed-universal probe and
recalculate the remaining timeout before each negated-body solve.
Keep the original-IR evaluator check on every returned witness.
