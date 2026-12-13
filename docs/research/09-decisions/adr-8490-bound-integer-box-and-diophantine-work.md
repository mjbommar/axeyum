# ADR-8490: Apply the solver deadline to arithmetic prechecks

Status: proposed
Date: 2026-12-13

## Context

Three QF_LIA worker timeouts occur after parsing. Watchdog snapshots
place RC-09 and RC-11 in integer-box bound proving and RC-15 in
Diophantine elimination. The former had no deadline check in its
bound scans or propagation. The latter constructed dense provenance
even when the caller requested a verdict only.

## Decision

Pass the current absolute deadline into bounded-box proof discovery and
the integer row-reduction loop. Poll during bound extraction, propagation,
equality refinement, row construction and pivot scans. Discard an
interrupted bound proof and report timeout when its caller's deadline
has expired. A completed contradiction still follows the existing
verdict and certificate checks.

Keep row provenance only for the certificate-producing path. The
ordinary verdict still uses the same exact integer row arithmetic and
pivot order. Evidence production polls the caller's deadline and
retains certificate provenance for independent replay. Untimed public
entry points keep their existing signatures and use no wall-clock limit.

## Verification and scope

Expired-deadline controls decline a contradictory integer box and
decline both verdict and certificate production for a contradictory
integer equation. The untimed controls still prove their contradictions.
The existing independent certificate tests run alongside these controls.
The changes address bound discovery and row reduction. Enumeration and
individual large algebraic operations remain separate deadline work.
