# ADR-8492: Budget integer polynomial identity refutation

Status: proposed
Date: 2026-12-13

## Context

RC-09 still hit the watchdog after bound proving returned a timeout.
The worker stack showed integer algebraic refutation adding polynomials
during its search for opposite inequalities. That fallback ran even
after ordinary dispatch spent the entire deadline. It also scanned
pairs before checking for a disequality target.

## Decision

Give both plain and attributed fallback paths the existing deadline.
Poll during collection, pair search and substitutions. Decline before
the pair search when there is no disequality to refute.

Preserve the nonlinear identity fixture that otherwise loses its turn
to ordinary search. For timed, unquantified queries containing an
integer product, try the existing exact refuter before the main
nonlinear ladder with a tenth of the remaining time capped at 50 ms.
The early pass can only add an exact refutation. The ordinary
untimed order and the late fallback remain in place.

## Evidence and scope

RC-09 reproduced the post-timeout stall in three repeats on the
previous release. The guarded fallback still refutes the original
nonlinear identity with the early probe, and satisfiable controls
remain unrefuted. The full release rerun is needed to measure route
changes and confirm the RC-09 watchdog exit is gone.
