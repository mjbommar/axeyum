# ADR-8452: Expose the checked fallback membership witness

Status: accepted
Date: 2026-12-12

## Context

Of 47 pinned SAT observations without Python replay, 31 had complete
Boolean constraints and a word for the sole declared string. None had
a packed declaration registry. Rechecking the Boolean variables without
checking what the membership atoms mean would accept arbitrary proxies.
Displaying an empty dictionary would hide the word used in replay.

## Decision

For the source-only route retain the ordered source name and internal
word symbol for each declaration when the active query contains only
declared strings and signed regular-language memberships on variables.
Use the existing single-check prefix and declaration-order checks. Require
a nonempty set of membership atoms, a represented term per conjunct and
no opaque terms. Reject partial projections and more than 32 names.

Require all projected symbols to have actual sequence values in the SAT
model. Keep the existing alphabet, width, length, expression and work
limits. Recompute membership values from the assigned words and check
the Boolean constraints. The Python binding displays these exact values
and retains the same solved query for repeat checks. A mismatch remains
visible as false. An incomplete check remains unavailable.

## Alternatives and limits

Substituting defaults would make an unassigned word look checked.
Re-solving could supply a witness for another run. Building a new
search side channel would change the set of decisions, so the added
table is replay-only. The matcher and translation are shared with the
producer. Count this as consistency evidence. Independent source
validation, proof status and human preference require separate fields.
Unicode equality without membership still declines this route.
