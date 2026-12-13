# ADR-8502: Read session options at the command point

Status: proposed
Date: 2026-12-13

## Context

The standalone option accessor reads the script's final option map.
A full session needs the effective value when it reaches each
get-option command, including any limit imposed by its caller.

## Decision

Record get-option in the source command stream and return a typed
option response in full sessions for the seven implemented keys.
Boolean flags report active state. Timeout reports the effective limit
in milliseconds, with zero representing an unset limit when neither
the script nor the caller supplies one. Model preference reports the
effective policy. Unknown keys retain the unsupported response.
Verdict-only sessions emit check results. The standalone option accessor
continues to read the final option map.
