# ADR-8445: Require command validation on word-only recovery

Status: accepted
Date: 2026-12-12

## Context

The bounded SMT-LIB parser can stop before seeing the end of a script.
Its unsupported-command and term errors can also initiate word-only
recovery. A word builder recognizes only the assertions and declarations
it needs. Treating that success as command validation allowed a script
containing an unknown command to return either SAT or UNSAT. With a
non-byte string literal an extra malformed assertion could disappear.

## Decision

Before returning any recovered script, require an explicit disposition
for every top-level command, including commands following the active
check. Validate assertion and exit arities. Keep metadata and output
requests in order. Validate the container for requested values and the
option and information keys. Reject unsupported commands, including
optimization objectives that this representation cannot retain. Require
an atomic logic name on both parser paths.

Accept only nullary declarations recognized by the source builders for
`String`, `Int`, `Bool` and `RegLan`. Reject duplicate names. Because
the builders intern declarations across the whole active query, check
references against later declarations before admitting the result. The
reverse scan conservatively refuses ambiguous local shadowing. It walks
terms iteratively and only when there is a later declaration.

## Alternatives

Restricting recovery to literal width errors loses supported regex
membership and alias problems. Trusting the bounded parser to validate
the suffix fails whenever it stops at an earlier unsupported term.
Solving a partial command stream gives no assurance about the submitted
script.

## Consequences

Admission on the fallback path becomes stricter. A command that the
ordinary path can represent may still be outside the fallback fragment.
Malformed commands cannot produce positive telemetry through this path.
Valid output requests that need a packed view retain an explicit
unsupported response. This check does not implement a full term type
checker or change the batch parser's treatment of exit.
