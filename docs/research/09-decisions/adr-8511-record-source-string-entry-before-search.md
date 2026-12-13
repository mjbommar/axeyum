# ADR-8511: Record source-string entry before search

Status: proposed
Date: 2026-12-13

## Context

A watchdog can stop the first source-string attempt before it records
its outcome. In the route-selected QF_SLIA evaluation, eleven baseline
traces ended without that outcome. The previous boundary was parse,
so the open time could not be assigned to the source-string attempt.

## Decision

Record an opt-in `fd:source-string-entry` probe immediately before the
source-first ladder. The existing `fd:source-string` event still
carries a completed result and its elapsed time. A partial trail can
now show source-route entry and distinguish it from completion.
