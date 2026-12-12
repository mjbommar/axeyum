# ADR-8443: Keep Python replay tied to the original SAT assignment

Status: accepted
Date: 2026-12-12

## Context

Python previously tried another solve of the packed assertions when a
source route returned SAT without a flat pair. The replacement assignment
could differ from the one that justified the verdict. Restricting replay
to [small source formulas](adr-8442-source-word-replay.md) alone lost
62 previously available replays on the two pinned string lists.

## Decision

Keep a flat pair when present. Otherwise use the first run's named words
and active source expressions when supported. A checked rejection in
either representation is final. If source evaluation is unavailable,
allow the prepared Boolean word skeleton on a single query with a
nonempty skeleton, no opaque terms and no word-only parse fallback.
Require bindings for every referenced symbol. Evaluate the assertions
and compare each membership proxy to the regex evaluated on its operand.
A Boolean evaluation alone can accept a stale proxy after the string
changes. Preserve missing evidence separately from false.

Limit each word to 128 valid SMT-LIB code points. Bound the aggregate
regex traversal to 4096 nodes, depth to 64 and explicit repeat counts
to 64. Charge each visited node the squared number of positions in its
operand, with a combined allowance of one million. These are admission
limits for replay. They do not promise a wall time or memory bound.

## Alternatives

Re-solving consumes another search budget and checks a potentially
different assignment. Trusting a cached success prevents detecting a
mismatch on replay. Extending the small evaluator to all Boolean syntax
would duplicate a translation already retained by the parser.

## Consequences

The Python outcome owns the original state and rechecks it on demand.
Skeleton replay retains the parsed script and checks availability once
during construction. It shares the parser and regex matcher with search.
Unused declarations can lack values. Callers should expect a partial
model and potentially different values than earlier releases. Neither
this consistency check nor a changed model supplies a human preference.
