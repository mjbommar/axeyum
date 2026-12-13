# ADR-8476: Check self-updates by sequence read congruence

Status: accepted
Date: 2026-12-13

Index-summary: Replay sequence self-update contradictions over declared opaque element sorts.

The [cvc5 sequence theory reference](https://cvc5.github.io/docs/cvc5-1.4.2/theories/sequences.html)
specifies that an out-of-bounds update leaves its input unchanged.
An in-bounds singleton update with the value just read at that index
also leaves the sequence unchanged. Thus if a query equates a second
sequence to that update, reads at the same index on the two sequences
must agree. This congruence covers out-of-bounds reads because
`seq.nth` is a function of its sequence and index.

Extend the typed source rewrite context with declared nullary opaque
sorts, their sequence sorts, and typed singleton construction, access,
and update. The witness cites the self-update equality and the
disequality of two reads. Replay checks that the update reads and writes
the same index of the same sequence, and that the final reads share
their own index and refer to the equated words. It uses no finite-domain
or encoding assumption.

The packed-declaration fallback uses the checked contradiction and
keeps the original session commands. Changed update or read indices,
mismatched element sorts, and multi-check scripts do not qualify for
this witness.

The textual Alethe API reports no proof for a source-only refutation.
It uses the unmodified existing output for queries with a packed
assertion view. The evidence API carries the independently replayable
source witness.
