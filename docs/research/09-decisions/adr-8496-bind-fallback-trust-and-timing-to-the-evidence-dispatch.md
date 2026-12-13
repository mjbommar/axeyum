# ADR-8496: Bind fallback trust and timing to the evidence dispatch

Status: proposed
Date: 2026-12-13

## Context

The optional proof search can run nested solves after a dispatch has
already decided UNSAT. Those solves use the same thread-local native
refutation channel. Reading that channel after the optional probes can
lose an artifact, or read one from a later solve.

Evidence worker records also reported solver unknowns without their
structured reason, and bundled fresh and changed-source replay into
the residual worker elapsed time.

## Decision

Take the dispatch artifact immediately after the dispatch returns.
Keep the existing ambiguity guard and check its grade only if the
report takes the bare UNSAT fallback. The grade applies to the
captured native artifact. The report still has no source certificate.
A theory-dependent step remains uncertified without checking its Boolean
stream again. A propositional step can earn a checked grade only if
the original deadline permits replay. The DL preprobe uses the remaining
report budget and shares the original deadline for grading.

Record report producer provenance, the registered unknown kind and
detail, and the fresh and changed-source replay times. Preserve the
worker exit category independently. Reject inconsistent diagnostic
fields and check the revision, executable and source archive digests
at the end of the evidence sweep. These diagnostics supply no routing
or preference labels by themselves.
