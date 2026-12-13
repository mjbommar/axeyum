# ADR-8479: Replay retained length-route models at source

Status: accepted
Date: 2026-12-13

Index-summary: Recheck longer string models against their original length and integer expressions.

The length-to-LIA route constructs concrete sequence and integer
assignments and checks them against a typed sequence representation.
Some assignments exceed the packed model's length bound. Carry the
concrete assignment into diagnostic replay and evaluate the original
SMT-LIB expressions through the source evaluator.

The source replay requires the length representation and the retained
source query from the same script. It reads every string and integer
binding from the returned model, validates the string encoding, and
checks the full source conjunction. The bounded diagnostic reports
unavailable for missing bindings, unsupported expressions, or
oversized values. The packed replay contract applies
for packed models.

Rust callers can explicitly request the length replay. Python retains
the same solve and model for its replay operation. The paired diagnostic
records the source result and its duration separately from flat replay.

A length-route evidence report can also retain its source subject
and the source-to-model symbol mapping. The certificate lives in
the model's optional SAT certificate storage. The text evidence
checker binds the certificate to the supplied script by original
assertions and declarations, then re-decodes the returned model
and evaluates the bound source. An arena-only evidence check
reports that the source subject is unavailable.
