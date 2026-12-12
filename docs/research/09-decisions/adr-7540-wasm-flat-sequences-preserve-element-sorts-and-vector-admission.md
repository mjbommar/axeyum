# ADR-7540: WASM flat sequences preserve element sorts and vector admission

Status: Accepted
Date: 2026-12-12

## Context

Native IR supports empty, unit, concat and length over scalar sequence elements.
The WASM typed route exposed these only through the String alias, Seq(BV18).
Generic BV18 values can exceed the string wire alphabet, so native sort equality
alone cannot choose their output encoding.

## Decision

Expose sequence_empty, sequence_unit, sequence_concat and sequence_length in
ir_json and source-owned queries. Empty sequences declare a scalar element sort;
unit elements reference earlier scalar nodes. Reuse the native IR builders and
admitted evaluator, including the shared memo and cumulative numeric budget.
Reject nested elements and mismatched native sorts.

Generic sequence results carry their owning element sort and scalar element
values. Track generic wire encoding in construction shapes, including through
ITE. Preserve existing string encodings even when an empty generic BV18 sequence
interns to the same native term. Generic concat/length also consume string
sequences; string-specific operations require string wire operands.

Bound materialized length at 4096. Admit vector retention with nominal 128-byte
slots plus element precision, in addition to structural nodes/depth and work.
This is a logical reservation; native admitted numeric evaluation independently
bounds actual element copies and precision. Exhaustion remains unknown.

## Validation and remaining work

Test all six scalar element sorts, wide integers/rationals, exact BV18 values,
order/length, native interning aliases and ITE encoding, storage/length refusal,
malformed nesting/sorts, scalar-binding replay and complete-source export.
Require native positive tests, isolated reservation controls and portable checks.
This increment adds construction and evaluation; free generic sequence variables,
compound model literals and broader solver routes remain subsequent work.
No theorem or kernel admission follows from a constructed/evaluated sequence.
