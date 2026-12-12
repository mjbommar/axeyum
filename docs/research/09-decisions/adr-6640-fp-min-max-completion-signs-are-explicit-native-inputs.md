# ADR-6640: FP min/max completion signs are explicit native inputs

Status: Accepted
Date: 2026-12-12

## Context

Native min/max preserves SMT-LIB's unspecified choice of signed zero for
opposite-signed-zero operands. Its existing implementation uses two internal
one-bit symbols per format and operator, distinguished by argument order.
Typed browser model import currently supports source variables and discovered
completion functions, rather than arbitrary native internal symbols.

## Decision

Add native min/max constructors accepting two explicit one-bit completion terms:
one for (+0,-0), one for (-0,+0). Share the existing ordering, exceptional-case
and packing implementation. Validate both completion sorts even if an operand
statically excludes the unspecified case. Existing constructors keep their
internal-symbol behavior. A consumer must reuse the two choices across all
applications of the same format and operator to preserve functional consistency.

The typed binding will generate two nullary internal BV1 completion functions
per format and operator. Sorted, deduplicated discovery, supplied interpretations,
model projection and original-source replay use the existing completion registry.
Source declarations cannot shadow generated completion names. Min and max, and
the two ordered zero pairs, remain independent choices. Source variables cannot
collide with internal function declarations.

## Obligations

Test both zero-pair orders, repeated applications, operator independence, NaNs,
infinities, ordinary ordering, bad completion sorts and model replay. Admit the
circuit and signatures before construction. Native finite tests and typed model
replay are distinct evidence; neither establishes universal correctness or a
kernel proof. Portable runtime verification remains required before claiming
browser functionality. This records the intended contract, not completed work.
