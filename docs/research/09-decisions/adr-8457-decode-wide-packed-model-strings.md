# ADR-8457: Decode wide packed string model values

Status: accepted
Date: 2026-12-12

The bounded string encoding supports layouts wider than 128 bits.
A release session with a 32-byte literal returned a bit-vector literal
inside a definition whose declared sort was String. Python likewise
had only a narrow-value decoder.

Decode narrow and wide declared string values using the same packed
layout and length and padding checks. Model and direct symbol value
queries use the declaration's identity to select decoding. Genuine
bit-vectors, including equal-width ones, retain their bit-vector
representation. The SMT-LIB renderer declines any invalid packing
instead of printing it under a String type.

The new tests cover wide length and padding, historical models across a
scope transition, and a Python model with a replayed source witness.
Unicode source-only sessions still need separate support. See
[Lane B evidence](../../plan/notes/solver-review-b.md).
