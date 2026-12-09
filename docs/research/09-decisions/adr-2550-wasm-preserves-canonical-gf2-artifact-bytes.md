# ADR-2550: WASM preserves canonical GF(2) artifact bytes

Status: accepted
Date: 2026-12-08

## Decision

Extend the structured gf2 domain with encode_half_degree_artifact and
check_half_degree_artifact, reusing native gf2_artifact encode/decode and its
unchanged format/version/statement. The artifact asserts monic irreducibility
and the bounded half-degree shape for one explicit polynomial. A general Rabin
receipt alone does not establish that shape. Preserve the native fixed-width
16-digit lowercase hexadecimal coefficient words, field order, whitespace,
UTF-8 labels and final newline.

Encoding takes the separately supplied exponent-polynomial question, complete
Rabin receipt, id and producer labels. Bind the receipt polynomial to the
question before invoking native shape and dual-arithmetic checks. Checking takes
the original canonical JSON as a string; never deserialize it into a generic
Value and re-serialize it as a substitute input. The native parser's exact-byte
canonical comparison remains authoritative.

Return actual statement, degree, tail bound, polynomial, metadata, UTF-8 byte
count and SHA-256 of the exact artifact bytes. Producer/id labels are untrusted
provenance, and CAS identity checking does not imply kernel admission. Optional
include_certificate on checking projects the complete packed receipt into the
existing general exponent format, under its ordinary output admission budget.
Metadata-only checking avoids that projection cost.

## Limits and failures

Carry the existing GF(2) packed/dense arithmetic limits plus native artifact
byte and label bounds: defaults32MiB,256 id bytes,256 producer bytes. Typed byte
and algebraic resource errors decline as unknown. Native JSON/format rejection
is invalid as an artifact under the selected profile; it is not a mathematical
reducibility claim. This includes label and packed-word admission encoded by the
native Format error. Do not invent finer error categories from message strings.

Limits apply per native context/pass. Native canonical decoding validates both
arithmetic representations during conversion and again during canonical
rendering. Byte admission before parsing does not make encoding or all JSON
allocation a hard heap/time cap; output admission can decline after serialization.
The wrapper preserves the existing wasm32-addressable degree guard.

## Validation

Compare every encoded byte with independent JavaScript exponent-to-hex conversion
and ordered JSON rendering, including a multibyte label. Pin one SHA-256 with
Node's independent crypto implementation. Round-trip canonical input back into
both artifact and general receipt checkers. Reject minification, missing newline,
wrong shape/statement/degree/tail, malformed words, changed identities, incomplete
obligations and producer proof flags. Include zero/constant candidates, exact
byte-budget positive controls and both arithmetic budget declines. Delete only
the encoding question guard in a snapshot; exactly its dedicated test must die.
Execute the shared population in real debug/release Node and Chromium.
