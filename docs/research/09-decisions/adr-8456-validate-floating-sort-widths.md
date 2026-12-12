# ADR-8456: Validate floating-point widths before building terms

Status: accepted
Date: 2026-12-12

The typed IR accepted floating-point sort components through several
builders. Unchecked addition could panic in debug builds or wrap to an
apparently valid width in release builds. The IR now checks the two
component minima and the existing total bit-width cap through one
validation function. This applies to casts, declarations, function
signatures and array keys. Constant arrays validate their index keys
before interning the term.

The tests exercise malformed widths and valid minimum, standard and
maximum widths. The change does not alter bit order or floating-point
value semantics. Each solver route still enforces its own support
limits. See [the finite review](../../plan/notes/solver-review-a.md).

The raw nested-array interner remains structural and returns a stable
ID even for malformed components. It now records whether its component
keys are valid at insertion. Typed admission consults this result and
rejects an invalid or unregistered nested ID. Because child IDs are
already assigned, validation checks each component in constant time.
No walk of a shared nested sort is needed when declaring a symbol or
function. This is a bounds check on arena-local IDs. It cannot identify
a foreign ID with the same numeric slot.
