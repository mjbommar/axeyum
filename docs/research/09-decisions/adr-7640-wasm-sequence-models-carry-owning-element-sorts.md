# ADR-7640: WASM sequence models carry their owning element sorts

- Status: Proposed
- Date: 2026-12-12
- Depends on: ADR-7540

## Context

At the ADR-7540 constructor checkpoint, flat sequence construction is exposed
for six scalar element sorts; generic variables and compound literals are
missing. Native
String aliases Seq(BV18), so native sort identity alone cannot recover the
source's intended wire representation. The current model projection treats
native sequences as strings; this is sufficient for the existing string
variable adapter but cannot serve arbitrary generic sequence variables.

This is an adapter boundary review, not evidence of a solver defect. No new
variable or model API is implemented by this decision record.

## Proposed contract

Add a typed generic sequence variable and an exact literal with an explicit
scalar element sort. Reuse the six admitted scalar sorts and their exact value
codecs. Reject nested sequences and mismatched scalar elements before native
construction. Preserve full BV18 patterns in generic values. Retain legacy
string code-point validation when the source variable uses the string adapter.

Assignment imports must construct native sequences through the arena's native
empty/unit/concat builders, preserving element sorts even for empty values.
Use balanced concatenation so literal depth grows logarithmically. FP and
rounding-mode payloads require interpretation at their declared native sorts;
a raw bit-vector payload is not a substitute for the owning element sort.

Source names, sorts and native aliases must retain existing identity rules.
An alias binding must agree with the actual native symbol sort. Model projection
must use the source variable's wire classification as well as its native sort.
A projected generic assignment must round-trip through explicit assignment
replay against the complete original query before a SAT model is returned.
Unsupported model values decline explicitly; no partial successful model.
Function signatures remain scalar until separately extended and verified.

## Resource admission

Before construction, admit literal length, each scalar precision, expanded
native nodes, balanced depth, cumulative retained vector slots and numeric
payloads, and construction work. Count every element and helper node; a single
compound JSON entry must not bypass the term-and-binding node limit. Preserve
shared rational-pool admission for wide Real conversions.

Projection must admit every retained element slot, scalar component and exact
formatting cost before copying or converting. Preserve cumulative model and
result-byte ceilings. Native admitted evaluation and original replay remain the
semantic authority. Logical estimates do not claim process heap or wall-clock
bounds. Open symbolic shapes are not assertions that variable lengths are zero;
assignment-dependent shapes must be recomputed or deferred under native budgets.

## Required evidence before acceptance

- Empty and nonempty values for all six scalar element sorts.
- Distinct String/generic BV18 encodings over native aliases, including values
  outside the string alphabet, with exact replayable model values.
- Ordering-sensitive concatenation, length and equality; discriminating valid
  and invalid assignments, including wrong element sorts and nested values.
- Expanded-node, slot-retention, precision, output and cumulative admission
  controls; isolated guard removal must kill the corresponding regression.
- Native binding tests and Clippy, Rust 1.88 target checking, actual debug/release
  Node and Chromium cases, and source/artifact/count audits.

Passing selected examples establishes those finite cases. It does not establish
complete native sequence support, solver completeness or kernel admission.

## Implementation checkpoint

The adapter and owning-sort replay repair are implemented on the sequence-models
lane. Two native pre-fix regressions separately demonstrated empty-sequence
rejection and mixed-element acceptance. After repair,157 IR library tests and
344 binding tests pass. Exact capability populations include the new sequence
kind. Rust1.88 WASM target checking and IR/WASM all-target Clippy also pass. Native
controls and portable extension gates remain required;the
decision remains Proposed. See the lane notes for source-scoped evidence.
