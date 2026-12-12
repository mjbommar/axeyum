# ADR-7440: WASM query export preserves native identities in canonical names

Status: Accepted
Date: 2026-12-12

## Context

Native user/internal symbols and functions have separate identity namespaces.
Distinct identities can carry identical name strings. Reusing those strings in
SMT-LIB declarations can collapse that distinction. A WASM export must carry
source mappings so external models can be interpreted against original inputs.

## Decision

Native canonical export uses disjoint identity-derived names: `axy.v` symbols,
`axy.f` functions, `axy.s` uninterpreted sorts and existing `axy.t` definitions.
Return reachable source identities and original/exported names in stable native
identity order. Use `(set-logic ALL)` instead of inferring a narrow logic solely
from declarations. The legacy source-name writer remains available.

Expose `query_json` operation `export_smtlib` for the complete original typed
query, including assertions and assumptions. Scopes remain provenance, as in the
existing query API. Preserve the canonical source digest, original planning
metadata and expected-digest validation. Symbol maps name all source variable
node aliases; function maps refer to the response's declaration/signature rows,
including generated completion declarations. This is serialization, without a
solver verdict, theorem or kernel admission.

Reuse source construction admission and the native export allowances. Bound
mapping work/storage and serialized response bytes independently. Count the
response through a fallible serializer sink before final String serialization;
reserve common query-envelope space. Exhaustion returns unknown without a
partial script or identity map; malformed fields or excessive ceilings are
input errors. Logical accounts do not guarantee hard heap/time limits.

## Validation and limits

Native tests distinguish identical source names across user/internal symbol and
function namespaces, reparse canonical output, and replay all sixteen Boolean
interpretations. Sort mapping tests include quoted source names and unused
arena declarations. WASM binding tests cover original roles/aliases/digests,
external model-name lookup, numeric/string sorts and each relevant limit.
Finite internal parser/evaluator tests do not establish interoperability with
all SMT implementations. ALL header support is an explicit consumer requirement.

The current typed input surface contains no quantifier/datatype builders; this
route does not certify arbitrary native writer scope semantics or placeholders.
Portable debug/release execution, isolated controls and final integration remain
required before completion of the overall WASM migration.
