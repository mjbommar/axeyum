# Lane: wasm-root-machine-domain — enforce reusable machine-root input scope

<!-- plan-section: lane-status -->

**Native root domain (`WIP`, wasm-root-machine-domain, 2026-12-10).**
Isolated child of root-wire5be9d8446; original runtime/control sources unchanged.
Written typed WideInput refusal for promoted coefficient/scalar inputs and
root-only normalization constant screening before arithmetic. Public standalone
normalizer unchanged. Eight native focused tests written (one new ordinary
scalar/refusal case); native all-target release compilation/Clippy PASS,
CAS/host compile/Clippy and36harness tests PASS. Native focused8/0/0
independently audited/retained93bae389. Fullhost164/0/0 and
fullCAS2227/0/11 independently audited/retained PASS. Four of five guard
deletions independently verified baseline1/killed1; output guard running.
Parenta819 passed5focused/164host/fullCAS2226/0/11; those results do not cover
this source. ADR4000 records native vs decoder boundaries.
Target/broad/kernel waiters retired before build as superseded by component
normalization20088479f; no runtime outcome inferred. Native guards continue.
Next: finish remaining parent control; latest child actualWASM/broad/kernel and
merged source validation. [Notes](../notes/wasm-root-machine-domain.md).
