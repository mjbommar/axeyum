# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM expansion (`WIP`, wasm-runtime, 2026-12-09; user-directed).**
Exact source/binary frames and failure history: [notes](../notes/wasm-runtime.md).
Broad objective active; no completion or measured speedup claim.

Primary abelianness/table/coset12c12f365 sourcefec9692c: native117,
CAS2219/0/11, host159, Clippy/13 controls PASS. Both wasm32 profiles:
Node7433/Chromium7433/UI180 PASS. Workspace25 6104/0/15, solver2010/0/0,
kernel2654/0/1 of2655, minimum all-target PASS. Primary pkg replay PASS.
Census fix14878710c passes25 tests/one killed control; optional checks absent.

Center isolated: native8/CAS2227/0/11/host162, Clippy/9 controls PASS.
Both wasm32/Node7479/Chromium7479/UI189, workspace6115/0/15, solver2010/0/0,
minimum all-target PASS. Kernel2654/0/1 PASS on e4d2902f, exact83 batches.
Conjugacy isolated: native12/fullCAS2234/0/11/host166, Clippy/7 controls PASS.
Both wasm32/Node7544/Chromium7544/UI198 on5b55c144, workspace6126/0/15,
solver2010/0/0, minimum all-target PASS; kernel2654/0/1 PASS onf73ed0ac.
Derived isolated: native4/host3 exact26807412, Clippy/5 controls PASS.
CAS2238/0/11 and host169/0/0 PASS on92a20bf9. Both wasm32 profiles build/
Clippy/Node7597/Chromium7597/UI207 PASS on6363570f. Workspace6133/0/15,
solver2010/0/0 on d05882ea and minimum all-target PASS. Failure history kept.
Isolated release15861674/gzip4560318 matches pkg; primary pkg unchanged.

Aggregate v4 Spivak boundary fixed9ad215f24 (checker/9 tests PASS).
V5 registry fixed2dd7b1143 (checker/27 tests PASS, prior rows preserved).
V6 terminal1 at arithmetic boundary: two direct-number-crate imports. Changed
only references to arith reexports4ba820dea; boundary/7 tests PASS, Rust36431
compiling. V7 2954293/27464 running; kernel v4 2954348/40420 waits0, auditor77506.
Primary Rust frame changed in two files; prior results remain historical.
Kernel v3 prerequisite1, zero tests; reusable969af7c6/dc293c7b,2655 names.
Normality isolated115504a93: admitted native normality/quotient producer/replay,
four genuine/resource/predicate tests compiling90646. WASM codec/gates pending.

Next: finish gates/integrate and continue
[exposure review](../../research/11-design-review/2026-12-09-wasm-capability-exposure-review.md).
71 native modules/53 outer labels;11 nested catalogs/125 qualified labels
initially traced, all12 function exports/one class catalogued. Not transitive
coverage or comprehensive admission. Polynomial/root and structural group
producer/replay resource obligations recorded. No integration yet.
