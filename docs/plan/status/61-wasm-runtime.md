# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM expansion (`WIP`, wasm-runtime, 2026-12-09; user-directed).**
Exact source/binary frames and failure history: [notes](../notes/wasm-runtime.md).
Broad objective active; no completion or measured speedup claim.

Primary integrated abelianness/table/coset12c12f365, sourcefec9692c. Native117,
CAS2219/0/11, host159, Clippy and13 controls PASS. Both wasm32 profiles:
Node7433/Chromium7433/UI180 PASS. Workspace25 6104/0/15, fullsolver2010/0/0,
kernel2654/0/1 of2655, minimum all-target26 libraries PASS, exact audits.
Primary pkg replay PASS. Hygiene PASS after census fix (25 tests, kills1);
optional checks unavailable. Main aggregate v4 failed at Spivak table boundary; fix passes checker/9 tests.

Center isolated: native8/CAS2227/0/11/host162, Clippy and9 controls PASS.
Both wasm32/Node7479/Chromium7479/UI189, workspace6115/0/15, fullsolver2010/0/0,
minimum all-target PASS. Kernel2654/0/1 of2655 PASS on e4d2902f, exact83-batch audit.

Conjugacy isolated: native12/host4, fullCAS2234/0/11 over2245, host166, both
Clippy and7 controls PASS. Both wasm32/Node7544/Chromium7544/UI198 PASS on
5b55c144. Workspace25 6126/0/15, fullsolver2010/0/0, minimum26libs/952units
PASS. Kernel2654/0/1 of2655 PASS on f73ed0ac, exact83-batch audit.
Broad2790650/47798 terminal0; not integrated.

Derived isolated: native4/host3 exact26807412, both Clippy, five controls,
fullCAS2238/0/11 over2249 and host169/0/0 on92a20bf9 PASS. Historical Clippy
comparison-chain failure fixed; first Node failed stale catalog, JS fixed
without changing Rust. Target v3 2857982/20975 BOTH profiles build/Clippy/
Node7597/Chromium7597/UI207 PASS, independent audit6363570f. Release15861674/
gzip4560318; isolated pkg matches, primary pkg unchanged. Broad v2
2858249/41539 workspace25 6133/0/15 PASS, exactd05882ea. Fullsolver
2010/0/0 PASS, exactd05882ea; minimum26libs/952units PASS on6363570f.

Aggregate v4 terminal1: HTML comment split existing Spivak rows28–30 from
table. Comment moved below table; checker/9 existing tests PASS. Later recipes
unexecuted. Derived kernel v1 prerequisite exit1, zero tests; compiled969af7c6/
dc293c7b and2655-name authority retained. Aggregate v5 2913657/92005 executing.
Kernel v2 2913687/98939 revalidated/reuses artifact, waits aggregate0; auditor89651. Links independently PASS; no integration.

Next: finish gates/integrate and continue
[exposure review](../../research/11-design-review/2026-12-09-wasm-capability-exposure-review.md).
71 native modules/53 outer labels inventoried;11 nested catalogs/125 qualified
labels initially traced; all12 function exports and1 class catalogued.
These are initial traces, not transitive coverage or comprehensive resource
admission. Root/polynomial obligations recorded; structural group producer/replay paths
and cumulative admission boundaries traced, including legacy composites.
