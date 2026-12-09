# Lane: wasm-runtime — expand browser reasoning capabilities

<!-- plan-section: lane-status -->

**WASM runtime expansion (`WIP`, wasm-runtime, 2026-12-09; CON consumer work, user-directed).**
Broad pure-Rust solver/session/optimization, structured CAS and evidence routes
are exposed. Permutations landed b06a35bb0; direct checked CNF e26a5bcb2; bounded
polynomial normalization b975185f4. Full remaining scope/source audits in notes.

Current increment exposes all six native stats algorithms: mean, median, mode,
population/sample variance and population covariance. Exact Fraction input/output
uses shared decoding; native i128-demotable arithmetic declines stay distinct
from undefined statistics and admission. Wide mode/odd median and cancelling
even wide medians remain available. Configurable total values, raw decimal
component-width and nominal bit-volume admission precedes native conversion.
Enclosing byte/literal limits apply; no symbolic normalization is invoked.
No native source/dependency changes. Shared promotion-pool lifecycle remains open.

Host 88 and all-target clippy pass. Actual WASM debug/release builds/target
clippy pass; Node/Chromium 2963 each and UI 94 each in both profiles. Runtime
exhausts 121 small rational datasets with independent cross-moment, frequency-map
and median references, including unequal covariance means. Wide retention/
cancellation, overflow, undefined/invalid cases and exact/raised/padded-literal
admission are additional controls. Mutation baseline 4 passes; each of 3 guard
deletions kills exactly one test. Current release workspace excluding kernel:
5970 passed/0 failed/15 ignored; 25 binaries (21 nonempty/4 zero-library),
including CAS2161, solver2010 and WASM88.
Formatting, JS syntax, ADR index and links pass. Release web 13,972,017 bytes;
deterministic gzip 4,070,710 bytes; SHA256
8107852b699d65784f4b1cdec62917b21641defdc68b3e4d1e5b107449fbbd94.
Playground package byte-matches release; glue target/wasm-statistics-
{debug,release}-{node,web}; log prefix/var/tmp/axeyum-wasm-statistics-.

Normalization-frame kernel supervisor1410676 remains live: 59 valid batches,
1888/2655 authority names at last observation. One40G runtime reserved; do not
restart/overwrite it. Prefix/var/tmp/axeyum-wasm-kernel-normalization holds
driver, manifest, source hashes, logs and exit only when terminal. Native source
fingerprint251c6809f5cb6675234367a3a371b3466e71f08e642babdde70194a5e20f08fd.
Prior CRT2654/0 failed/1 ignored is PRE-NORMALIZATION historical evidence.

Next: audit kernel completion; expose first-class formal power series,
wide statistics and remaining useful groups/algebra/analytic APIs; bound native
rational/group/checker work, elimination/rendering/clones/persistent pools;
extend incremental CNF/assumptions. Scoped admission/linkage is not full coverage
or a total heap/CPU cap. [Review and measurements](../notes/wasm-runtime.md).
