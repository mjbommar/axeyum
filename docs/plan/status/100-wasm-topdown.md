# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**WIP, 2026-12-11.** Full migration across all27 provider roles remains active.
Active: wasm-topdown-implementation-2026-12-11, base c9f5b690b.
Validation: wasm-fp-arithmetic-ops-2026-12-11; keep fixed until jobs finish.
Seven native FP arithmetic kinds/five rounding modes added with typed/BV input
validation, native constant canonicalization, native declines as unknown and
pre-expansion precision/node/depth reservations. ADR5440 records contracts.
71 FP/296 binding tests and all-target Clippy PASS; independent compiled
populations/source-hash audit PASS. Structural/replay/decline cases ran.
Arithmetic release29171 Node/29171 Chromium/430 UI and target Clippy PASS;
independent2449 product/27 runtime source, artifact/log/package audit PASS.
Strict false-assignment rejection ran. Debug build50598 running.
Rem/conversions/min-max remain next.
Native round-to-integral now reserves exponent as well as significand headroom
and declines unrepresentable signed exponent constants. Unchanged baseline69
FP tests/Clippy PASS; corrected five focused tests/Clippy PASS. Two isolated controls (baseline5, each mutant1 death) and independent exact
source/edit/log audit PASS. Initial edit failure retained, not validation.
Frozen b8bc construction-policy frame:292 native tests/all-target Clippy PASS;
independent compiled population/source-hash audit PASS. Focused depth-ceiling
control baseline1/mutant1 death, exact edit/log audit PASS. Release29117 Node/29117 Chromium/430 UI PASS; independent source/artifact/
log/package audit PASS and target Clippy PASS. Debug29117 Node/Chromium/
430 UI PASS; both-profile audit PASS, release package restored. Explicit bounded
construction policy preserves defaults; numeric/search limits independent.
Frozen3b28 FP builder frame:290 native tests/Clippy PASS, actual debug/release
WASM builds/target Clippy PASS. Each profile29096 Node/29096 Chromium/430 UI
PASS; independent2447 product/25 runtime source, artifact/log/package audits
PASS; release restored. Width-guard focused control/audit PASS. Finite small-
format cases are not universal soundness proofs or kernel admission.
Source functions and FP/RM variables/models use admitted owning-sort projection
and original replay. Constructed model roundtrips are projection evidence,
not search discovery. No push/deployment/full parity/coverage-percent claim.
Frozen aac:2011 full solver tests/workspace build PASS; kernel2654 PASS/
1 ignored (25322.17s). Old workspace driver73396 still live, now later crates.
Workspace/frontdoor/frontier/repaired ledger and final-source gates incomplete;
main aggregate failed ledger replay. Historical gates do not validate new code.
Next: arithmetic/controls/runtime; remaining sorts, rewrites/lifting, kernel/
CAS/consumers and final integration. [Evidence](../notes/wasm-topdown.md).
