# Lane: solver-evidence — proof replay, quantifiers and telemetry

<!-- plan-section: lane-status -->

**Solver review C (`WIP`, solver-evidence, 2026-12-12).** The [evidence review](../notes/solver-review-c.md) verifies 73/88 previously unchecked UNSAT paths with timed production and two more offline. Eight lack a faithful subject, one array remains bare and four induction claims have only residual checks. Keep export, replay and kernel admission separate. All 18 quantified labels occurred across regression and focused runs. The combined run still has unstable bug615, 55 errors and an untimed BV module timeout.

<!-- plan-section: landed-changes -->
| 2026-12-12 | External Lean memory comparison | Check 78 representative modules and measure acceptance and axiom footprint of a diagnostic positive-instance variant. |
| 2026-12-12 | Computational BV export | Emit the measured Lean layout and finite checker budget. Verify exact NUM878 and ari118 exports from both entry points. |
| 2026-12-12 | External Lean phase audit | Isolate source declaration costs, verify two reformatted corpus proofs, and gate 14 native quantitative reconstruction tests. |
| 2026-12-12 | External Lean validation | Check 16 committed fixture modules and one of five corpus exports on the pinned Lean. Record four external deadlines and a mutation control. |
| 2026-12-12 | Frontier accounting | Unify typed and text sweep stopping rules and verify later on-budget LIA decisions. |
| 2026-12-12 | Frontier worker isolation | Kill and reap overdue solves before continuing the curve, with a process-level regression gate. |
| 2026-12-12 | Release Lean export stress | Execute all three ignored quantified replay reconstruction tests in release and retain raw results. |
| 2026-12-12 | Quantified certificate gate | Execute 74 evidence tests and add twelve native suites with 65 tests to pre-push. |
| 2026-12-12 | Frontier telemetry | Separate late verdicts from on-budget decisions, surface worker panics and compare calibrated sweeps. |
| 2026-12-12 | Active-query evidence gate | Fix a local-reset fixture and gate dispatch, quantified UF, regex and source evidence controls. |
| 2026-12-12 | Cross-lane regression gate | Run and gate 33 incremental solving, statistics, proof export and grading tests. Record the single-maintainer integration and publication protocol. |
| 2026-12-12 | Solver gate execution | Run five previously uncovered suites, repair global reset fixtures, and share attribution corpus observations. |
| 2026-12-12 | Solver suite gate coverage | Count executable hook targets and add the full-feature SMT-LIB session suite to the nonempty gate. |
| 2026-12-12 | Cargo build surfaces | Record 923 targets, five standalone manifests and five resolved dependency profiles. |
| 2026-12-12 | Evidence retry coverage | Verify all 88 report subjects after sharing the deadline, with identical proof coverage. |
| 2026-12-12 | Release retry comparison | Verify matched induction outcomes and measure deadline reuse at 250, 1,000 and 3,000 ms. |
| 2026-12-12 | Quantified evidence retry budget | Use the original evidence deadline and confirm an expired retry cannot extend the arena. |
| 2026-12-12 | Evidence budget comparison | Rerun five production overruns at three solver settings and separate direct verdict latency from evidence production. |
| 2026-12-12 | Report worker timing | Reconcile classifier, production, checking and residual wall time across all 88 integrated proof report workers. |
| 2026-12-12 | Cold proof classification | Attribute LRA report outliers using reversed process order and validate the reconstructed proof terms. |
| 2026-12-12 | Integrated proof replay | Recheck all 88 report subjects and 33 clausal controls on the integrated release, with raw timings and per-family counts. |
| 2026-12-12 | Integrated release evidence | Compare 221 ABBA blocks against the previous archive and verify all 221 peak RSS repeats. |
| 2026-12-12 | Directional diagnostic comparison | Report consistent endpoint decision gains and losses without promoting telemetry to preferences. |

| 2026-12-12 | `f5af35925`, `32bfcbae0`, `207c4f73e`, `e1b02b30c` | Reject foreign array indices and stabilize DL, LIA and LRA replay on fresh arenas. |
| 2026-12-12 | `64e5bb3ea`, `0c092ef21`, `a7082e65e` | Bound expanded multiplier folds and timed BV proof work, then repeat the 88-source sweep under process limits. |
| 2026-12-12 | `ee75bd092`, `c5b683572`, `dd7c98191` | Reconcile the finite review suite and guard lowered multipliers before building projected proof terms. |
| 2026-12-12 | `bd221d038`, `592bc8ba5` | Check arithmetic universals on original assignments and combine the declaration, core and evidence changes. |
| 2026-12-12 | `416d809a7`, `706db44c6` | Publish joint evidence, integrate session controls and reconcile variant coverage in the [combined record](../notes/solver-review-record.md). |
