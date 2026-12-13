# Lane: solver-evidence — proof replay, quantifiers and telemetry

<!-- plan-section: lane-status -->

The release wheel decides 19 of 22 nonempty controls for 11 catalog gaps, with all nine SAT models replayed and three Alethe exports. Both QF_EIA controls report unsupported binary exponentiation. The quantified SAT UFLRA control returns incomplete. Python session outcomes and typed reasons agree on all 22 controls.

The historical SMT-LIB comparison uses September 11 and December 13 release builds and the ledger’s pinned QF_BV, QF_SLIA, and QF_LIA lists. QF_BV finished with 187 versus 186 decisions, zero SAT/UNSAT disagreements, and 11.1% lower strict wall PAR-2. QF_SLIA completed with one extra uncertified UNSAT and no opposing verdicts. QF_LIA finished with 118 decisions in each arm, one SAT gain and one SAT loss, and no opposite verdicts. Strict wall PAR-2 fell from 20.6308 to 20.5827 seconds and caller-wall overruns from 70 to 38. Peak RSS increased. The first QF_BV recovery is a source-replayed SAT on Sage2 bench 10451. The tracked capture command reproduces the September limits and saves each revision, source digest, binary digest, stdout, stderr, exit code and caller-wall duration. The verifier requires full input coverage and rejects conflicting SAT and UNSAT decisions.

The 200-pair QF_SLIA source-budget intervention lowered strict PAR-2 but lost two in-budget UNSAT decisions. The experimental cap does not qualify for shipment. The retry variant retained all verdicts and recovered four timing slots in 200 pairs. The instrumented 50-pair retry retained all decisions, logged source entry on both arms for every input, and improved strict PAR-2 from 11.2910 to 10.6334 seconds. The source-string entry event survives a real watchdog; all 29 route-trace tests pass. The scoped follow-up kept all seven control decisions and replayed each of the four SAT models in both builds. The scheduling patch remains experimental.

Rust solved scripts can now check a packed string model against the retained source with bounded stack and string work. The 121 parser tests and 28 focused solver tests passed, including wrong-layout, wrong-model and missing-binding controls. The source-string ladder now shares one deadline across its stages. The expired-budget witness control passed with all 122 parser tests and 28 focused solver tests. The opt-in release sweep covers 221 inputs with four blocks each. Packed replay passed on 13 SAT inputs and the sweep retained 15 front-door refusals.

The SMT-LIB front door skips a deterministic concrete string witness retry after the source-first ladder already ran it. All 27 focused full-feature tests passed.

The SMT-LIB catalog census covers 25 published logic definitions, nine theory names and 1,702 tracked input files. The release session accepts all 25 catalog logic names on empty queries. Seven catalog names have no tracked declaration and seven have no matching pinned population. The cross-logic family screen remains a lead for held-out selection.

The combined record reconciles 2,358 Rust paths and 17 session command variants. Its denominator check rejects stale or missing rows. The release command matrix verifies 96 observations with two pinned get-option changes. Strict route replay of the 221-input presolve archive observes 30 registered labels and 20 unregistered labels. Producer and consumer review remains open.

The repaired Wasm release passes 30,408 runtime checks in both Node and Chromium and 430 local playground checks. A targeted Wasm session proof hit a 12-second watchdog. Session get-proof now uses the shared bounded Alethe emitter, and 14 native session and standalone proof tests pass. The targeted Wasm repeat now returns UNSAT and a proof timeout response in 3.24 seconds. The three new runtime controls pass in Node and Chromium.

All 110 release reports retain their replay and export controls after SMT-LIB proof budget sharing. A stable Wasm check exposed six new clock-type errors across three proof modules. The modules now use the platform clock and the Wasm compile check passes.

The LRAT release audit preserves all 110 replay and export controls. SMT-LIB proof export shares its ingest deadline and declines late emitter starts. The targeted BV export no longer reaches the array/EUF emitter after expiry, while its wall time stays near 3.2 seconds.

LRAT elaboration checks the deadline within RUP and RAT clause scans. All 26 LRAT tests pass. The matched BV proof export still returns absent with similar wall time in the targeted repeat. The end-to-end overrun remains open.

The exact 221-input release join preserves all classifications and replay records, with no disagreements in 756 joint decisions. The feedback report reconciles evidence-stage timing for all 110 instrumented reports and retains the separate export worker cost. Legacy archives still validate without attributing unmeasured stages.

The post-fix audit keeps all 110 release replay controls and 26 checked refutations in the 66 pinned reports. The longest pinned report takes 3.165 seconds. The archive validator accepts legacy and instrumented records, with strict checks against mixed or partial telemetry. The string and nonlinear integer deadline controls now enter the named integration gate.

The instrumented release passes all 110 replay controls. In 66 pinned reports, 26 checked refutations persist and 15 solver timeouts are distinct from four incomplete results. Two pre-solve overruns are addressed. The BV/UF subject now returns uncertified UNSAT in 0.319 seconds, and the closed-universal subject returns unknown in 3.008 seconds.

Evidence diagnostics now record the report's producer, typed unknown reason and fresh and changed-source replay times. The bare UNSAT fallback captures its native artifact before optional proofs can change the thread-local channel. Propositional grades use the remaining report budget and theory-dependent grades remain uncertified.

The portable instance retry now declines when extraction inserts a ground assertion absent from its source anchor. On the pinned UF input, an ABBA repeat reduces median report production from 2.978 to 2.300 seconds. One of six candidate reports is unknown. The 110 release replay controls and 26 checked refutations in the pinned audit persist. The pinned audit records zero worker alarms. Four uncertified reports gain dispatch trust annotations.

The 221-input matched release repeat preserves all classification, proof and trust records, and all 110 UNSAT reports pass retained, fresh and changed-source controls. Deadline and BV/FP evidence suites now enter the integration gate. The full sweep caught two integer-probe registry rows out of order and the rows are now sorted.

Three pinned release controls confirm that RDL returns unknown in 3.01 seconds under a 3-second deadline. The former quantified BV and AUFLIRA worker errors now return uncertified UNSAT in 25 and 59 ms. The 66-input repeat preserves all 26 checked refutations with zero worker alarms. One earlier uncertified UNSAT returns unknown under the shared budget. Certificate coverage follow-up remains open.

The pinned proof diagnostic returns 26 checked refutations, six with uncertified steps, plus 20 bare UNSAT, 17 unknown, two errors and one watchdog. Integer blast helper freshness and combined replay sharing address two observed failures; quantified BV lowering is still open.

The final RC release returns six solver timeouts with zero watchdog exits. A frozen pinned proof diagnostic adds 66 subjects across 34 existing lists for fresh replay and trust measurement.

RC-15 now returns a simplex deadline in release. RC-09 still hit the watchdog after bound proving. A stack capture located the late polynomial fallback. The fallback now shares the deadline, with an early capped identity probe preserving the nonlinear regression.

Integer-box bound proving and Diophantine row reduction now poll the existing deadline. Verdict-only row reduction omits certificate provenance. RC-09 and RC-11 return solver timeouts. RC-15 exposed a second deadline omission in simplex, now addressed inside each branch-and-bound node. The previous revision passes all 110 release evidence controls.

The 27-input historical LIA comparison, with three matched watchdog exits, shows higher peak RSS in 20 of 24 completed pairs. Restored the earlier admission-state lifetime. New phase breadcrumbs locate the three deadline overruns in integer-box bound proving and Diophantine elimination.

All 110 arithmetic-reuse release evidence reports pass retained and fresh replay plus changed-query controls at the documentation descendant. Evidence kinds, trust records and Alethe availability match the prior release.

Arithmetic fallback reuses the admitted Boolean skeleton. The phase control requires one build and one fallback solve. All 55 arithmetic DPLL tests pass. The 221-input release sweep preserves verdicts. Widened large LIA peak RSS rises from about 60 to 73–74 MiB. Exact-revision Wasm Node and Chromium runtime checks and the Chromium playground pass.

Widening arithmetic admission for the large LIA regression leaves all 16 paired trials unknown. The oversized-arithmetic trace now preserves the bounded probe outcome alongside the initial admission refusal.

The Gauss release matches all 221 ordinary solve classifications and all 110 prior replay controls. Two of the 17 ordinary unknowns have checked source refutations through the evidence API. The remaining 15 evidence reports are unknown.

The shared-deadline release passes all 110 prior replay controls. Gauss now has checked induction evidence using an exact affine difference between consecutive products, with a changed-recurrence rejection control.

The arithmetic probe and automatic evidence fallback now share the original deadline. Gauss remains unknown with up to 99 ms of overshoot in the paired release control. Factorial-bound release replay verifies independently in both modes.

The induction reserve diagnostic changes one verdict across the 12 fixtures. Factorial-bound reaches induction in both reserve arms. A deterministic ground product relaxation now enables retained and fresh certificate replay on the original source under the default report configuration. Gauss remains unknown and its reserve-arm evidence runs overrun the report deadline.

The 12 remaining single-query errors match ten unsupported, one syntax and one term-sort result in the typed input scan. All 17 unknowns remained unknown in four trials each at 10 seconds. Three still time out and 14 report incompleteness.

The exact-cancellation release verifies all 110 retained and fresh UNSAT reports, rejects all changed-query controls and records zero uncertified trust steps in the 221-input population. The matched solve comparison found zero disagreements over 756 joint decisions. The feedback join records zero alarms and zero human preferences. The 60-second input rescan completed all 8,618 records and produced the 1,312-cell typed coverage matrix. Three single-query refusals were rerun through the session CLI, yielding four SAT and two UNSAT verdicts. Per-check active-query model and certificate replay passed for all six; the session proof export remains unsupported on the two BV checks.

The miter independently checks Float-carrier canonicalization and reinterpretation. The release rerun verifies all 110 reports and leaves three Fpa2Bv steps. A source proof of the original negative absolute-value query bypasses FP translation, and its release sweep passes all 110 controls with two remaining Fpa2Bv steps. The round-to-integral release passes all 110 controls with one remaining Fpa2Bv step. The original exact-cancellation case now has a source proof with changed-mode, magnitude and infinity controls.

The evidence-only miter estimate now admits the explicitly zero-padded 65-bit multiplication. Its retained and fresh controls pass and a changed satisfiable query is rejected. The production memory estimate still charges full widths.

End-to-end benchmark replay now regenerates both CNFs for the active query and rejects independently valid proofs substituted from a different query. The plain BV DRAT fallback now retains a query-bound miter when the bounded attempt succeeds. The plain-BV release rerun upgrades two reports while retaining all 110 replay controls. The store-value route also attaches a miter to its re-derived equality, with targeted source and mutation replay passing on both original inputs.

Hosted Wasm and MSRV passed on `cfbe2df4f`. An isolated historical-byte control restored the Lean U2 contract check and all 12 dependency tests. The live runner differs from the frozen contract and remains unqualified by it.

**Solver review C (`WIP`, solver-evidence, 2026-12-13).** The [combined record](../notes/solver-review-record.md) tracks certificate production, independent replay, external Lean checking and trace quality. The original 88-subject proof audit verified 73 with timed production and two more offline. Later runs verify exact Lean exports for NUM878 and ari118 and separate 38 theory reconstructions from 40 structural attestations in the 78-module representative check. The conjunctive BV corpus proof remains externally unverified. The frontier harness now reaps overdue workers and uses one on-budget accounting rule across typed and text entry points. The named gate covers 83 of 358 solver suites, including focused subsets, with 274 unreviewed entries. An original replacement-length contradiction now has source-bound evidence and a pinned Lean arithmetic replay. Timed cold reports now preserve the checked source certificate without initializing the optional Lean template. Two matched cold controls measured 5.0 to 12.9 ms for the new arithmetic reports, with warm and untimed reconstruction still verified. The source audit now accepts a pinned regression archive with an explicit expected UNSAT count. The latest 101-subject population includes all 88 historical subjects plus ten BV, two sequence and one string input. The initial 101-subject audit verified 86, including all 13 additions. Direct DRAT and LRAT checks passed on all 43 QF_BV subjects. A second source audit omitted optional fragment scanning and matched all 101 replay outcomes and trust entries. Timed Diophantine evidence now defers cold optional Lean reconstruction. All 101 source outcomes matched again, and paired cold measurements on two Diophantine inputs fell from 3.283–3.573 seconds to 3.676–6.442 ms. The earlier guarded parity report took about three seconds, including 4 ms in induction itself. The route now shares one budget across its obligations and scans shared terms iteratively. Fresh replay of both parity ground controls now passes after isolating Alethe staging allocations. Native induction evidence replays source-derived obligations and rejects changed premises and swapped proofs. All four formerly uncertified induction subjects in the 101-source audit now verify, and exact scalar lowering verifies the original literal sequence replacement. Exact string rewrite and containment evidence closes the seven previously unfaithful source checks. The latest audit verifies all 101 original UNSAT reports. Exhaustive Boolean-array replay and clausal checks of forced last-write values close the three remaining gaps in this audit. The exact final array revision repeats all 101 retained and fresh checks and rejects all 101 changed-query controls. Arithmetic DPLL reports an external DRAT artifact only when it carries one. The feedback evidence join matches 101 UNSAT source reports with a same-revision solve sweep and rejects cross-revision and failed controls. The pinned replay audit observes nine of 15 trust IDs across 24 evidence kinds and preserves uncertified lowering flags. The 442-trial timing audit finds different final and costliest routes in 261 of 346 traced decisions. Feedback remains diagnostic, with zero human preference labels. The [hardware routing registration](../notes/solver-review-hardware-routing.md) freezes 24 source digests and a paired eager versus lazy protocol. Historical cross-logic hardware variants make this cohort diagnostic. The runner records cold per-arm resource and trial data for all frozen inputs. The [generated routing evaluation](../../../bench-results/solver-review-c/joint/generated-routing-holdout/README.md) compares eager and lazy routing on four frozen mathematical families. Lazy fails the registered criterion. Both arms time out on all three raw multiplication identities. The SMT-LIB evidence producer now supplies its ingest deadline and records blocked ingest as an unknown without a faithful replay subject. Next reconcile the observed proof and budget gaps and validate policy comparisons on held-out workloads.

The interleaved finite-set release comparison matched all 884 verdict and replay observations across 221 archived inputs. Nine focused probes confirm the targeted changes. The repaired revision then repeated all 884 observations and all 110 UNSAT replay controls with zero join alarms. Eight reports still contain nine uncertified steps. The isolated miter certifies all three pure-BV subjects on the clausal fallback. The FP subject remains uncertified. The local stable trust-closure gate passed with zero guard failures.

The source rewrite certificate now verifies the original cvc5 sequence update contradiction and an in-bounds nonzero-index control. Fresh and retained replay agree.

The pinned source audit now verifies 102 refutations and rejects every changed-query control. All 101 prior evidence kinds, outcomes and trust fields match the baseline.

Retained and fresh replay verify the original explicit extraction contradiction, including negative and out-of-bounds controls. A positive in-bounds extraction returns SAT and rejects the certificate.

The pinned extraction audit verifies 103 source refutations and rejects all changed-query controls. All 102 prior evidence kinds, outcomes and trust fields match.

The left-associated regex difference replay raises the pinned verified population to 104. The audit matches all 103 prior evidence kinds, outcomes and trust fields.

The case and reversal revision retains all 104 verified source refutations. The new regex-search contradiction now also has fresh and retained source replay with satisfiable boundary controls.

The regex-search replay audit verifies all 105 original UNSAT sources and rejects every changed query. All 104 prior evidence kinds, verdicts and trust fields match.

The replacement sweep now verifies 106 original UNSAT reports in retained and fresh replay. All 105 prior evidence kinds and trust fields match, and all changed subjects are rejected.

The Unicode replay audit preserves all 106 refutations. The nested Boolean suffix fixture passes retained and fresh replay through the same source fallback on both timed and untimed ingestion.

The nested suffix audit verified 107 source refutations. Its Alethe availability control found a packed-view error, now handled as an absent Alethe proof. All 81 full-feature evidence tests passed at the suffix revision.

The exact self-update audit verifies 108 retained and fresh refutations, rejects all changed-query controls, and records absent Alethe for both source-only sequence cases. The singleton-read fixture also passes retained and fresh source replay.

The self-update feedback join records Alethe export availability separately for all 108 checked UNSAT cases. It retains eight uncertified trust entries and zero preferences. The repeat timing audit locates six over-budget trials across three inputs.

The singleton-read audit verifies 109 UNSAT refutations with 19 Alethe exports, 90 absent exports, eight reports with an uncertified trust step and zero preferences. All 108 prior replay and export results match.

The paired sweep comparator validates matched sources and schedules and records by-family verdict, replay, deadline and PAR-2 metrics. Corrupted digest, budget and population controls fail.

The singleton-prefix witness cites two typed source conjuncts and checks equality of the singleton elements before refuting their negated prefix.

The online LIA audit preserves all 109 checked UNSAT records. The singleton-prefix audit verifies 110 with 19 Alethe exports, 91 absent exports, eight reports with an uncertified trust step and zero human preferences.

Quantified e-matching clock exits now report a typed timeout. The final ground check retains its cause alongside the loop stop, and the outer timeout keeps the refuter detail when the shared clock expires. Both focused controls pass.

The 221-input repeat preserves all verdict and replay fields and confirms distinct interleaved and final ground-check timeouts in six traced trials. The singleton-prefix census observes 30 of 45 registered labels, and three more appear in focused SMT-LIB controls.

Ground refutation retries preserve operational errors when a quantified conjunction has a quantifier-free subset. Only an unsupported-fragment error takes the subset retry.

The feedback audit excludes a copied trial block or a source absent from a compared run from its stable replay diagnostic. Three verified archives yield 68 diagnostics and zero human preferences. The single-block copy control is flagged.

The evidence join checks each observed trust ID against the registry at the pinned solver revision. An injected unregistered reduction fails the join and all genuine archived trust records still validate.

The paired sweep can record source replay for a retained length-route model, including long strings and integer bindings. Wrong values fail replay and ill-typed bindings are unavailable.

Supported length-route SAT evidence now carries the original query and symbol mapping. The text evidence checker binds the certificate to retained or fresh source premises and evaluates the current model.

The module-graph comparison identifies an inherited 43-module theory cycle and one added length evidence edge. The attachment now uses the existing model interface. The local error-type move reduces the reconstruction cycle but increases layer fan-out, so it remains an experiment.

The exact length evidence revision preserves all 884 paired observations and passes all 110 source refutations. Its eight length evidence tests pass, including fresh SAT replay and mutated models or subjects.

The quantified e-graph route now starts its deadline before assertion splitting or nested-universal extraction and carries that deadline into the instantiation loop. The new zero-budget control reports an admission timeout, and the untimed control refutes the same assertion. All 135 focused e-graph tests pass. Deadline polling within individual admission traversals remains open.

Feedback diagnostics now flag a verdict that arrives after its solve budget. Independently replayed SAT remains visible, while a late trial excludes the source from the stable-route count. The two archived length-route runs still give 69 stable flat-replay subjects and contain no late decisions. A mutation test distinguishes the deadline boundary from a one-nanosecond overrun.

The published `b9afe7998` release sweep and same-revision evidence join verify all 110 UNSAT subjects with both retained and fresh replay. All changed-query controls fail. Eight verified reports carry an uncertified trust step. The join records 19 returned Alethe exports, 91 absent exports, and zero alarms or human preferences.

The trust-ledger derivation test exposed a missing entry for the store-value array evidence route. The ledger now records checked array elimination for that route and partial coverage for the reduction overall. Both ledger suites pass and are named in the integration gate.

<!-- plan-section: landed-changes -->
| 2026-12-13 | Wasm and session proof deadlines | Verify the platform-clock repair in Node and Chromium and apply the effective session timeout to get-proof. |
| 2026-12-13 | Wasm deadline compatibility | Use the same clock at the evidence producers and callers, and retain the 110 native proof controls. |
| 2026-12-13 | SMT-LIB export deadline | Bind ingest and proof-stage admission to one deadline and retain the residual overrun measurement. |
| 2026-12-13 | LRAT interruption | Poll inside clause scans and retain a reproduction of the remaining export overrun. |
| 2026-12-13 | Feedback timing reconciliation | Join same-revision solve and proof reports, validate stage costs, and preserve the historical replay path. |
| 2026-12-13 | Historical and instrumented evidence replay | Verify both archive formats and archive the pre-solve deadline coverage repeat. |
| 2026-12-13 | Pre-solve proof budgets | Archive the instrumented audits and remove repeated symbol walks while enforcing two pre-solve deadlines. |
| 2026-12-13 | Evidence dispatch attribution | Retain the dispatch artifact, budget its grade, and record solver failure reasons separately from worker exits and replay time. |
| 2026-12-13 | Portable quantifier proof admission | Skip matching on an initial ground set that the source-bound instance certificate cannot replay. |
| 2026-12-13 | Matched LRA evidence release | Retain all 221 solve records and 110 replay controls, and gate deadline plus BV/FP certification suites. |
| 2026-12-13 | Pinned proof failure controls | Carry the report deadline across LRA refinement and self-check, preserve the quantified BV verdict, and archive all three original reruns. |
| 2026-12-13 | Store-value trust ledger | Register the checked array reduction and gate both ledger suites. |
| 2026-12-13 | Published source evidence | Recheck and join the 110 UNSAT reports at the published solver revision. |
| 2026-12-13 | Feedback deadline accounting | Preserve replay evidence and flag late decisions before counting stable routes. |
| 2026-12-13 | Quantified e-graph admission budget | Charge input preparation against the instantiation deadline and report admission timeout separately. |
| 2026-12-13 | Source-only proof availability | Preserve verified source evidence and report absence through the Alethe API. |
| 2026-12-13 | Nested suffix source evidence | Check the source premises and reject incompatible or missing lengths. |
| 2026-12-13 | Replacement corpus audit | Retain 106 verified refutations with changed-subject controls. |
| 2026-12-13 | Regex-search corpus audit | Verify the 105-source evidence population and compare the prior 104 subjects. |
| 2026-12-13 | Regex start source evidence | Verify the active result equality and contradictory start bounds. |
| 2026-12-13 | Regex difference corpus evidence | Verify fresh and retained evidence on all 104 UNSAT sources. |
| 2026-12-13 | Extraction corpus evidence | Retain all verdict and replay records for the pinned source cohort. |
| 2026-12-13 | Extraction evidence | Replay the exact result from the original explicit sequence and index parameters. |
| 2026-12-13 | Sequence replay audit | Verify all 102 source reports and check parity on the prior 101. |
| 2026-12-13 | Sequence update evidence | Cite and check the original length and equality conjuncts without bounded packing. |
| 2026-12-13 | Small array source evidence | Recheck all three remaining array subjects and verify all 101 reports in the pinned audit. |
| 2026-12-13 | Exact source string evidence | Check typed string rewrite contradictions and literal containment implications on the seven original subjects. |
| 2026-12-13 | Literal sequence replacement evidence | Lower the explicit comparison exactly and verify the original UNSAT source and changed SAT control. |
| 2026-12-13 | Native induction evidence | Emit two checked ground refutations, rederive the guarded source obligations, and verify the original four induction subjects. |
| 2026-12-13 | Parity obligation replay and artifact grading | Validate both source-derived obligations, reject mismatched proofs, and count only emitted DRAT closures. |
| 2026-12-13 | Fresh arithmetic evidence replay | Isolate speculative Alethe lowering and recheck the two parity obligations against freshly parsed source. |
| 2026-12-13 | Induction obligation budget | Charge base and step to the same deadline and measure the earlier quantified handoff. |
| 2026-12-12 | Timed Diophantine evidence | Retain independent replay, avoid cold optional Lean initialization and compare the 101-source audit. |
| 2026-12-12 | Evidence timing without reconstruction scan | Measure cold source replay independently of optional fragment classification, compare all 101 outcomes and stabilize the typed timeout conversion control. |
| 2026-12-12 | Pinned UNSAT population | Reuse the certificate audit against a specified regression archive, with source hashes and an explicit population count. |
| 2026-12-12 | Cold string evidence budget | Verify arithmetic replay on cold requests, optional Lean replay on warm requests and matched cold production latency. |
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
