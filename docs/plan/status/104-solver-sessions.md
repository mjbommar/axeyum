# Lane: solver-sessions — inputs and application semantics

<!-- plan-section: lane-status -->

Constant-array validation stops after typed command lowering. It skips execution-only route construction and records final ingest counts once per script. All 304 parser integration tests pass, including the new ingest counter regression. Release Python and Wasm preserve the source typing controls. In the three-build repeat, the four non-BV inputs take 11.65 microseconds of median parse CPU per call, down from 12.52 with full preflight and up from 7.27 before validation.

The constant-array front door checks source operands before a rewrite can erase them. All 303 parser integration tests and 61 native session tests pass. The rebuilt Python wheel rejects all four malformed controls and preserves eight tracked input outcomes. Node and Chromium each pass 32,937 Wasm checks. The four non-BV inputs take 23.41 microseconds of median parse CPU time per call, up from 13.09.

A constant-array alias rewrite reversed SAT and UNSAT when a let shadowed a free name in the substituted definition. The parser now keeps aliases mentioned beneath binders for typed array solving. All 61 native session tests pass, including both wrong-answer reproducers and a fresh-name control. Both verdicts also correct in the rebuilt Python wheel. Eight tracked constant-array inputs retain their response categories. Node and Chromium each pass 32,936 runtime checks and the local playground passes 430.

Full sessions acknowledge typed assertions and newly registered term declarations while print-success is enabled. Array lowering preserves acknowledgement positions for eliminated commands. All 60 native session tests pass, and the release Python wheel reports 21 remaining contract gaps. The identical Wasm binary passes 32,935 checks in Node and Chromium and 430 local playground checks.

The Python session audit now emits each observed archive delta and every prototype gap with its fixture and command index. The rebuilt option wheel reproduces all 15 expected deltas and 32 unresolved gaps. Strict mode still exits 1.

Full sessions expose seven effective option values at the command point. All 59 native session tests pass. The rebuilt Python audit checks 107 prefixes and 48 string cores, and its strict comparison identifies 32 remaining category gaps. Node and Chromium each pass 32,934 Wasm runtime checks, and the local playground passes 430 checks.

Full sessions acknowledge successful push, pop and reset-assertions when print-success is enabled. All 58 native session tests pass. The Python repeat checks all 107 prefixes and 48 cores, leaving 34 strict contract gaps. Node and Chromium each pass 32,933 runtime checks.

The release session rerun returns four replayed SAT and two checked UNSAT results in six active checks. The rebuilt Python wheel checks 107 prefixes and 48 cores. It records three newer batch refusals for discarded declarations, with 42 prototype category gaps still open. Independent ground set enumeration contributes 2,520 matching checks to the Node and Chromium suites.

**Solver review B (`WIP`, solver-sessions, 2026-12-12).** The [lane record](../notes/solver-review-b.md) covers scoped declarations, model completion, string witnesses, session behavior and structured unknown reasons in Python and Wasm. The latest 221-input single-result diagnostic reports 31 errors and 17 unknowns. The unchanged source length of a literal replacement now certifies an original contradiction. The five original packed-length refusals now yield four replayed SAT models and one structured unknown. The remaining first diagnostics include three single-result API refusals, ten unsupported sequence element sorts and symbolic replacement consumers. Interval matching now clears the former symbolic-regex conversion diagnostics for the four outstanding fixtures. Nonexpanding symbolic replacement admits three original SAT inputs with independent source replay and moves two errors to structured unknown. The four new sequence models replay on the flat assertions and on independently decoded source sequences. It has 65 flat SAT and seven source-word SAT replay passes. Ten original `bvite` inputs and two explicit-sequence containment inputs now decide. The session CLI decided all six checks in three scripts declined by the single-result API. Full and verdict-only execution agree, and all six isolated assertion prefixes pass fresh and retained evidence replay. Both sequence refutations now pass direct DRAT and LRAT checking. The S-expression reader now polls a supplied deadline by byte progress, including within long lexemes. The release Ridecore repeat returns a structured parser deadline under 8 GiB, with 1.43 s of return-time spill after the configured parser deadline. On the capped Ridecore cleanup repeat, both iterator runs returned a structured timeout and one of two original cleanup runs aborted. Next review the remaining sequence sorts, symbolic regex operations, timeout spill and unavailable source replay, keeping session outcomes separate from the batch error count.

The packed finite-set parser now declines coupled cardinality arithmetic before allocating slots. The 447 SMT-LIB tests and doctest pass. The finite-domain defect also affects pointwise constraints. Five pairwise distinct Boolean sets falsely return SAT with flat replay. Source sort checks, finite-domain realization, and exact arithmetic over cardinalities remain open.

Finite-set discovery now indexes canonical literals in first-appearance order, caps the table during discovery, and detects cardinality in the same walk. Declaration and witness sizing scans poll the ingest deadline. The recursive rewrite and source-domain correctness gaps remain open.

The pinned release returns false UNSAT for five distinct integer sets after simultaneous let-binding. The direct assertion returns SAT with flat replay. The interim witness estimator now budgets for the local names and gives both forms equal width. Exact operand sorts remain open.

The homogeneous Bool and small BV set fragment now uses exactly the source domain cardinality, up to 128 slots for BV7. The exact route recognizes explicit domains through zero-argument function declarations and simultaneous lets within its restricted term vocabulary. Full typing, mixed sorts, aliases and wider domains remain open.

Set operations now require their packed operand width before lowering membership, relations and popcounts. The 26-test verdict suite covers malformed raw words of different widths. Same-width source values and mixed element sorts still need source typing.

Known direct source operands are now checked before set packing, including scoped declarations and simple sort aliases. Mixed set equality and wrong member sorts are rejected. The check now follows simultaneous let bindings and explicit quantified binders. Simple compound set results now carry their element sorts through constructors, conditionals, annotations and lets. Function applications, arrays and pattern bindings still need source elaboration.

The packed parser now honors the cvc5 sequence length spelling on declared sequences. The original update-equality case reaches the solver and returns unknown. Both satisfiable controls decide, and the same-width bit-vector control is rejected.

The original integer sequence update contradiction now decides from the asserted length and distinct singleton writes. The rule declines scoped or non-conjunctive premises.

The session now uses the exact source contradiction on an eligible active check. All 55 session tests pass, including post-check and retracted-premise controls. The 221-input single-result sweep retained all baseline verdict and replay fields except the newly decided update fixture.

The original Boolean sequence empty-access fixture now has a replayed SAT model. Binary comparisons resolve the bare empty sequence from declaration provenance. The opposite access polarity also replays.

The pinned 221-input contextual-empty sweep recovered one SAT input and preserved the other 220 verdicts and replay fields. Explicit extraction compared with empty now resolves the vendored negative-length case through exact typed lowering.

The extraction sweep preserved 220 prior outcomes and resolved the original negative-length input. All regular language difference routes now accept the standard left-associative form.

The original cvc5 case-conversion and reversal fixtures now return SAT, and both models replay on the original source. The exact regex difference sweep keeps the prior 220 outcomes and leaves 27 errors.

The pinned case and reversal sweep recovered two SAT models and preserved the other 219 verdict and replay results. The two regex-search fixtures now decide, with checked start, end and empty-language behavior.

The regex-search sweep recovered two original inputs while preserving the other 219 results. Fixed match schedules now admit symbolic replacement on literal inputs. Whole-word regex self-replacement has a checked source refutation.

The replacement sweep recovered two inputs with the prior 219 verdict and replay results preserved. The original symbolic code-point inputs now return replayed SAT models, and the scoped packed guard preserves a Unicode-only query as undecided.

The Unicode sweep recovered two SAT fixtures with 219 prior outcomes preserved. The original nested Boolean suffix contradiction now reaches a source-only session verdict.

The nested suffix sweep recovered one source UNSAT outcome and preserved the other 220 records. The self-update fixture now also decides through typed source admission.

The original singleton-read fixture now decides from typed source premises with a checked function signature and index. The out-of-bounds Boolean control remains satisfiable.

The pinned singleton-read sweep changed only the original fixture, leaving 16 errors and 17 unknowns. The 83-test full-feature evidence suite passed.

The singleton-prefix source rule handles the original nested sequence of strings, including its Boolean suffix premise and negated prefix.

The pinned singleton-prefix run resolves only its target fixture. The remaining population has 15 errors and 17 unknowns.

The Rust and Python length-route replay paths evaluate original string and integer expressions using the witness from the same solve. The packed view remains reserved for faithful packed assignments.

The rebuilt Python SMT suite passes 47 tests, with 28 CLI differential cases skipped. The over-cap parse control now asserts the word-only fallback and withheld flat view.

Finite-set and constant-array syntax discovery now polls by S-expression node count, including within one command. The phase-specific timeout controls pass, as do 444 SMT-LIB tests, one doctest and strict all-target parser Clippy. The theory rewrites after discovery and the cost of reclaiming the partial tree still need measurement.

Finite-set operator validation and cardinality sizing now use iterative scans with the ingest deadline. A 32,768-level synthetic tree preserves the expected cardinality count and both scans return distinct timeout phases when expired. The finite-set rewrite and constant-array rewrites retain separate depth and deadline risks.

The pure-BV set-cardinality lowering now preserves the source order when a literal precedes the cardinality expression. The regression demonstrated a wrong ground result before the fix and checks all five comparisons in both orders afterward. All 446 SMT-LIB tests and one doctest pass. The solver front door returns UNSAT for the false literal-first comparison and SAT for the true comparison on the same singleton.

The published checkpoint's Wasm build exposed deadline type mismatches at the S-expression reader, finite-array enumeration and natural induction. The reader now shares the parser's platform clock, and both solver routes use the existing solver clock alias. All 446 native parser tests and one doctest pass. The same Wasm binary passed 30,408 checks in both Node and Chromium, including both literal-first cardinality cases. See the [runtime receipt](../evidence/wasm-2026-12-12/solver-clock-runtime-receipt.json).

Contextual `seq.empty` now performs its pattern check inside the list arm, where Rust 1.88 supports it. The locked workspace check, all 446 SMT-LIB tests and one doctest pass on Rust 1.88. The focused peer-sort regression also passes on the local nightly toolchain. The regression covers both operand positions, local shadowing and an invalid same-width bit-vector comparison.

<!-- plan-section: landed-changes -->
| 2026-12-13 | Session scope acknowledgements | Acknowledge three successful scope commands and preserve the atomic underflow error. |
| 2026-12-13 | Cross-runtime session and set controls | Recheck the six active queries, pin Python transcript changes and enumerate small finite-set semantics in Wasm. |
| 2026-12-13 | Rust 1.88 sequence parsing | Preserve contextual empty sequence handling without a match guard that requires a newer compiler. |
| 2026-12-13 | Wasm clock compatibility | Share the target clock across ingress and evidence deadline boundaries. |
| 2026-12-13 | Set-cardinality comparison | Preserve operand order and check the lowered result against explicit source truth values. |
| 2026-12-13 | Iterative finite-set prepasses | Remove recursion from operator validation and cardinality sizing and verify deep syntax with the existing ingest clock. |
| 2026-12-13 | Deadline-aware syntax discovery | Poll the ingest budget during finite-set and constant-array scans. |
| 2026-12-13 | Sequence self-update congruence | Recheck both read operands over the original opaque sort. |
| 2026-12-13 | Nested Boolean suffixes | Check source nesting and the active length-one premise. |
| 2026-12-13 | Symbolic code points | Check exact decimal observation, guarded packed conversion and scope rollback. |
| 2026-12-13 | Fixed replacement matches | Replay the original symbolic replacement witness and whole-word self-replacement refutation. |
| 2026-12-13 | Regex search from an index | Check earliest eligible matches and both original fixtures. |
| 2026-12-13 | String case and reversal | Implement the cvc5 word transformations and replay both original witnesses. |
| 2026-12-13 | Left-associative regex difference | Check the packed, nullable, interval and source membership routes. |
| 2026-12-13 | Explicit sequence extraction | Preserve local index bindings and decide the typed empty comparison. |
| 2026-12-13 | Contextual empty sequence | Resolve the empty literal from a typed peer and check both Boolean access polarities. |
| 2026-12-13 | Session source verdict | Reuse the exact active-prefix decision and check the proof and scope responses. |
| 2026-12-13 | Sequence update semantics | Check an in-bounds singleton overwrite from source and retain satisfiable controls. |
| 2026-12-13 | Sequence length spelling | Preserve declaration provenance and run the original sequence update and two controls. |
| 2026-12-12 | Replacement length refutation | Confirm an original UNSAT verdict with a source-bound certificate and pinned Lean arithmetic replay. |
| 2026-12-12 | Nonexpanding symbolic string replacement | Recheck three original SAT models on source strings and preserve two incomplete verdicts at the unbounded gate. |
| 2026-12-12 | Composite symbolic regex intervals | Share bounded substring predicates across membership and nonexpanding ground replacement, then reconcile the remaining source diagnostics. |
| 2026-12-12 | Symbolic regex nullability | Match the empty word through symbolic singleton and Boolean regex structure and replay the original SAT binding. |
| 2026-12-12 | Symbolic sequence replace-all replay | Check nonexpanding replacement and replay the last original packed-length refusal on decoded source sequences. |
| 2026-12-12 | First-replacement comparison replay | Verify the original SAT witness, check empty and absent patterns, and retain the growth cap for materialized replacements. |
| 2026-12-12 | Concatenated equality replay | Verify the original SAT witness and check that bounded exhaustion retains a structured unknown for an eight-element source witness. |
| 2026-12-12 | Concatenated suffix replay | Check split matching on 343 concrete triples and replay the new SAT model on the original source operations. |
| 2026-12-12 | Length-only sequence concatenation | Sum operand lengths and verify held packing limits, parser allocation and the original regression diagnostics. |
| 2026-12-12 | Sequence access capacity audit | Use proven intermediate lengths in concat and verify the original large-index input remains unknown after bounded exhaustion. |
| 2026-12-12 | Regression error census | Reconcile all 43 diagnostic errors and repeat all six checks in the three original multi-check scripts. |
| 2026-12-12 | Literal sequence evidence comparison | Verify both clausal traces and audit matched verdict, replay and route telemetry across 221 sources. |
| 2026-12-12 | Literal sequence proofs | Fold typed literal containment before clausal lowering and check DRAT and LRAT on the original assertions. |
| 2026-12-12 | Explicit sequence evidence | Compare all 221 regression subjects and recheck both newly admitted refutations on retained and fresh source queries. |
| 2026-12-12 | Explicit sequence containment | Lower source constructor trees to exact scalar comparisons and guard packed unit element sorts. |
| 2026-12-12 | Original-input session CLI | Check ten new source admissions and distinguish three session-capable multi-check scripts from single-result errors. |
| 2026-12-12 | Bit-vector source comparison | Verify all ten newly admitted source refutations and reconcile the 221-input diagnostic by source hash. |
| 2026-12-12 | Native bit-vector conditional syntax | Lower the cvc5 source conditional at the shared parser boundary and exercise scoped value queries. |
| 2026-12-12 | Python and Wasm reason parity | Preserve structured SMT-LIB unknown causes in both bindings and record actual Wasm runtime checks. |
| 2026-12-12 | Wasm unknown reason telemetry | Share the route wire vocabulary across model-facing solve, session and optimization responses. |
| 2026-12-12 | Wasm session parity | Verify scope and model responses in the compiled Node and browser runtime suite. |
| 2026-12-12 | Function value queries | Evaluate requested applications using the defaults printed by the model accessors. |
| 2026-12-12 | Complete unused functions | Fill visible unused function models from a typed default and refuse missing referenced interpretations. |
| 2026-12-12 | Specialized scope matrix | Retain three release comparisons for scope and packed-string rendering and run Python replay checks. |
| 2026-12-12 | Wide packed string model output | Decode wide declaration values and update incremental controls to state their declaration scope. |
| 2026-12-12 | Sort and datatype lifetime | Retire lookup names and operators with their scope, preserve earlier terms and acknowledge explicit local mode. |
| 2026-12-12 | Constant and function lifetime | Retire active name bindings and filter historical model declarations at each query. |
| 2026-12-12 | Constant-array declaration guard | Preserve malformed source bindings for type checking and keep retired declarations visible to lifetime validation. |
| 2026-12-12 | Declaration identity groundwork | Test ID-preserving unbinding and document parser and model projection dependencies before adoption. |
| 2026-12-12 | Declaration scope matrix | Record 60 release observations across declaration kinds, stack transitions, options and model requests. |
| 2026-12-12 | `d68ac35c8` | Reuse leaf decompositions and poll model search. Compare 400 release pairs and 48 deadline probes. |

| 2026-12-12 | `6fccd241d` | Replay fallback membership models with active declaration IDs. Verify all 71 flipped proxies fail and compare 400 paired inputs. |

| 2026-12-12 | `c563ed481`, `b080f93fb` | Reject lexical capture by named subterms. Check 25 invalid and 24 legal scripts and measure bindings to depth 8,000. |

| 2026-12-12 | `8229af1d8` | Reject ambiguous assertion labels. Verify 20 direct and ordered core responses across two release wheels. |

| 2026-12-12 | `ef4413d5e`, `609146b52`, `08d5576b6`, `8549f9e4d` | Preserve array scopes at large depth, retract parser definitions, acknowledge global lifetime and drop whole definition levels. Compare 46,656 traces with full snapshots. |

| 2026-12-12 | `12dd15c07` | Confirm string cores independently of packing and refuse proofs after assumptions. Compare production to 20 prototype fixtures. |
| 2026-12-12 | `ab360f7e6` | Limit model completion and requests to declarations at the active check. Verify named and raw outputs and measure returned binding counts. |
| 2026-12-12 | `ebc27f46a` | Validate the full command sequence and declaration order on word recovery. Record 621 paired parses and 3320 timed fallback parses. |
| 2026-12-12 | `6691ee697` | Keep Python replay tied to the first SAT assignment and check Boolean membership definitions. |
| 2026-12-12 | `62a93a5cb`, `d66540f51` | Replay active string assertions on the returned words and distinguish source coverage from flat coverage in the benchmark and audit. |
