# Lane: solver-sessions — inputs and application semantics

<!-- plan-section: lane-status -->

**Solver review B (`WIP`, solver-sessions, 2026-12-12).** See [lane B evidence](../notes/solver-review-b.md). All seven previously unpaired string SAT paths pass source replay in two release runs. The 57 flat passes remain separate. All seven altered assignments failed. Python retains 151 paired replays and gains 24 on 400 pinned paths. Word recovery rejects all 288 negative command trials and preserves 252 controls. Model output now excludes later constants. Bounded string core checks reject the former invalid singleton. Production matches 64/106 prototype categories. The strict gate reports 42 gaps. Scoped definitions and array depth pass 42 release controls. The new one-second paired run retains 175 SAT replays, adds 30 and leaves 19 unavailable. Leaf polling removed both worker timeouts in a fresh pair with 206 shared SAT replays. Investigate deadline overshoot, retired declarations, instance06141 and unchecked UNSAT.

<!-- plan-section: landed-changes -->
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
