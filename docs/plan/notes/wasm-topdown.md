# WASM top-down implementation — 2026-12-11

The user replaced the earlier expansion objective with: **carefully and
comprehensively work top-down to implement all relevant axeyum functionality in
axeyum-wasm**. Existing validated work remains part of this objective. Completion
requires a capability/workflow audit and implemented, verified routes for all
relevant functionality; passing the current integration batch is not completion.

## Authoritative baseline

The initial inventory comes from actual Cargo metadata, the wasm32 normal
Cargo dependency graph, binding source and generated local package declarations.
External evidence is retained at `/var/tmp/axeyum-wasm-top-down-workspace-inventory-v3.json`
and `/var/tmp/axeyum-wasm-top-down-runtime-dependencies-v1.txt`. There are 27 workspace
packages and16 selected runtime providers. Native providers not selected include
EVM, machine/evidence, property, verification, search and scenarios; Python,
macros and benchmark packages require explicit relevance/portable-core review.
Compilation, linkage, exposed operations, and full native-feature support are
separate facts. No package is excluded merely because today's graph omits it.

The binding source has 12 free-function exports plus CnfSession. The first
inventory observer incorrectly stopped at the first cfg(test) attribute, which
can guard an import or helper; v2 corrected the scan and reconciled it with
actual JavaScript exports. The ignored local TypeScript file lacks CnfSession,
cnf_session_json and solve_cnf_json present in JavaScript. This is an observed
local bundle mismatch, not evidence about any published distribution. The
primary rebuild must replace both declaration files as well as JavaScript/WASM.

The imported CAS catalog has 57 top-level entries; several contain nested domains.
The historical CAS capability table provides 38overlapping area rows. The initial
checklist in `/var/tmp/axeyum-wasm-cas-area-exposure-checklist-v1.json` records 20
partial catalog mappings, 12unmapped rows, 3related paths needing function tracing,
2replay-only areas and 1then-isolated homology candidate. It does not measure a
percentage. The 40–60percent CAS-breadth estimate communicated to the user is an
unmeasured planning hypothesis; it is not a completion criterion or native API
coverage result. These dated observations precede this integration commit.

## Portability finding

`/var/tmp/axeyum-wasm-topdown-portability-v1.py` uses a fresh mutable NAS cache,
8GB/no-swap, locked offline wasm32 library checks for seven runtime-consumer
packages on unchanged candidate sources. It FAILED with four E0308 diagnostics:
search passes std::time::Instant to CNF APIs expecting web_time::Instant on
wasm32. Native compilation had passed. This establishes a target-specific type
boundary issue, not a mathematical defect or an invalid-certificate acceptance.
The failure, source frame, log and receipt are retained. Follow the existing
ADR-0017 clock policy, then rerun portability/native checks. Compilation alone
will not establish browser execution, thread/I/O suitability or API admission.

## Implementation order and evidence

1. Finish the reviewed normal-form/homology integration and full primary bundle.
2. Repair search clock portability and review other unselected runtime providers.
3. Map complete user workflows and native operation families, including model and
   evidence inspection, structured inputs, CAS and domain consumers. Record
   unsupported cases and reasoned relevance dispositions; do not substitute a
   syntactic public-function denominator for actual reachability.
4. Implement missing relevant contracts in dependency order after reviewing the
   foundational DAG and required ADRs. Admit decoding, native growth, retained
   output and replay cumulatively; preserve exact values and typed unknown.
5. Verify real wasm32 debug/release execution in Node/Chromium and relevant
   worker/UI paths, plus appropriate native controls and final-source gates.

The workspace-wide mappings remain incomplete. Current receipts are finite test
and replay evidence, not universal correctness or new kernel admission.

The [dated workspace inventory](../../research/11-design-review/2026-12-11-wasm-topdown-inventory.json) records the package baseline and explicit pending mappings. It is evidence, not a replacement for the generated plan.

## Search clock implementation — 2026-12-11

The isolated portability child of e7af2935f now follows ADR-0017: search
uses std::time::Instant on native targets and web_time::Instant on wasm32
through one private alias shared by harness, multiplicative-circuit and
certification timing. The initial four E0308 failures remain retained.
No checker algorithm or result semantics changed; target compilation, native
search tests and browser behavior still require their own evidence.

Primary e7af2935f post-integration hygiene exited0: generated trackers,
shape duplication, partition edges and kernel projection all reported current/ok.
Pinned inventories were explicitly n/a-empty; no overall aggregate pass inferred.
Clock implementation changes only target-specific imports and the existing
web-time workspace dependency edge; Cargo.lock changes by one dependency entry.
The implementation checkpoint is committed before validation; native and target
results remain pending and must be recorded separately.

## Search clock validation — 2026-12-11

Both controllers completed with exit0 on implementation4752e612c, source frame
b19653f228ce1cb6d88de62a00ab4ab21775132d6d18af8bc9e4ece9a7c97778.
The target check selected EVM, machine, machine-evidence, verify, property,
search, scenarios and axeyum-wasm together and reconciled all eight wasm32
library artifact records. Native release all-target Clippy passed; all152 search
library tests passed (zero failed/ignored), with binary listing and execution
populations equal. The retained binary SHA256 is
9d753f6dfce5741ea8a900fcd4bdbf6012ac15b6cc75908cc8eb1a18baa91d85.
External receipts: /var/tmp/axeyum-wasm-topdown-portability-v2-receipt.json and
/var/tmp/axeyum-wasm-search-clock-native-v1-receipt.json. Their source frame and
HEAD agree; neither establishes browser execution or new public APIs. The
original failed portability probe remains preserved. Full primary package
regeneration, runtime checks and aggregate gates remain pending.

## Workflow/provider map — 2026-12-11

The [workflow map](../../research/11-design-review/2026-12-11-wasm-workflow-map.md)
assigns roles to all27 workspace packages and orders remaining work from typed
problem construction through transformations, solving, evidence and domain
consumers. Python/macros/CLI are host adapters; their underlying capabilities
remain on the parity checklist rather than being excluded. This is a high-level
source review, not an operation-level reachability census or coverage percentage.
The next foundation is admitted typed IR construction/import and inspection;
query/planning/lowering and consumer contracts depend on it.
Primary source2bc4c6be3 remains frozen under complete package validation while
this map is prepared in an isolated child. No package/runtime pass inferred.

## Primary validation running — 2026-12-11

Primary2bc4c6be3 is frozen. Package controller
/var/tmp/axeyum-wasm-primary-package-v1.py (PID391967; exec83242) passed debug
wasm32 build, target Clippy and actual Node8715; Chromium/UI/release remain
pending. It preserves the old package and replaces every generated output,
including both declaration files, checking generated hashes and CNF API names.
Its mutable Cargo target is /var/tmp/axeyum-wasm-primary-package-target-v1;
never confuse this with older immutable archived-cache symlinks.
Postmerge hygiene exec6888 is still running the real constructed shape check;
no skip or pass inferred. Full actual just check controller
/var/tmp/axeyum-wasm-primary-aggregate-v2.py (exec93687) waits for package exit0,
then builds authentic kernel-test/benchmark prerequisites and runs the unchanged
aggregate. Earlier aggregate exit1 remains unresolved until actual new results.
The review /var/tmp/axeyum-wasm-typed-ir-boundary-review-v1.json retains source
hashes and ownership, expansion-admission, memo-invalidation and scoped-command
observations for the next typed IR contract; no new API is implemented by it.

## Typed term implementation checkpoint — 2026-12-11

ADR-5200 defines owned admitted DAGs before query/consumer extensions. The
isolated ir_json slice constructs Bool/BitVec primitives, variables, explicit
unary/binary operations, ite, extraction and concatenation; closed terms use
native memoized evaluation. Input indices name earlier request nodes, while
native canonical indices remain diagnostic. Exact full-width binary strings
preserve widths on both sides of128. Symbol dependencies remain unevaluated
unknown; no SAT/proof admission claim. Request bytes, nodes, width, depth and
cumulative bit/work estimates are checked before native construction. Oversized
input is declined before hashing. Five new ordinary host tests cover totality,
sharing/type distinctions, invalid references/literals, independent resource
populations, bit order and source binding. They are written, not yet run.
Native/target Clippy, nonzero host tests, admission controls, actual browser/Node
and full generated declarations remain required before this slice is validated.
Primary package and aggregate pins remain unchanged in the separate checkout.

## Primary package complete; typed-term test review — 2026-12-11

Primary2bc4c6be3 frame576e04b3740f5b055091800e1bf8193f286e5cb133be57e15b2e7f6736b08a50:
both actual profiles PASS Node8715/Chromium8715/UI372. Independent source,
14stage log/artifact and complete declaration-name reconciliation PASS;
installed release bytes match all four generated files. External audit:
/var/tmp/axeyum-wasm-primary-package-independent-v1-audit.json. Postmerge
hygiene0 includes real constructed shape and projection checks. Aggregate v2
has started authentic prerequisite builds, not yet an aggregate pass.

Typed-term ec1c44f24 frame97ac45bd3097b30756eac5dd354185cd8745e02d93bf224d64d801c04f83e8bc:
native all-target Clippy, five focused tests and all230 binding tests PASS,
zero failed/ignored; listing/event populations equal. Retained binary SHA256
c52b31127573e6777f8830c96a3cc720052adce7eb30ed80d15f494620cbb8a7.
Target all-target Clippy also PASS. Neither establishes actual WASM execution.

Review found the positive concat example's identical operands could not detect
an operand swap. This checkpoint changes only test bodies: unequal high/low
operands and distinct true/false conditional arms; production prefix unchanged.
No native engine defect was demonstrated. Runtime/control v1 waiters were
retired before work while native validation was still pending; exit1/retirement
receipts preserve their unstarted status, not pass/failure measurements.
External v2 cases add independent literal SHA256 comparisons and conditional
cases, with a pre-execution authority of3464 checks; v1 authority3454 retained.
Fresh v2 native/target, runtime and guard-controller scripts are prepared but
not yet launched at this checkpoint. No current corrected-test result inferred.

## Typed-term worker/UI checkpoint — 2026-12-11

A separate child of83a2d1203 preserves the native/runtime/control pins. It adds
the ir worker mode, a typed-term selector, narrow-wrap and129-bit examples,
fixed-admission/cancellation messaging and guide text. The external finite
3464-check module is copied byte-identically into scripts/wasm-ir-cases.mjs
and called by the existing shared Node/Chromium suite. Existing8715 +3464 gives
12179 expected checks; source-derived UI authority372 +2examples*(2busy/idle
+6semantic assertions) gives388 expected checks. Both are pre-execution counts.
Node syntax and both embedded HTML script syntax checks PASS. Native production,
Cargo and artifact inputs are unchanged from the compiled83a2d1203 parent;
validate this equality and actual copied debug/release bytes before replaying.
The parent's corrected native230/0/0 and target Clippy PASS; actual parent debug
passes8715 legacy+3464 typed in Node and Chromium and372 baseline UI. Release
and six ordinary admission controls remain pending. No new UI pass inferred.

## Typed IR/UI independent reconciliation; timeout hypothesis closed — 2026-12-11

Independent /var/tmp/axeyum-wasm-typed-ir-independent-v2-audit.json PASS:
83a native230 and all-target native/wasm32 Clippy; both actual profiles
Node8715+3464/Chromium8715+3464/UI372; all six resource guard deletions built
and ran one test, each killed1. Logs and seven control binaries retained.
UI9b2092c1b frame03ba45f0a4bfb7aec949045bc8dc0713848a9d0b3b961c5b99c85dd0ee5c763b
independently PASS both profiles Node12179/Chromium12179/UI388. Exact native
source and compiled-parent artifact hashes reconcile; this is actual new UI
execution on parent binaries, not a fresh Cargo build or deployment.

The suspected stale disabled-timeout problem is NOT present: the existing submit
whitelist already includes ir and normalizes its unused timeout to zero. An
attempted redundant patch matched no anchor and wrote nothing; no defect or fix
is claimed. This checkpoint only strengthens the two IR UI examples by carrying
an out-of-range disabled timeout and restoring the value after completion. The
388 assertion count is unchanged; actual replay on this test population pending.
The sibling native remainder issue is independently CONFIRMED by104pass/1fail;
its source correction has separate native/target/guard gates, still pending.
Older prototype runtime receipts do not validate the changed native semantics.

## Arithmetic exposure review: unverified remainder boundary — 2026-12-11

A separate child of83a2d1203 keeps the typed-term/runtime/control pins intact.
Before exposing Int/Real terms, review found a narrow evaluator boundary that
may panic rather than return the mathematically representable remainder. This
is a source-review hypothesis, not a demonstrated native defect. One ordinary
regression population adds signed divisors, zero convention and range-boundary
cases through native TermArena/eval. No production code is changed at this
checkpoint. The full native IR authority was104 tests; the new population adds
one. Require a genuine red full105-test run with exactly one failure before
calling the hypothesis confirmed; preserve the binary, listing and logs.
Wait for one of the two current8G typed-term consumers to finish before another
heavy job, retaining the one40G+two8G host envelope. Then correct only a confirmed
boundary, verify green fullIR, remove the guard in scratch and require one kill,
and run relevant final workspace/solver checks before integrating semantics.
No new arithmetic WASM route or kernel proof is established by this review.

## Native remainder boundary confirmed; correction written — 2026-12-11

Actual red41294aad5 frame053592b408a200e6a2b5860da3a3ae322fb702d832f0a97cf4b0f220a71f0c2e:
fullIR104passed/1failed/0ignored and105listed, with the new ordinary boundary
population the sole failure. The captured panic reports primitive remainder
overflow. Retained binary SHA256
055c7208cfbc779710aa287846a8aa70007215ccbdded9bfb1ba5577978ac023.
This confirms an availability defect on valid typed native input; no wrong
verdict, accepted invalid evidence or kernel admission was demonstrated.
The controller's0 means the expected red observation matched; Cargo exited101.

The correction returns the exact zero remainder for the unit negative divisor
before entering a primitive that can trap on its quotient. Existing chosen
zero-divisor completion stays explicit; comments now distinguish it from a
universal SMT-LIB identity. This is an existing-operator correction, with no
new WASM arithmetic route. Green full105-testIR, native/target Clippy and a
scratch deletion requiring exactly one test death remain pending. Final-source
workspace/solver/WASM gates must include this semantics correction; older
prototype runtime results do not validate the new native source.

## Joint component import — 2026-12-11

This checkpoint imports the verified worker/UI/test sources fromd89312903 and
native evaluator/test correction from01e3e0350. Every native crate/Cargo/artifact
input now exactly matches the native green frame9b829a4cc9301240edf090dc0b4a096ffdadbbf6f8bf5fa10935a59eea93b98a.
The copied files and both component audits are recorded in
/var/tmp/axeyum-wasm-typed-ir-joint-import-v1.json. Native105 and target IR Clippy
PASS; independent full105 baseline and104/1 guard mutant reconcile from raw logs,
retained binaries and listings. Original control-recorder exit1 remains preserved:
its final observer compared a tuple with a list after the actual one-test kill.
No source guard or required test count was relaxed; no rerun is invented.

UI d893 test population independently PASS both profiles12179/12179/388 against
exact compiled83a parent artifacts, including stale disabled-timeout input.
Inspection confirmed the handler already normalizes JSON-mode timeout; no UI
production defect was found. Those prototype artifacts do not include the native
remainder correction. Fresh joint native WASM binding and real both-profile
WASM/Node/Chromium/UI gates are required before this joint source is validated.
Full workspace/solver and genuine aggregate final-source gates remain pending.
Primary2bc4c6be3 continues its unchanged actual aggregate in another checkout;
no pass inferred until its terminal result. No push/deployment is authorized.

## Integer DAG extension checkpoint — 2026-12-11

A separate child of06f2f2ba9 keeps joint/native/aggregate pins unchanged.
ADR-5201 adds integer literals/variables, native checked unary arithmetic,
binary arithmetic and comparisons. Decimal strings preserve full magnitude;
preflight bounds literal parsing and closed value growth in the same storage/
work account as Bool/BV nodes. Symbol-dependent integer applications reserve
metadata only and remain unevaluated, without bounding mathematical domains.
The shape inference is factored from the cumulative admission loop; no budget
resets or separate per-sort allowances. Four ordinary tests are written for
signed/zero conventions, wide values/native declines, growth/malformed input,
and deep symbolic construction. They have not run. Conversions/Real/FP and
query interfaces remain pending. Native/target tests, new guard liveness and
updated real Node/Chromium/worker evidence are required before validation.


### Integer/BV crossing review, 2026-12-11

Source inspection suggests the wide-BV result detour can run before the
wide-integer operand guard. This is a hypothesis pending an ordinary native
regression. A single native unit now checks exact modular conversion for
positive/negative wide integers and narrow/wide output widths. No production
change or public conversion exposure is included in this checkpoint. Expected
full native IR population106; baseline105 remains the prior green result.


### Integer/BV candidate implementation checkpoint, 2026-12-11

Red snapshot41a7eb879 is immutable and queued in
/var/tmp/axeyum-wasm-integer-conversion-red-v1.py (exec50930). It expects
105pass/1fail with the single new regression death; no result is assumed.
Candidate implementation now moves wide-integer operand dispatch ahead of
wide-BV result dispatch and supplies exact signed-bit modular conversion for
the existing native operator. This implementation follows the contract; the
source concern remains a hypothesis until the isolated old-code test runs.

ADR-5202 adds int_to_bit_vector and bit_vector_to_integer request nodes,
max(source precision, output width) admission, canonical native outputs and
explicit reverse checked-range unknowns. Three new binding tests cover exact
bits, native declines/symbolic domains/type checking, and source-precision work
accounting. Expected native binding population237, native IR106. Source imports
integer UI5ce9 from committed bytes (six files, receipt in
/var/tmp/axeyum-wasm-integer-conversion-ui-import-v1.json). Independent new
conversion script has88width/value pairs times8 checks plus13 API boundaries
=717; combined actual-runtime expectation14272 and UI396. JavaScript syntax
checks pass; native/target/runtime and scratch guard controls remain required.
No deployment, kernel admission or full migration completion is claimed.


### Remaining BV builder candidate, 2026-12-11

Separate child of57305c8fb keeps every active source pin unchanged. Adds six
structural builders and seven overflow predicates through existing native
constructors. ADR-5203 accounts native expansion before construction: 16,384
native-node budget, peak internal precision, per-builder depth and allocation
upper bounds. Repeat cannot hide a long concat chain behind one request edge.
The pure native-dispatch match is extracted into Node::native; build still
runs the complete preflight before its first constructor. No evaluator added.

Six binding tests cover structural values/sharing, overflow sign/zero corners,
actual native allocation/depth versus bounds, pre-interning native admission,
and depth/internal-width refusal boundaries. Expected binding population243.
Independent3196 runtime assertions compare bit strings and mathematical BigInt
operations, with max-u32 rotations and resource/degenerate boundaries; combined
actual runtime expectation17468 and UI396. Syntax/static evidence only so far.
The native constructor inventory is generated from arena.rs into
docs/research/11-design-review/2026-12-11-wasm-bv-builder-map.json; its source
reachability counts are not a runtime percentage. Internal symbol namespaces
remain in the broader producer/rewrite/model mapping obligation.

Integer baseline actual debug13555 Node/Chromium and396UI now PASS. Release
and integer growth controls continue. Conversion native/red/guard/runtime
chains remain live/queued, preserving the one40G plus two8G ceiling. Main
actual aggregate continues; no terminal green or migration completion claim.

Peak builder precision and output precision are recorded separately: full
input cost is charged at the crossing/comparison itself, while consumers of
a narrowed BV or Boolean result use its result precision. Two ordinary
positive cases (4096-bit source narrowed/compared, then100fold one-bit repeat)
prevent an unnecessarily inherited width refusal; native and independent JS
cases are written, execution remains pending.


### Promoted rational observation review, 2026-12-11

Before typed Real exposure, two ordinary native regressions check floor and
integrality over promoted rational constants, negative fractions and canonical
demotion. Source inspection suggests narrow numerator/denominator accessors
can reject these values. This is a hypothesis until the isolated old-code
regression runs. No production change or typed Real exposure at this checkpoint.
Expected native IR population108; old positive106 remains the prior result.
Shared Rational promotion pool and native checked arithmetic remain explicit
contracts rather than a promise of global arbitrary-precision arithmetic.


### Rational Real candidate implementation, 2026-12-11

Isolated red1db35c1e2 observed106pass/2fail among108listed tests, with floor
and integrality failing on promoted rational constants. This is an availability
finding, not a wrong verdict/evidence finding. Native correction uses exact
component access and canonical WideInt flooring, retaining the small fast path.
ADR-5204 adds rational Real literal/variable nodes, four unary and eight binary
operations, canonical exact fraction output and native pool-capacity unknowns.
Separate numerator/denominator raw intermediate charges precede normalization
and checked-output bound capping. Symbolic domains remain unrestricted and
unevaluated. Integer-to-real native wide-input declines remain explicit.

Six binding tests target normalization/arithmetic, exact promoted observations,
checked declines/native zero completion, symbolic/type behavior, both-component
admission before gcd cancellation, and injected promotion refusal without
exhausting global state. Expected binding population249, native IR108. New
3566 independent rational assertions yield combined runtime expectation21034.
An ordinary rational worker example adds8UI assertions, expectation404. Syntax
and static population checks are required; actual validation is still pending.

Integer5ce9 now passes both profiles13555 Node/Chromium and396UI; independent
source/native234/fourteen-runtime-stage/binary/artifact/growth-control audit
PASS in /var/tmp/axeyum-wasm-typed-integer-independent-v1-audit.json. Conversion
correction573 coreIR106,integration83,widefuzz2 andIRClippy PASS; full binding
gates run separately. BVb4b8cc59c remains frozen under its queued validation.

Resource scheduling review verified the actual common semaphore: main just
PID437055 holds /var/tmp/axeyum-cargo.lock.1 and inherits SLOT_HELD=1; additional
wrapped Cargo jobs all use the same three-slot files with8G/swap0 scopes.
Thus real regression builds can use an otherwise free slot without introducing
a third8G Cargo job. Existing source/cache dependencies are still preserved.
Main40G plus at most two8G heavy Cargo jobs remains the ceiling; observation
timeouts do not authorize restarting any live process.

Static reconciliation caught an initial text-edit error at6e4ef8f1e: the eight
Real binary names were inserted into a BV footprint test loop instead of
Binary::NAMES. No Real execution result was claimed. The follow-up restores
the BV-only population and places the real names in the advertised list.
Static validation now also derives serialized operator names from the Rust
enum declarations, so agreement between two incomplete name lists cannot pass.
Conversion573 native full237 and all-target Clippy now PASS; actual runtime
and its admission-control chains continue on their own pinned source.


### Typed query planning/replay review, 2026-12-11

Next workflow constructs native Query scopes, assertions, assumptions and
full/support/exact plans with original source provenance. Replay must enforce
all original terms, even when a plan drops some, and must separately admit
assigned values and resulting arithmetic before native evaluation. Structured
solver/search and broader evidence/model projection remain required follow-ups.
A native regression checks promoted rational structural keys across canonical
values and allocation noise. Source inspection suggests narrowing accessors
can fail during fingerprinting; this is a hypothesis until isolated execution.


### Query candidate and stale-artifact correction, 2026-12-11

Native key regressionb9bc2beb4 observed7pass/1fail among8listed tests; promoted
rational fingerprinting failed. Repair preserves the small encoding and hashes
wide normalized signed components with a separate tag and explicit lengths.
New query_json reuses owned IR construction, an exhaustive reference walker
and the shared resource ledger. Native Query scopes/roles and all planning
policies retain source provenance. Replay checks all originals with complete
explicit scalar assignments and native rational division choices. Live assigned
bounds precede evaluation, including wide division quotients; unused symbolic
subgraphs do not acquire artificial evaluation charges. Canonical source SHA
and raw request SHA have distinct scopes. Seven new binding tests plus402
independent runtime assertions; expectedquery8/binding256, runtime21436, UI422.
Structured solving and broader model/evidence projection remain required next.

Two old shared-cache artifacts disproved source validation: conversion release
was byte-identical to earlier integer5ce9 WASM (11 rather than13 node variants),
and BV focused invocation ran0 tests/237filtered using the exact conversion237
binary. Evidence retained in /var/tmp/axeyum-wasm-stale-artifact-observation-v1.json
and NAS retained-stale-builds. Those failures remain failures; they are build
artifact mismatches, not demonstrated engine failures. Future caches are private
per worktree/source. Same-source private-cache reuse requires unchanged full
source hashes. Obsolete standalone BV/conversion v1 runs are superseded by
combined current-source gates, without retrospective pass claims.

Rational a6 full249 and native Clippy PASS; rawIR108/integration83/fuzz2 PASS.
Denominator guard baseline249/mutant248+1 PASS. Debug actual21034 Node/Chromium
passed, and playground itself passed406; the observer rejected its erroneous
404 expectation. Correct count is396parent +8explicit +2shared busy/idle=406.
Original failure/authority retained; v2 uses corrected source-derived authority
and unchanged a6 private target. New query UI adds2*(6explicit+2shared)=16,
so its preexecution expectation is422. Final integrated query controls must
check original replay and inherited IR native-node/conversion/component guards
on the actual256-test source. Primary actual aggregate is now in fact replay.

The scalar fixture derives its required kind set from query capabilities, and
static validation reconciles that set against the literal enum. A new admitted
kind cannot silently leave the test named all admitted sorts with a blind spot.

Query43a8 native query8 and query Clippy PASS. WASM Clippy rejected two
collapsible-if statements before binding tests; dependent runtime and controls
stopped without execution. Both conditionals are collapsed in the followup;
failed v1 receipts remain preserved and revised-source gates are required.

Structured model projection review: native Model division interpretation keys
still call narrowing rational component accessors. This is a source hypothesis
until the new ordinary model regression executes. The regression includes a
small positive round trip, promoted numerator and denominator interpretations,
replacement, deterministic component order and assignment conversion. It does
not construct mathematical certificates or assert a wrong verdict.

Rational a6 runtime v2 completed both profiles with21034 Node,21034 Chromium
and406 playground checks each. Independent audit reconciles all14 stage exits,
source hashes, generated packages/declarations, native IR108/integration83/
fuzz2/bindings249 and denominator control249baseline/248+1mutant. Finite evidence
only; the old404 observer rejection remains preserved.

Model interpretation key followup: red source260143783 is snapshotted and the
no-default-features model test population is running. The candidate comparator
uses the unchanged i128 pair order for small values and exact BigInt component
order for promoted values; no pool ID or narrowing. This is not yet a measured
repair or wrong-verdict finding. Full native solver/workspace, final-source
WASM integration and progress-frontier gates remain required.

Structured search candidate (ADR-5210) exposes native scalar dispatch on full,
support and exact plans. Native models project borrowed values through bounded
literal serialization, canonical source-variable nodes and division choices;
only independently constructed, re-admitted original replay publishes SAT.
Subset UNSAT is an original-conjunction native verdict, without proof export
or kernel admission. Limits include cooperative timeout and native/CDCL/CNF
ceilings; external cancellation remains worker termination. Rational component
bit metadata reads the shared pool without cloning a conversion value.

Five new binding tests cover all four scalar kinds plus129-bit BV search,
original inconsistency, aliases/provenance, explicit limits/source association,
interpretation preservation, absent-model dependencies and component admission.
The existing original-replay negative test also rejects a sliced empty-search
candidate for a false original. Shared actual-runtime additions derive296
assertions, total21732; one additional UI example derives430 assertions.
These are preexecution expectations, not results.

Model-key red260143783 completed:1passed/1failed/2listed, ordinary promoted-key
panic. Corrected8612 full-profile library Clippy passed; model2 still compiling.
Minimal-profile Clippy rejected unused symbols in v1, so that failure remains
preserved and does not constitute a green native repair gate. Query c98 native
query8/Clippy passed; binding tests and downstream actual WASM/controls remain
running. Primary aggregate remains in fact-evidence replay.

Followup review for complete native model projection identifies algebraic Real
values as a remaining distinction. Untrusted incoming algebraic descriptions
need unique-root verification plus shared coefficient/storage/work admission;
the native convenience constructor relies on caller-established root isolation.
No new algebraic wire or certificate payload is introduced here.

Two ordinary native regressions test the source hypothesis that algebraic
convenience conversion narrows promoted rational components. They use exact
rational lifts and a genuine degree-one root with promoted interval metadata;
no invalid mathematical certificate is constructed. Results are pending. The
typed-API guide documents existing construction, planning, replay and the search
candidate, its exact encodings, source association, model distinctions and
admission/cancellation contract, without claiming migration completeness.

Query c98 query8/bindings256/focused7/Clippy PASS and actual debug Node21436
PASS; browser/release and controls remain running. Structured37b IR109/83/2,
query8 and all-target binding Clippy PASS; full261/runtime21732/430UI pending.
Native model-key8612 independent repair audit PASS (old1positive/1panic,
corrected2passing plus full-profile Clippy); full final-source gates remain.

Algebraic bridge repair candidate uses the shared exact rational value for
small-polynomial interval conversion, rational lifting and rational comparison.
Negation occurs in BigInt, preserving the smallest i128 numerator as well as
promoted components. The native constructor's caller-isolated root invariant
is unchanged; no untrusted algebraic wire is introduced. Old641d7e260 snapshot
contains two regressions; the corrected source also checks rational comparison
for the genuine lifted values. Old and corrected execution remain pending.

Integrated the committed query fixture correction from03704ce9e: empty exact
targets use the native full-plan fallback, while a nonempty unmatched target
genuinely omits conjuncts. The regression asserts actual kept/dropped terms
before requiring original-model rejection. Native37b's260pass/1fail source,
logs and261-listed binary remain retained; no wrong verdict was observed. Four
new runtime assertions derive300 search/21736 combined checks; UI stays430.

Algebraic native v1 Clippy rejected an i128 conversion helper that became
unused outside tests after removing narrowing. It is now cfg(test), with no
warning suppression. Borrowed interval_ref metadata supports size admission
before cloning; owned interval_big delegates to it. The genuine linear-root
conversion regression checks the borrowed endpoints, while other cases retain
owned interval checks. Native constructor documentation now admits exact
Rational bounds. The old109positive/2panic audit passed independently; repaired
IR111/integration83/fuzz2 verification remains required. No algebraic wire or
unique-root trust change is claimed.

### Prior complete lane text before consolidation

# Lane: wasm-topdown — implement all relevant WASM workflows

<!-- plan-section: lane-status -->

**Top-down WASM implementation (`WIP`, 2026-12-11; user-directed).**
All27 providers have roles; operation reachability and family coverage remain
incomplete. CAS57 top-level entries are a partial catalog, not a percentage.
Primary2bc package8715 Node/Chromium and372UI PASS both profiles. Search clock
integrated; eight target libraries compile and152 native search tests PASS.
Actual primary just check advanced past LRA binding into fact-evidence replay;
no terminal aggregate or final-source workspace/solver pass is claimed.
Fresh joint06f native230 and both profiles12179 Node/Chromium plus388UI PASS.
Integer0e809/5ce9 native234 and both profiles13555 Node/Chromium plus396UI PASS;
independent source/log/binary/artifact and growth-control audits PASS.
Conversion573 native237, IR106/integration83/fuzz2 and Clippy PASS; debug
14272 Node/Chromium PASS. Its release v1 artifact is byte-identical to old
integer11-node WASM; BV v1 focused tests reused old237 binary and ran0 tests.
Failed receipts retained. Standalone v1 jobs are superseded by combined-source
validation; cross-worktree shared-cache exits are invalid source evidence.
Rational a6 native249, IR108/integration83/fuzz2 and Clippy PASS; denominator
guard249 baseline/248+1 mutant PASS. Both profiles21034 Node/Chromium and406UI
PASS; independent native/source/log/binary/artifact/control audit PASS. Original
v1 observer404/actual406 failure is retained; corrected v2 passed unchanged a6.
Query c98 native query8 and native binding all-target Clippy PASS; focused7/full256 PASS. Actual debug21436 Node/Chromium plus422UI PASS; release
and controls are running in the frozen query worktree.
Structured scalar search candidate is now written separately: native dispatch,
source-owned model values/aliases, complete rational interpretations, borrowed
value-size admission and full original replay before SAT publication. Search
ceilings and cooperative deadlines are explicit; native UNSAT is not proof
export or kernel admission. Five new binding tests and296 shared runtime
assertions are written; native IR109/integration83/fuzz2/query8 and all-target binding Clippy PASS;
first structured run260pass/1fail exposed an empty-target test-premise error.
Corrected genuine slicing from03704 is integrated;261/21736/430UI pending. Model-key repair8612
focused2/full-profile Clippy and independent audit PASS. Algebraic convenience
conversion narrowing is under two new native regressions on a pinned old
snapshot. Exact BigRational endpoint/lift/comparison repairs are written;
old regression audit confirms109positive/2panics. Corrected-source Clippy
stopped on a test-only helper left unused; cfg(test) cleanup and borrowed
algebraic interval metadata are written. IR111 verification remains pending.
Minimal-profile Clippy v1 rejected unused code; its failure remains preserved.
Typed API guide now documents source ownership, model replay and ceilings.
Other typed sorts, complete model/evidence projection, rewrites/lowering,
kernel, CAS and consumer workflows remain in the full goal. No deployment or
completion claim. [Inventory, evidence and next steps](../notes/wasm-topdown.md).

Main2bc aggregate exit1 is preserved. Focused diagnostics grouped11 failures
into five commands: native import replay passed; the Lean axiom audit lacked
Lean; category/algebra suites passed41/51 tests but expected29/18, with doubled
backslashes in a single-quoted grep expression; barber returned its expected
certified UNSAT with an added trusted=0 field. The10 predicate corrections keep
strict nonzero counts, add zero-ignored checks and literal-dot matching, and
require trusted=0 explicitly. Formal statements and epistemic statuses are
unchanged. They are output-predicate repairs, not new proofs or a ledger pass.
Three timeouts and2577 unreached facts still require replay. Pinned host Lean
setup uses official archive SHA256 and the project's toolchain commit pin.

Structured native V2 had all seven stages exit0 and261 passing tests, then its
observer compared the crate path to the workspace root. V3 reconciles unchanged
source/logs/binaries/populations and the actual root/crates/axeyum-wasm path;
no test was rerun to correct that observer. Its failed V2 exit remains preserved.
The first guard runner stopped before testing after a broad count replacement
renamed sha256; V4 corrects the helper/keys and self-checks hashing on startup.
No product-code or test expectation was relaxed.

Query c98 actual runtime completed both profiles with21436 Node,21436 Chromium
and422 UI each; independent source/log/binary/artifact/control audit PASS.
Pinned Lean4.30/toolchain commit, Mathlib and exporter provisioning completed;
real Bool.and_comm source axiom audit checked one declaration with zero failures.
No no-Lean skip was set. Broad gate runner v1/v2 stopped before testing on a
tracked directory symlink: corpus/public is mode120000, not a submodule. Its
replacement must fingerprint the link and actual external corpus contents.
The catalog was regenerated after the new archival note became git-tracked.

## 2026-12-11 — admitted arbitrary-precision root foundation and comparison

Structured-search03704 validation is complete: actual debug and release each
21736 Node checks,21736 Chromium checks and430 playground checks; seven isolated
controls each killed exactly one intended test among261. Independent audit:
`/var/tmp/axeyum-wasm-structured-search-independent-v4-audit.json`.

ADR5220 and commits a072c465d/0dc900b23/8aa712725 add request-wide bignum-root
admission and a checked native algebraic constructor. The legacy and admitted
routes share derivative/division/GCD/squarefree/Sturm/Horner bodies. Admission
precedes numeric copies, vector slots and predicted numerator/denominator growth;
logical work and nominal storage are cumulative, not hard heap/time guarantees.
The constructor independently counts exactly one distinct open-interval root,
checks the native endpoint bracket and admits the owned payload. Budgeted exact
rational comparison rechecks isolation and shares cumulative bisections across
calls. It preserves promoted components and supplies no ordering on exhaustion.
Squarefree-copy trimming was restored to preserve the old private helper contract;
no wrong native verdict was observed. Legacy fixed-shape resource claims were
clarified. Algebraic field/resultant work and complete original replay are still
required before enabling an algebraic WASM wire.

Final code frame8aa712725aeb6f6ceccec4e5feaa2769b8788bd5:125 IR unit tests and
all seven integration suites115 PASS (83 IR,2 wide fuzz,6 datatype,13 algebraic
field,7 bignum field,2 machine determinant,2 bignum determinant); all-target
release Clippy PASS. Two isolated endpoint/refinement controls each produce
exactly one named death among125. Independent native/control audit PASS:
`/var/tmp/axeyum-wasm-admitted-root-independent-v2-audit.json`.
Actual wasm32 release IR library build and target Clippy PASS; independent
artifact audit `/var/tmp/axeyum-wasm-admitted-root-portable-independent-v1-audit.json`.
This is IR portability evidence, not a new exported algebraic API, final binding
runtime validation, theorem admission or full migration claim. Prior0dc frame121
and one endpoint control also passed; retained receipts preserve both frames.

On the separate frozen aac2125bf integration root, core-gates-v3 built and ran
2011 full-profile release solver tests with2011passed/0failed/0ignored, exit0.
Workspace/front-door/frontier and repaired fact predicates remain in progress.
Those broad gates predate the new shared arithmetic changes and do not validate
8aa. The main2bc aggregate/whole-ledger failures,3timeouts and2577unreached facts
remain uncleared. Host Lean provisioning and the real Bool.and_comm audit passed
without a no-Lean skip. No integration merge or push has occurred.

Next: complete broad gates without mutating their frozen root; admit algebraic
sign/refinement/field/resultant operations and full original replay; complete
other typed sorts/model/evidence projection and the remaining provider roles.
Fresh handoffs live under `/var/tmp/axeyum-wasm-active-handoff-2026-12-11-v*.json`.

## 2026-12-11 — admitted polynomial signs and determinant foundation

Code72c027bc3 adds admitted polynomial sign analysis to `RealAlgebraic`.
Construction, comparison and signs now share defining-interval validation;
comparison and sign refinement share midpoint admission. A polynomial GCD with
one root in the independently isolated defining bracket establishes exact zero,
including a proper common factor. A nonzero endpoint sign is accepted only
alongside an exact zero open-interval query-root count; otherwise bounded
refinement or exact rational midpoint evaluation is required. This is computed
analysis, not kernel admission. Four new regressions cover genuine algebraic
values, promoted coefficients, common-factor zero and72 finite linear sign/grid
comparisons with an independent integer-square reference. The grid is finite
sample evidence. All129 unit/integration115/Clippy/portable IR and two guard
controls passed; combined independent audit:
`/var/tmp/axeyum-wasm-admitted-root-independent-v3-audit.json`.

Code0f16f51e9d88158b81380e35619fa9b0d1465929 shares the exact polynomial-entry
determinant body between native and admitted callers. It admits matrix dimension,
workspace slots, Horner entry evaluation, Bareiss arithmetic and interpolation
copies/products/divisions before execution. The independent Leibniz determinant
remains separate. Ordinary polynomial, fractional, singular and promoted matrices
are covered, together with dimension/work/storage/growth refusals. Final result:
IR132, all seven integration suites115 (83+2+6+13+7+2+2), all-target Clippy and
actual wasm32 release IR build/target Clippy PASS. Three isolated controls
(endpoint exclusion, cumulative refinement, matrix dimension) each kill exactly
one intended test among132. The combined independent audit checks source/log/
binary populations, exact mutation hashes and portable artifacts:
`/var/tmp/axeyum-wasm-admitted-root-independent-v5-audit.json`.
The earlier independent-v4 observer was cancelled before auditing after static
review found that its namespace filter omitted the new determinant test module.
V5 independently requires the exact three new names, preserving all measurements.
No full exported algebraic WASM route or final binding/runtime pass is claimed.

The broad integration root remains frozen at aac2125bf. Core-gates-v3 built the
workspace successfully, then its direct proc-macro test listing failed to locate
Rust's shared standard library. This was a runner environment failure after build,
not a product test failure. Core-gates-v4 verifies identical tracked/external
sources, preserves v3's2011 full-profile release solver pass and successful build,
sets the Rust dynamic library path and resumes actual workspace execution without
repeating the solver tests. CAS2344passed/11ignored was observed; the whole
workspace remains running and is not claimed green. Front-door/frontier, repaired
fact predicates and aggregate/whole-ledger clearance remain outstanding. The
integration branch predates the newer shared arithmetic and does not validate it.

Next general field work is source-reviewed in
`/var/tmp/axeyum-wasm-admitted-field-implementation-plan-v1.json`: admit bivariate
construction, Sylvester allocation, integer denominator normalization and the
complete resultant/isolation path under one context, retaining rational-collapse
and zero-product paths. Add admitted native neg/add/mul, then admit original
model replay and conversion/output before enabling algebraic WASM models.
Other typed sorts, evidence, rewrites/lowering, kernel, CAS and consumer roles
remain part of the full active goal. No merge, push or deployment occurred.

## 2026-12-11 — full admitted algebraic field operations

Commits eb802431a and08a51b8d1 implement general admitted negation/addition/
multiplication. Native and admitted sum/product callers now share bivariate
substitution/homogenization, Sylvester allocation, denominator LCM clearing,
integer multiplication/exact division, resultant squarefree work and result-root
isolation. Dimension admission precedes dense construction. All copies, endpoint
operations, products/comparisons and refinements share one mutable allowance;
native legacy calls retain their caller-isolation contract and structural/round
guards. Admitted operands are independently checked. Exact rational collapse,
negative scaling and genuine zero products remain supported. Negation checks
input/output isolation; the result payload is admitted before native wrapping.
No algebraic model wire is enabled by these native APIs alone.

The first v5 Clippy run stopped before tests on two borrowed-view pass-by-value
lints. Input contains only references and now derives Copy/Clone. V6 invalidates
only this private same-worktree IR cache's fingerprints, records the exact source
delta, and actually rebuilds the changed package. Code frame
08a51b8d1ed25faa6f1b4be4f788a8b1b112efcd passes138 unit tests, all seven IR
integration suites115, all-target release Clippy, actual wasm32 IR release build
and target Clippy. Six new genuine value/resource tests cover general irrational
results, rational collapse in either operand order, negative scaling, zero
product collapse, promoted rational operands, cumulative work and exact admitted
denominator clearing. Existing field/determinant differential suites also pass.
Four isolated controls each kill exactly one named test among138: endpoint
exclusion, cumulative refinement, matrix dimension and the genuine zero-product
path. Combined independent source/log/binary/population/mutation/portable audit:
`/var/tmp/axeyum-wasm-admitted-field-independent-v7-audit.json` (includes v6 and
its three controls, plus the independently audited fourth control). Historical
failed Clippy output is retained. No full latest-source solver/workspace,
final binding/runtime, kernel proof or whole-migration pass is claimed.

The separate aac integration branch stays frozen under core-gates-v4, PID788896.
Its2011 full-profile release solver tests passed on the older source. Actual
workspace execution has advanced through CAS2344passed/11ignored, FP and into
kernel tests. The entire workspace and later front-door/frontier/repaired fact
commands remain unfinished. The older integration frame does not validate the
new shared field bodies. Main aggregate/whole-ledger failures remain uncleared.

Next boundary: admitted original-query replay, including value copies, exact
rational lift/collapse, numeric real equality and model-key congruence. Source
review is saved in `/var/tmp/axeyum-wasm-algebraic-replay-boundary-review-v2.json`;
contract draft `/var/tmp/axeyum-wasm-real-equality-contract-draft.md`. The evaluator
currently narrows coefficients when normalizing a linear algebraic result and
uses representation equality for values; interval overlap alone does not prove
that two brackets share a root. These are source concerns/hypotheses to resolve
before exposure, not observed wrong verdicts or certificate acceptance findings.
No forged certificate, trigger construction or operational reproduction is supplied.
Full typed sorts/evidence/rewrites/lowering/kernel/CAS/consumer migration remains
active. No merge, push or deployment occurred.

### 2026-12-11: shared scalar evaluator admission

Numeric independent-v8 PASS for 4a32e49157913f7380d1802dd77a36b5b347dbbb:
144unit/115integration/Clippy, wasm32 build/Clippy and four guard controls.
Receipt: `/var/tmp/axeyum-wasm-admitted-root-independent-v8-audit.json`.
New `eval_scalar_admitted` shares the iterative native evaluator body and one
budget for traversal, memo/operand storage, copies and numeric operations.
Assignment values are borrowed before admission. Model rational division-at-zero
is preserved. ADR5240 records ground scalar scope. All-target release check PASS;
five focused tests running; full regression/controls/target/runtime pending.
Older core-gates-v4 kernel PID809272 confirmed live with advancing CPU time.

Focused scalar suite v2:5 passed/0 failed/0 ignored. V1 retained four passes and
one expected-representation failure: product was an exact algebraic value of2,
not a linear rational representation. V2 tests numeric equality to2. Logs:
`/var/tmp/axeyum-wasm-scalar-admission-v{1,2}-tests.log`. No wrong numeric result
was observed. All-target cargo check v1 passed. Broader gates remain required.

Scalar admission78f: native regression144unit/120integration PASS and actual
wasm32 build PASS. Native/target Clippy each stopped on single-match-else and
duplicate match-arm style findings. Fixes preserve operations; reruns required.
Four ordinary scalar controls drafted for assignment sort, precision/work/storage.

Scalar e0d: native144unit/120integration/Clippy independently reconciled to
nine executable listings, log events and unchanged source hashes. Actual wasm32
IR release build/Clippy PASS. Native audit:
`/var/tmp/axeyum-wasm-scalar-admission-v4-native-audit.json`; target audit:
`/var/tmp/axeyum-wasm-scalar-admission-portable-v2-audit.json`. Four isolated
assignment-sort/precision/work/storage controls each kill exactly one of five
tests; `/var/tmp/axeyum-wasm-scalar-admission-controls-v1-receipt.json`.
New QueryPlan::replay_original_admitted shares one allowance across all original
terms and reuses native result handling. Two tests cover cumulative assertion/
assumption allowance and a false omitted conjunct. Checks pending.

Query admitted replay checks:8unit/2integration PASS, all-target release Clippy
PASS, actual wasm32 query release build/Clippy PASS. V1 only ran the eight
existing tests because the new test directory was absent; V2 includes both new
tests. Logs `/var/tmp/axeyum-wasm-query-admitted-v2-tests.log`, native Clippy v1
and portable-v1. Source review before binding integration found integer pow2
needs a specific predicted result width in generic evaluator admission; this
is a pending admission-estimate correction, not an observed wrong verdict.

Integer pow2 admission now predicts exponent+1 result bits for native supported
nonnegative exponents and zero for negative exponents. A direct policy test
checks refusal before operation work, plus adequate-budget/negative controls.
Native145unit/120integration/Clippy PASS; wasm32 query build/Clippy PASS. Logs:
`/var/tmp/axeyum-wasm-scalar-pow2-v1-*` and `...-portable-v1-*`. Guard mutation
and independent population reconciliation remain pending for this increment.

Structured query binding now uses one native numeric allowance for literal
binding evaluation, division-choice evaluation and original-query replay.
Capabilities publish evaluation limits; replay publishes logical usage.
Admission-limited literal evaluation maps to unknown, and original-term
failures preserve existing provenance. Request preflight remains in place.
Full native binding suite is running with a fresh private8G build target:
`/var/tmp/axeyum-wasm-query-admitted-bindings-v1-tests.log` (session17604).
No new algebraic model wire, browser package, runtime or full migration claim.

### 2026-12-11: admitted decimal boundary conversion

New worktree `/nas3/data/axeyum/worktrees/wasm-algebraic-wire-2026-12-11` from e1a
keeps prior native binding and query/pow2 control input frames unchanged.
Budget methods parse integer decimals, low-first coefficient vectors and exact
rational endpoints. Four bits/digit admits scans and big-number conversion;
vector dimensions/slots precede growth; rational normalization uses the shared
Arithmetic admission. Three tests cover exact values, cumulative resource
refusal and dimension/slot limits. Compilation/regression/target checks queued.
This is conversion groundwork, not an enabled algebraic model wire.
Prior binding session17604 and query/pow2 session80526 remain active; old broad
core-gates-v4 kernel809272 remains active on its separate frozen source frame.

Decimal input d322: Clippy PASS;148IRunit/120IRintegration/8queryunit/2query
integration PASS, all nonzero. Logs `/var/tmp/axeyum-wasm-decimal-admission-v1-*`.
Query/pow2 controls e1a terminal PASS, three exactly-one-death reports:
`/var/tmp/axeyum-wasm-query-pow2-controls-v1-receipt.json`.
Admitted exact decimal formatting now borrows components, reserves conversion
work/string storage and coefficient-vector dimensions before output growth.
Two tests cover promoted exact roundtrip and ordinary resource refusal. Initial
Clippy stopped on a test-only unnecessary clone, corrected to slice::from_ref;
v2 native validation running (session75344). Target and guard checks pending.
Design continuation outside repo: `/var/tmp/axeyum-wasm-algebraic-wire-next-design.md`
(proposed, not completed). Prior binding native session17604 remains live.

Decimal output107089: native150IRunit/120integration/8queryunit/2query
integration and all-target Clippy PASS. Eleven executable listings reconcile
with280 unique per-binary test events; current Rust source is clean and hashed.
Audit `/var/tmp/axeyum-wasm-decimal-format-v2-native-audit.json`; source inventory
`/var/tmp/axeyum-wasm-decimal-format-sources.json`. Actual wasm32 query target
build/Clippy session86314 remains running. No conversion guard or runtime claim.
Status detail archived with archive-plan-status.process scoped to this lane;
status is again below3000 bytes, with all moved text retained in notes100.

### 2026-12-11: request-entry numeric budget

Decimal output native150IRunit/120integration/10query/Clippy and actual wasm32
query build/Clippy PASS. Portable logs `...decimal-format-portable-v1-*`.
Structured query execute now initializes numeric admission once and delegates
to execute_in with a borrowed allowance. Solver run returns to execute_in using
that same allowance. Existing scalar projection metadata admission remains
separate; algebraic descriptor projection remains to implement. One ordinary
true-query test checks exhausted caller allowance returns unknown and an
adequate allowance verifies. Fresh native binding compilation (--lib --tests)
session75133 is running; no test execution claim. Older e1a full native binding
session17604 is still compiling its own frozen source frame.

Request budget c285: native binding --lib --tests cargo check PASS, exit0;
`/var/tmp/axeyum-wasm-query-budget-thread-v1-check.log`. This is compilation
only. Dev all-target Clippy followed by full native binding tests session44700
is active in the same private target; Rust source remains frozen. Expected
binding test population is prior261 plus one new exhaustion test, to measure
from the executable rather than assume. Latest root descriptor and browser
work remain pending. Older e1a release binding suite is still compiling.

### 2026-12-11: algebraic model wire implementation

New isolated worktree wasm-algebraic-model-wire from219b0a769 leaves older
binding gate inputs fixed. AlgebraicReal descriptors are parsed/normalized under
the native allowance and independently checked by new_big_admitted. Native
projection rechecks descriptors before formatting borrowed exact components.
Metadata bounds coefficient count/components/total model bits. Explicit binding
positions and division_start avoid fake DAG constants. assigned_shapes now
tracks deferred algebraic dependencies; numeric bounds remain rational-only,
while shared native evaluation admits actual root operations. Full original
assertion/assumption closure remains required.
Four new tests: genuine root exact roundtrip, ordinary projection resource
refusal, mixed algebraic/scalar/division positions, and native x²=2 model search
with projected original replay. Existing all-kind test now includes the new kind.
Native binding --lib --tests cargo check session2952 running in a fresh private
8G target. No compilation/execution pass yet. Prior source Clippy is terminal
PASS; prior binding test jobs remain live on their frozen roots.

Algebraic wire compile v1 stopped on two E0308 errors at one division-bound
lookup that still expected Node instead of Option<Node>. Added Option::as_ref
flatten in that scalar-only path; v2 binding lib/tests cargo check PASS. Initial
log retained `/var/tmp/axeyum-wasm-algebraic-model-wire-v1-check.log`; corrected
log `...-v2-check.log`. New-source Clippy session29297 is running; runtime not yet
executed. Previous frozen e1a release binding suite terminal261passed/0failed/
0ignored, and c285 dev suite262passed/0failed/0ignored. Their source frames
predate algebraic model wire; listings/source reconciliation remains pending.

Algebraic model wire eeb: native --lib --tests cargo check PASS and all-target
dev Clippy PASS. Full native binding test session47844 running in the same
private cache; `/var/tmp/axeyum-wasm-algebraic-model-wire-v1-tests.log`. Expected
base262 plus four new tests will be measured from the binary. Real browser
package, conversion/wire negative controls and final-source broad gates remain
required. README clarifies aggregate/function values are outside this schema.

### 2026-12-11: algebraic model gate and baseline audit

Both prior binding populations reconcile to executable listings and events:
261 and262 tests, exact difference is the request-allowance exhaustion test.
Executables retained on NAS; clean post-run source inventories retained. Audit:
`/var/tmp/axeyum-wasm-binding-baselines-independent-v1-audit.json`. This is prior
source evidence, not a pass for the algebraic model wire.
Current native binding test session47844 is live and compiling axeyum-wasm.
Actual release wasm32 binding build followed by target Clippy session2947 is
live in a fresh private target. Source inventory/pre-post stage verification:
`/var/tmp/axeyum-wasm-algebraic-model-wire-portable-v1-sources.json` and runner
`...-portable-v1.py`; no terminal build/Clippy/runtime claim. Rust source frozen.
Additional genuine-value resource cases are drafted outside the tree at
`/var/tmp/axeyum-algebraic-model-resource-cases-draft.rs`; not applied or tested.

Algebraic model native v1 is terminal:265passed/1failed/0ignored, population266
reconciled to retained binary/listing. All four new cases passed, including
native x²=2 exact model projection and original replay. Existing each-kind
search coverage fixture still enumerates four kinds against advertised five;
this is the single named failure, not a whole-suite pass. Retention receipt:
`/var/tmp/axeyum-wasm-algebraic-model-wire-v1-failure-retained.json`. Fixture
correction is pending while the portable runner verifies frozen Rust hashes.
New shared Node/browser module wasm-algebraic-model-cases.mjs declares351 checks:
six genuine roots, three policies, source association, native model projection,
serialized replay and ordinary unequal rational assignments. Added to runtime
aggregate. node --check passes for module/aggregate; only population metadata
was imported, no host mock or WASM execution. Actual runtime remains pending.

### 2026-12-11: actual release algebraic model runtime PASS

Initial algebraic product frame: actual wasm32 release build and target Clippy
PASS; portable-v1 receipt retains raw artifact and source hashes. Generated
Node/web bindings pass22087 actual Node checks and22087 actual Chromium checks,
plus430 playground UI checks. Runtime source authority proves inherited21736
case sources unchanged plus351 new assertions over six genuine root families.
Receipts: `/var/tmp/axeyum-wasm-algebraic-model-wire-portable-v1-receipt.json`,
`/var/tmp/axeyum-wasm-algebraic-model-runtime-release-v1-receipt.json`; static
authority `...-runtime-authority-v1.json`. Cache-disabled browser observer is
hash-matched to its prior positive/wrong-count negative control. These are
finite runtime/checker results, not general soundness or migration completion.

After both frozen jobs finished, fixed the native each-kind fixture by actually
solving/projecting the fifth kind; no tag was inserted without execution. Added
genuine exact integer-root precision and positive-interval degree cases to the
existing resource test. V2 native Clippy PASS; full suite session53548 running.
Only two #[cfg(test)] sections changed. Product artifact refresh/source binding
and boundary mutation controls remain pending. Initial native failure retained.

### 2026-12-11: algebraic model increment independently validated

Code6d87 native binding266passed/0failed/0ignored and Clippy PASS; population
reconciles with the retained failed266-test suite. Audit/native retained binary:
`/var/tmp/axeyum-wasm-algebraic-model-wire-v2-native-audit.json`.
Refreshed release wasm32 binding build/Clippy PASS. Only two cfg(test) modules
differ from the first actual runtime frame; raw artifact and newly generated
Node/web bindings are byte-identical, and all runtime fixture hashes unchanged.
Release evidence transfers by actual byte identity, without claiming a rerun:
`/var/tmp/axeyum-wasm-algebraic-model-runtime-release-v2-identity-audit.json`.
Debug wasm32 build/Clippy PASS; actual22087 Node/22087 Chromium/430UI PASS.
Debug runner restored the already-measured release package afterwards. Receipt:
`/var/tmp/axeyum-wasm-algebraic-model-runtime-debug-v1-receipt.json`.
Three scratch-only degree/precision/aggregate-storage guards each kill exactly
one named test among two genuine-value tests. Independent audit verifies exact
mutated source hashes, logs, counts and population against the native listing:
`/var/tmp/axeyum-wasm-algebraic-model-controls-independent-v1-audit.json`.
Combined artifact/source/runtime/guard/package audit PASS:
`/var/tmp/axeyum-wasm-algebraic-model-independent-v1-audit.json`.
This validates the stated finite algebraic model increment, not general
soundness, kernel admission or completion of all27 provider roles. Remaining
capability families, current-source broad gates and integration stay in scope.

### 2026-12-11: admitted scalar interpretation lookup

Source inventory confirms analytic-series multiplicity refusal is already in
the native checker; no new certificate construction or reproduction performed.
Read architecture review before starting declaration/key semantics work.
New FuncValue::apply_scalar_admitted admits Bool/BV/Int/Real arguments/results,
validates canonical scalar forms and real-root isolation, uses the evaluator's
shared exact scalar equality for stable first-matching override rows, and
propagates exhaustion rather than selecting a default. Bounded native evaluator
Op::Apply now uses this path. Legacy builder/lookup and Eq/Hash remain unchanged;
checked construction, function wire and other domain semantics remain pending.
V1 Clippy PASS; IR150unit/existing120integration/query10 plus four new tests PASS.
V2 Clippy and five new function tests PASS, including wide integer/BV keys.
Added a coefficient-cap case where argument validation fits but comparison
copying declines while Boolean-default resources remain available. Focused
recheck pending. Logs `/var/tmp/axeyum-wasm-scalar-function-v{1,2}-*`.
No source-only concern is claimed as an observed wrong solver verdict. Prior
266 binding/22087 runtime receipts predate this IR increment.

Scalar function code7e1bb4229: updated five-test suite PASS, including coefficient
exhaustion before key comparison with enough resources for a Boolean default.
Clippy PASS; actual wasm32 IR/query release build and target Clippy PASS. Logs:
`/var/tmp/axeyum-wasm-scalar-function-v3-*` and `...-portable-v1-*`.
Scratch-only comparison-error suppression causes exactly one named failure
among five tests. Native tree unchanged; report and independent exact-source/
log/population audit:
`/var/tmp/axeyum-wasm-scalar-function-controls-v1-receipt.json`,
`/var/tmp/axeyum-wasm-scalar-function-controls-independent-v1-audit.json`.
Lookup/evaluator admission groundwork only: checked construction and structured
function declaration/model wire, then package/browser/broad gates, remain.
No new browser function-model exposure claim.

### Admitted function construction, 2026-12-11

Added `FuncValue::from_scalar_entries_admitted`: complete Bool/BV/Int/Real row
validation, exact numeric alias deduplication, last-definition wins and numeric
default elision. Copies, vector capacity, comparisons and removal shifts are
admitted under the caller's cumulative budget. Full-value storage avoids a
second encoded-map construction contract. No partial result escapes refusal.
Seven focused tests pass (v3 log `/var/tmp/axeyum-wasm-function-construction-v3.log`),
including genuine computed algebraic/rational aliases and overridden-row typing.
The initial test build used nonexistent `Limits.max_work`; corrected to `work`,
retaining v1 failure log. Broad/target/browser and isolated mutation validation
of this constructor remain pending. Old kernel process809272 was confirmed live
at elapsed3:07:45; its older frame is not current-source validation.

Constructor verification: native IR/query 287 unit/integration tests plus five
doctests PASS (`function-construction-v1-broad.log` in `/var/tmp/axeyum-wasm-*`).
Actual wasm32 release build and target Clippy PASS (v1 portable/clippy logs).
Isolated scratch result-typing control: baseline seven pass, removing the row
result check kills exactly `admitted_construction_checks_even_rows_later_overridden`;
receipt `/var/tmp/axeyum-wasm-function-construction-controls-v1-receipt.json`.
Native all-target Clippy initially declined test field reassignment; replaced it
with equivalent struct initialization. Final native all-target Clippy and seven
focused tests PASS (v2-native-clippy/v4 logs). Product code is unchanged from
1dccad121 during this verification. Function-model wire and binding/browser
refresh remain outstanding. These finite checks do not establish full migration.

### Function interpretation wire, 2026-12-11

Implemented query `apply_function`: explicit scalar signature/default/rows and
arguments, exact literal import, admitted constructor and lookup, bounded exact
result projection. One allowance spans all stages. Count/request ceilings bound
metadata; BV digit admission precedes scanning/allocation. Numeric output uses
existing model precision/total-bit ceilings, with a conservative precharge for
scalar copies/formatting. Capabilities and its browser fixture list the new
operation. Three native tests cover genuine linear algebraic/rational alias
normalization, ordinary sort/arity errors and caller allowance refusal.
Native focused build is running in session2185; no pass claim yet. Source-level
function symbols, solver-model projection and browser validation remain pending.

Function runtime coverage prepared: new shared `wasm-function-cases.mjs` adds
37 assertions (six genuine cases times six assertions, plus capability).
Cases include Bool, 201-bit Int, 129-bit BV, numeric real alias default elision,
exact sqrt(2) result projection and zero-argument interpretations. Both new
module and aggregate pass Node syntax checks. Preexecution authority is
`/var/tmp/axeyum-wasm-function-runtime-authority-v1.json`: expected total22124,
UI430 unchanged. This is a prospective count, not a runtime pass. Native test
session2185 and actual wasm32 release build17145 remain live; CAS dependencies
are compiling. Product source stays frozen for these observations.

First native function-wire build terminated101: binding called crate-private
`Budget::admit_evaluation` (E0624). Added public documented `admit_boundary`,
delegating to the existing cumulative admission implementation, and switched
the wire charge helper to it. The original WASM build17145 is still compiling
old dependencies; no positive evidence is attributed to it. Native rerun23133
uses corrected product source. Added an IR regression for shared boundary/numeric
allowance and precision refusal. Runtime runner is prepared at
`/var/tmp/axeyum-wasm-function-runtime-release-v1.py`, but requires a successful
final-source build and refreshed product hashes before execution. Old v1 source
snapshot remains evidence for the failed/initial frame, not corrected source.

Corrected function-wire native evidence: focused three tests PASS; complete
binding269 and scalar-function8 PASS in v2-native-gates log. All-target native
Clippy remains live in41735. Original WASM build17145 terminated101 with missing
admit_boundary in its previously compiled dependency metadata; v2 build50693
now recompiles corrected dependencies. Neither initial failure is a pass.
Final-source2446-file snapshot and corrected runtime runner are prepared at
`/var/tmp/axeyum-wasm-function-wire-portable-v2-sources.json` and
`/var/tmp/axeyum-wasm-function-runtime-release-v2.py`; execution remains gated on
successful v2 build. User guide documents actual signature/literal schema,
numeric alias/default behavior, shared allowances and remaining source/model
obligations. No browser or deployment claim for this increment.

Function native gate session41735 terminated0: full binding269, scalar-function8
and all-target IR/binding Clippy PASS. Retained the actual native test binary and
independently reconciled its269 listed tests with269 distinct passing test names;
all2446 product source hashes match the v2 snapshot. Audit:
`/var/tmp/axeyum-wasm-function-wire-v2-native-population-audit.json`.
WASM release build50693 remains live and has advanced through CAS/BV/query/rewrite.
Source review confirms native arena exposes stable function declarations and
model.functions yields interpretations. Structured integration must add typed
source declarations/application references, dependency completeness and numeric
function projection before it can claim full solver-model replay. Existing
standalone apply_function does not meet those remaining obligations.

Public boundary precision control completed0: baseline8pass; ignoring the
component-bit argument produces7pass and exactly the intended boundary-budget
regression failure. An independent audit recomputed both source hashes from the
single edit, checked all four command/log hashes/exits and distinct test names:
`/var/tmp/axeyum-wasm-boundary-admission-controls-independent-v1-audit.json`.
Source remains unchanged. Target Clippy49737 is queued behind release build50693
using Cargo's target-directory lock; neither is restarted. Runtime is still
pending that successful build. Old kernel809272 remains live (3h28 last poll).

Corrected actual release WASM build50693 and target Clippy49737 both terminated0.
Refreshed source verification matches all2446 product files in v2 snapshot.
Fresh runtime runner10320 terminated0:22124 Node checks,22124 Chromium checks,
430playground checks. New function cases execute actual WASM in both runtimes;
prior22087 assertions remain included, with the query capability expectation
updated for apply_function. The runner retained raw/glue artifacts and installed
the measured release package locally. No push/deploy occurred. Receipt:
`/var/tmp/axeyum-wasm-function-runtime-release-v2-receipt.json`.
Independent audit rechecked product/runtime source hashes, retained raw artifact,
every stage/log and web/local-package identity:
`/var/tmp/axeyum-wasm-function-runtime-release-v2-independent-audit.json`.
Scope is finite release function-wire coverage; debug profile, source function
symbols, complete model/evidence projection and final broad integration remain.

### Source function declarations, 2026-12-11

New isolated worktree `wasm-source-functions-2026-12-11` at parentdd52fd4e3
keeps the algebraic-model-wire source frozen for debug build1703. Added optional
source-owned functions signatures with empty-list canonical omission, shared
admitted signature import, native declaration/conflict checking, and stable
request-local identity receipts. Two tests cover native alias identity, source
binding/empty-list digest compatibility and conflicting signatures. Focused
native build99353 is running with a fresh private cache; no pass claim.
Application nodes, typed dependencies and complete model/replay remain next.
Prepared debug runtime runner `/var/tmp/axeyum-wasm-function-runtime-debug-v1.py`
checks the measured release package before temporary debug installation and
restores release files in finally, including on failure; not executed yet.

Application increment: query Apply nodes reference source signatures and earlier
arguments. Native declaration/application enforces identity, arity and sorts;
result-sort-aware admission uses no invented Int/Real magnitude. Application
argument counts are bounded before reference-vector allocation. Native DAG
construction reuses admitted shapes and the arena containing source functions.
Replay currently marks applications/dependents dynamic and incomplete, so missing
interpretations return unknown rather than verifying. Added planning/missing-
interpretation and reference/arity/type tests. Signature import now charges name
bytes before validation/copying. Native v1 dependency build99353 is still live;
it may first compile these extended bodies, so final-source verification is
required and no earlier declaration-only pass is claimed.
Frozen debug WASM build succeeded; separate target Clippy1703 remains live.
Debug runtime3441 now runs with source verification and finally release-package
restoration. This validates the frozen function-wire source, not new source apps.

Supplied function replay: Request::Replay now accepts functions by source
signature index, each with a complete scalar interpretation. Shared import
normalizes numeric keys and validates every row; signatures are checked against
native declarations, and duplicate aliases are rejected by native FuncId.
Completeness follows supplied identities plus argument dependencies; admitted
interpretations move into the original replay Assignment without uncharged
cloning. Added positive/negative replay, dropped-original-assertion, alias,
duplicate and independently valid signature-mismatch cases. Empty signature/
binding lists now return without consuming numeric work, preserving the existing
zero-budget original-replay contract. V1 pre-binding run completed7tests PASS;
current full-suite/Clippy run62769 is pending and required for this source.
Frozen debug build/target Clippy1703 and runtime3441 completed0:22124 checks per
Node/Chromium and430UI. Independent audit checked raw artifact, product/log hashes
and restoration of measured release package:
`/var/tmp/axeyum-wasm-function-runtime-debug-v1-independent-audit.json`.
These debug results cover frozen standalone function-wire code, not this new
source declaration/application/binding increment. Model projection remains next.

Current supplied-function native run reports275passed/0failed/0ignored,
including the preexisting zero-budget replay regression and six new source
function tests. All-target Clippy62769 remains live. The capability description
now mentions function bindings; final-source portable/package/runtime gates are
still required for this source branch. Frozen debug runtime receipt remains
separate from source-function validation. No parity or deployment claim.

### Native function-model projection, 2026-12-11

Added native admitted scalar-default copy and an ordinary genuine-root/default
budget regression. Replaced model literal clone/JSON conversion with borrowed
scalar formatting: numeric decimal formatters, admitted rational conversion,
pre-admitted BV formatting and per-value output-copy allowances. Standalone
apply_function uses the same projector without the prior fixed33MiB precharge.
Added source-owned function model projection for encoded/full-value storage,
explicit signature/arity/value sort checks, cumulative metadata/value/bit caps,
stable rows and alias deduplication. Missing models stay absent. Projected function
bindings enter original reimport/replay under the same allowance; SAT remains
conditional on replay. Tests cover direct native default/row projection plus
original replay and native search function-model export. Source v3 full native/
IR/default/Clippy run35470 is pending; no pass claim for these changes.
Prior source v2 all-target Clippy completed0, alongside275 native tests. Those
results predate this native default/projection increment. Fresh source-frame
WASM/runtime and broad gates remain required.

Source-function runtime cases:104 new shared assertions cover three planning
policies, native search/model reimport, supplied false/true interpretations,
source aliases, duplicates, dropped original assertions, digest compatibility,
valid mismatched signatures, nullary completeness, 201-bit Int,129-bit BV and
exact sqrt(2) function results. Syntax checks PASS; expected combined22228 is
prospective, not runtime evidence. Authority:
`/var/tmp/axeyum-wasm-source-function-runtime-authority-v1.json`.
Native v3:277 binding and9 scalar-function tests PASS, then Clippy declined the
four-field tuple return type. Replaced it with ProjectedModel; v4 caught one
remaining tuple destructure in a test, corrected. V5 native97781 now runs the
complete suite/Clippy. All failures retained. The initial portable28886 job is
live; its source frame predates this internal result-struct correction, so
final-source verification remains required. User guide now documents source
signatures, applications, supplied bindings and complete model reimport.

Full-value function model coverage added separately from encoded Bool rows:
two tests explicitly require native full-value storage, project a201-bit integer
default/key/result and a genuine sqrt(2) result, reimport projected bindings and
verify the complete original query under the same budget. The tests construct
ordinary native models; they do not establish that search discovers those wide/
algebraic interpretations. Native v6 run67299 is pending. The existing encoded
Bool native-search/model replay test remains separate evidence.
Portable28886 is still live; final-source verification and runtime22228 remain
pending. Production bodies are unchanged by these two new cfg(test) cases.

Full-value increment verified: native v6 completed0 with279passed/0failed/
0ignored and all-target Clippy PASS. Retained native test binary, independently
reconciled279 distinct passing names against its listed population, and checked
all2446 product hashes. Audit:
`/var/tmp/axeyum-wasm-source-functions-v6-native-audit.json`.
Signature control v1 was cancelled because its short anchor matched both import
and export checks; no validation claim. V2 uses the unique import error context:
9 baseline pass; disabling the guard yields8pass/one intended failure. Independent
single-edit/source/log/population audit PASS:
`/var/tmp/axeyum-wasm-source-signature-controls-independent-v2-audit.json`.
Initial portable28886 completed0 (release build16m17s, Clippy2m33s), but source
changed during that frame. Final-source runner81920 waits for its observed
process to exit, retains the initial artifact, cleans only owned binding outputs
and rebuilds/checks under the2446-file v2 source snapshot. It is now building;
no final-source portable pass yet. Runtime runner is prepared at
`/var/tmp/axeyum-wasm-source-function-runtime-release-v1.py`, expected22228/430UI.
Old broad kernel809272 remains live and advanced from intspace to rat geometry
bridge tests; whole-workspace completion still unproven.

Final-source portable v2 runner completed0: own binding outputs cleaned after
initial frame, fresh release build/target Clippy PASS,2446 product hashes stable.
Actual release runtime v1:22228 Node,22228 Chromium,430UI PASS; independent
artifact/source/log/local-package audit and retained runtime sources PASS.
Further read-only actual-WASM checks found SAT plus verified original function
model replay for integer, rational Real and129-bit BV signatures. Promoted these
three families across three policies into63 shared assertions. Source-function
population is now167, combined22291. Actual release runtime v2 completed0:
22291 Node/22291 Chromium PASS. UI430 was NOT rerun: generated artifacts,
installed package and UI sources are byte-identical to v1; transfer was explicitly
independently audited. Receipts/audits:
`/var/tmp/axeyum-wasm-source-function-runtime-release-v{1,2}-receipt.json`,
`/var/tmp/axeyum-wasm-source-function-runtime-release-v2-independent-audit.json`.
Current native IR/query broad suite completed0:289 unit/integration tests plus
5doctests (294 total),14 nonempty suites. Debug build/Clippy62005 remains live;
prepared debug runner uses167 source assertions and restores measured release
package in finally. Current-source debug runtime and final broad integration
remain pending. These finite cases are not universal soundness or parity claims.

Current-source debug validation completed0: actual WASM debug build and target
Clippy PASS;22291 Node/22291 Chromium and430 fresh UI checks PASS. Runner restored
the measured current release package in finally. Independent debug audit rechecked
all product/runtime source hashes, raw artifact, every stage/log and release
restoration, preserving runtime sources. Combined audit:
`/var/tmp/axeyum-wasm-source-function-combined-v1-audit.json`.
It binds native279, IR/query294 including doctests, both profiles22291 per runtime,
UI transfer/fresh-debug evidence and exact signature-control death to one product
source hash. The debug receipt's human scope sentence retained an older native269
reference; the audit explicitly uses current native279 evidence and validates the
runtime fields/source hashes directly. Raw historical receipts were not rewritten.
This closes finite validation for the supported scalar source-function workflow;
whole Axeyum migration, remaining sorts/providers and current broad integration
remain unfinished. No push/deploy or kernel theorem admission occurred.

### Direct IR function construction, 2026-12-11

ir_json Build now accepts optional functions signatures, reusing admitted native
declaration and conflict checking. Declaration-aware shape/native construction
handles Apply nodes; responses report request-local declaration mappings and
native function count. Aliased applications share native term identity. Nullary
and other applications remain unclosed without interpretations; direct building
does not claim function evaluation. Capabilities advertise Apply, and the exact
node-population browser fixture includes it without changing assertion count.
Two native tests cover typed inspection/aliases/nullary incompleteness and
reference/arity/signature errors. Native full-suite/Clippy89773 is pending.
This is a new product frame: prior279/both-profile22291 evidence does not validate
these direct-build changes; new portable/runtime checks remain required.

Direct-build native gate89773 completed0:281passed/0failed/0ignored and all-target
Clippy PASS. Both-profile actual WASM build/target Clippy now run in the dedicated
ir-function-build-v1-portable-gates job; runtime cases for direct construction
remain next. Prior profile/runtime source16 evidence is kept separate.

Direct-build runtime population:42 new shared assertions across Bool,201-bit Int,
rational Real and129-bit BV, plus nullary and invalid-reference/arity/signature
cases. Expected combined22333; updated capability node list retains its prior
assertion count. Syntax checks PASS. Both-profile build/target Clippy4254
completed0 with stable product hashes. Release runner59408 completed0:
22333 Node/22333 Chromium and430 fresh UI PASS. Debug runner88453 is live and
restores the measured release package. Authority:
`/var/tmp/axeyum-wasm-ir-function-runtime-authority-v1.json`.
User guide now documents direct functions declarations/application inspection and
query replay for interpretation evaluation. Independent artifacts/population audit
for this newest direct-build frame remains required.

Direct-build debug runner88453 completed0:22333 Node/22333 Chromium and430 fresh
UI PASS, release package restored. Combined independent audit rechecked both
profiles'2446 product hashes, runtime sources, raw artifacts, all stage/log hashes
and release package identity. Native281 retained binary/listing reconciles with
281 distinct passing names. Audit:
`/var/tmp/axeyum-wasm-ir-function-combined-v1-audit.json`.
This validates the direct IR construction/scalar query workflows at the current
product hash, with finite cases only. Broader native/WASM/provider integration
and remaining sorts/families remain unfinished; nothing deployed.

### FP/rounding scalar provider, 2026-12-11

Inspected native BV-backed Float/RoundingMode matching and canonicalization;
reuse these helpers rather than infer semantic sort from Value::sort. Admitted
scalar tables now match/copy/equate at their declared sorts: canonical native NaN
classes, distinct signed zeros and native rounding-bit completion. Checked format
sum/native width bounds precede canonicalization. Added pre-admission for wide
canonicalization copies and public Value::scalar_at_sort_admitted for the wire
layer. Nonquotient Bool/BV/Int/Real comparison/copy path is unchanged.
Four tests cover narrow FP alias/default normalization, signed zero, wide131-bit
FP keys, rounding in encoded/full stores, invalid formats and precision refusal.
First IR/query suite/Clippy passed before adding the final public copy assertion;
current native v2 run95764 repeats IR/query, full WASM bindings and Clippy on the
final provider source. No pass claim for this newest frame yet. Actual WASM FP/
rounding schema and evaluator/model support remain next. Prior281/both-profile
22333 evidence predates these IR provider changes. Legacy APIs/Eq/Hash unchanged.

Final native FP-provider v2 gate completed0: IR/query298 checks including doctests,
WASM binding281 tests and all-target Clippy PASS. These are host checks of the
provider and regression suite, not FP JSON or browser functionality evidence.
Actual wasm32 IR/query release build/Clippy is now running in the provider
portable-v1 gate. Format-validation isolated control is next, then wire/evaluator/
model exposure. No native-wide Float API/Eq/Hash representation was redefined;
canonicalization reuses existing native helpers under owning-sort context.

### FP/rounding owning-sort evaluator, 2026-12-11

Admitted evaluation now recognizes supported FP/RM scalar sorts and physical
BV-backed symbol values through their owning sorts. FP/RM bit conversion and
FP theory equality canonicalize through admitted copies. Function application
validates the supplied interpretation signature against its arena declaration.
Three new tests cover NaN representatives, signed-zero distinction, rounding
completion, wide FP application and mismatched owning signatures. IR/query
301 tests (including five doctests) and all-target Clippy passed; binding and
portable evaluator checks are running. Logs: /var/tmp/axeyum-wasm-fp-evaluator-v1-native-gates.log.
The earlier provider format control independently audited at e10af01c8 kills
exactly the intended test among thirteen; receipt and independent audit remain
under /var/tmp/axeyum-wasm-fp-format-controls*. No FP wire/model parity claim.

### FP/rounding function signature wire, 2026-12-11

Structured function declarations and interpretations accept float(exp,sig) and
rounding_mode signatures. Values use full-width bit_vector literals under the
owning signature. Application reports result_sort explicitly; FP/RM function
model projection independently canonicalizes through admitted owning-sort copies,
including scalar-code storage. Format validation distinguishes invalid widths
from policy/overflow refusal. New tests verify FP NaN and rounding aliases and
invalid-versus-resource outcomes. Native binding283 tests passed; all-target
Clippy and actual binding wasm32 build/check running. Evaluator IR/query actual
wasm32 release build and target Clippy passed. Direct FP term/variable nodes,
full query-model workflows and browser runtime evidence remain required.
Current logs: /var/tmp/axeyum-wasm-fp-function-wire-v1-{native,portable}-gates.log.
Earlier evaluator binding job overlapped later edits; use the explicit wire
gate for the current binding population rather than inferring its source frame.

### FP/rounding typed conversion nodes, 2026-12-11

float_from_bits(arg,exp,sig) and rounding_mode_from_bits(arg) construct native
terms from earlier bit-vector terms. Static shape admission validates formats
and accounts for owning FP/RM widths, including function application results.
Native constructors enforce operand sorts/widths; rows retain owning sorts
and exact BV payloads. Two native tests cover NaN theory equality, rounding
completion, invalid formats and wrong widths. Final-source285 binding tests
and all-target Clippy PASS: /var/tmp/axeyum-wasm-fp-term-wire-v2-native-gates.log.
Six runtime assertions and explicit node-population fixture updated; JS syntax
check passed, execution pending. Earlier portable binding job overlapped edits
and cannot serve as a frozen source-frame receipt. FP/RM variables, full model
workflows, isolated wire controls and both browser profiles remain outstanding.

### FP/rounding source variables and projected assignments, 2026-12-11

float_variable(name,exp,sig) and rounding_mode_variable(name) use native arena
declarations. Shapes preserve full owning width; source dependency tracking
recognizes them as variables. Full-width BV literals are checked against the
owning source sort and canonicalized with scalar_at_sort_admitted before
assignment. Variable model projection reuses the owning-sort function value
projection, fixing rejection based solely on physical Value::sort.
Two tests cover positive/negative original-query replay and ordinary constructed
native FP/RM model projection/reimport/replay.287 binding tests PASS; Clippy
finishing: /var/tmp/axeyum-wasm-fp-variable-wire-v2-native-gates.log. Constructed
models are projection evidence, not a search-discovery claim. Three runtime
checks added and node fixture updated; runtime execution pending. Portable job
6318 still running, but overlapped source edits; require frozen final-source
artifact/runtime evidence. Isolated wire controls and FP arithmetic remain next.

### Frozen parent validation and native FP formula builders, 2026-12-11

Parent8d8823250 release build/target Clippy PASS after crate-only clean; first
linker failure (missing intermediate object) retained, cause unproven. Release
22342 Node/22342 Chromium/430 UI PASS with2446 product and24 runtime/UI source
hashes and independent artifact/log/package verification. Debug build PASS;
runtime running. Receipts under /var/tmp/axeyum-wasm-fp-variable-runtime-*.
Wire width-policy control kills exactly one intended focused test; independent
exact-baseline/mutant/log audit PASS under /var/tmp/axeyum-wasm-fp-wire-controls-v1*.

New worktree wasm-fp-builders-2026-12-11 preserves the parent validation source.
Native axeyum-fp classification, sign and IEEE comparison builders exposed with
matching native128-bit format bounds and conservative128-node/32-depth static
reservation. Predicates Bool; abs/neg stamp back to Float. New test exhausts
all32 tiny-format classifications and selected NaN/signed-zero IEEE equalities.
Native binding test/Clippy job57531 running; log /var/tmp/axeyum-wasm-fp-builders-v1-native-gates.log.
No completed gate or runtime claim for the new builder implementation. Arithmetic,
conversions and hidden-choice min/max still require admission/replay contracts.

### Both-profile parent audit; builder operand/runtime coverage, 2026-12-11

Frozen8d parent debug22342 Node/22342 Chromium/430 UI PASS. Independent
both-profile source/artifact/stage-log/package audit PASS; release package
restored. Receipt /var/tmp/axeyum-wasm-fp-variable-both-profile-independent-audit.json.
New builder runtime suite independently derives tiny-format classification/sign
answers over32 encodings and IEEE comparisons over1024 operand pairs, using
exact small integer scaling plus infinities/NaN. Adds6754 assertions (prospective
combined29096). Syntax checks PASS; execution pending. Native tests add typed
FP sign chaining, mixed FP/BV equality, admitted original-query replay and
invalid-versus-unsupported format/operand cases. Native compile still running.
Mixed comparison operands validate owning format then extract full native BV
bits before native builder invocation; this avoids generic Eq sort mismatch
while preserving IEEE semantics. Source edits occurred before binding compilation;
require final-source gate reconciliation rather than assuming initial log frame.

### Native FP-builder gate and frozen portable work, 2026-12-11

Current3b28 native290 binding tests and all-target Clippy PASS. Independent
retained binary --list population equals all290 executed successful test names;
receipt /var/tmp/axeyum-wasm-fp-builders-native-v1-population-audit.json.
Portable release build13405 and isolated native format-width control71817
are confirmed live, not passed. Source snapshot2447 product files and runtime
authority25 files verified; prospective runtime29096 (22342+6754), UI430.
Source remains frozen pending controllers. Current native/build logs and
controllers use /var/tmp/axeyum-wasm-fp-builders-*; guard control uses
/var/tmp/axeyum-wasm-fp-builder-controls-v1*.
Arithmetic admission review: native count_leading_zeros scans w bits with five
builder calls per iteration plus four initialization calls (upper call count
5w+4; interning can retain fewer nodes). pack_params and pack_value each call
it. Current depth128/cumulative bits262144 cannot simply be assumed sufficient
for every native arithmetic format. Full helper expansion/precision/depth bounds
and sufficient explicit bounded admission are required before arithmetic exposure.
This source review is not an arithmetic runtime or soundness claim; review
receipt /var/tmp/axeyum-wasm-fp-arithmetic-admission-review-v1.json.

### Native builder-width guard control closed, 2026-12-11

Isolated3b28 control: one focused test passes at baseline and exactly that test
fails when the native128-bit admission guard is relaxed. Exact committed source,
single edit, four command exits and all log hashes independently audited PASS.
Receipt /var/tmp/axeyum-wasm-fp-builder-controls-v1-receipt.json; independent
audit /var/tmp/axeyum-wasm-fp-builder-controls-v1-independent-audit.json. This
checks a resource/format guard; it does not establish IEEE correctness. Portable
release build13405 remains live, advanced to solver crate compilation.

### Builder release runtime and explicit construction policy, 2026-12-11

Frozen3b28 release29096 Node/29096 Chromium/430 UI PASS. Independent2447
product/25 runtime source, artifact, log, completed release-build phase and
installed-package hash audit PASS: /var/tmp/axeyum-wasm-fp-builders-runtime-release-v1-independent-audit.json.
Target Clippy13405 still running; debug builder profile remains pending.

New worktree wasm-fp-arithmetic-admission-2026-12-11 forks c217. ADR5340
introduces optional direct-build limits and source construction_limits. Existing
defaults preserved; limits validated against explicit hard ceilings. Source
field omission preserves old canonical digests. Source/binding preflight,
assigned shape reconstruction and original replay planning use selected policy.
Numeric/output/search/scope/traversal limits remain independent. Tests cover
explicit depth200 versus default128, original replay, zero-account refusals
and all four hard ceilings. Native gate13565 running; private cache and log
/var/tmp/axeyum-wasm-construction-limits-v1-native-gates.log. No arithmetic
operation or completed gate claim for this policy.

### Construction policy runtime populations, 2026-12-11

Added21 runtime assertions: default versus explicit depth, direct evaluated
result, original replay, four zero-account refusals/reasons, four hard ceilings,
explicit source-policy digest participation and joint source/binding reservation.
New suite integrated into the actual-WASM aggregator; JS syntax checks PASS.
Prospective29117 total =29096+21; no execution claim for these assertions.
Native policy gate13565 reached binding compilation, still live. Frozen parent
FP builder target Clippy13405 completed PASS; debug build78402 running. Parent
release29096 runtime evidence remains separate from this policy change.

### Construction native gate closed; builder debug runtime live, 2026-12-11

Current b8bc construction policy292 native tests and all-target Clippy PASS.
Independent compiled binary --list population equals all292 successful test
names; current2448 product source hashes verified. Population/source receipt:
/var/tmp/axeyum-wasm-construction-native-v1-population-audit.json. Isolated
depth-ceiling control3624 and portable build94948 confirmed live; not passed.
Frozen3b28 builder debug build/target Clippy PASS; runtime99646 started against
retained actual debug artifact with29096 expected assertions and430 UI.

### Construction ceiling control; complete builder profiles, 2026-12-11

Focused b8bc depth-ceiling guard control3624 terminal PASS: baseline1 passes,
mutant exactly1 intended failure. Independent exact committed-source edit, four
command exits and log hashes audited PASS. Receipts /var/tmp/axeyum-wasm-construction-controls-v1*.
This is focused guard evidence, not an all-binding mutant-population claim.
Frozen3b28 builder both profiles29096 Node/29096 Chromium/430 UI PASS;
independent2447 source/25 runtime files, artifact/stage logs/package verification
PASS. Release package restored. Combined audit /var/tmp/axeyum-wasm-fp-builders-both-profile-independent-audit.json.
New implementation proceeds in wasm-fp-arithmetic-ops-2026-12-11; this worktree
remains frozen for construction-policy portable/runtime evidence.

### Native arithmetic dispatch and rounding headroom, 2026-12-11

Active implementation moves to wasm-fp-arithmetic-ops-2026-12-11 (base b8bc).
Native arithmetic dispatch now routes seven kinds with five static rounding
modes, checked arity/formats, matching BV/FP operands and native constant
canonicalization. Conservative expansion accounts precede construction;
explicit limits admit larger native circuits. Native unsupported formats and
width declines remain unknown. Structural tests cover allocation/depth/precision
for small/standard cases; semantic tests cover exact FP32 results, original
replay and a genuine typed-constant exact division fallback. Checks running;
no completed arithmetic WASM validation claim.
Native round-to-integral now reserves max(significand+4,exponent+4), with an
early signed-constant exponent decline. Unchanged baseline69 tests/Clippy PASS.
Corrected code five focused regressions/Clippy PASS, including signed fractions
under all five modes; full FP71/binding/Clippy job95904 running. Logs preserve
initial failed edit (no source change) versus unchanged baseline and corrected
focused frames. ADR5440 records arithmetic contracts and remaining obligations.

### Arithmetic runtime cases; construction release audit, 2026-12-11

Added54 arithmetic runtime assertions: explicit operation/mode populations,
seven exact FP32 results, signed half-integer rounding in five modes, typed
constant exact division fallback, original replay including a different rejected
assignment, pre-expansion resource refusal, arity and native-format/mode declines.
JS syntax PASS; execution pending. Prospective29171 =29117+54. Native tests
add explicit boundary declines and reservation diagnostics; no completed binding
gate claim. Full corrected FP71 PASS (205.50s), binding/Clippy95904 running.
Construction b8bc release29117 Node/29117 Chromium/430 UI PASS, target Clippy
PASS and independent2448 product/26 runtime source, retained-artifact, stage-log,
completed-build-phase and installed-package audit PASS. Audit receipt:
/var/tmp/axeyum-wasm-construction-runtime-release-v1-independent-audit.json.
Construction debug build56965 running; this evidence predates arithmetic ops.

### Arithmetic native/control audits and construction profiles, 2026-12-11

Current40d arithmetic71 FP/296 binding tests and all-target FP/WASM Clippy
PASS. Independent binary --list populations and current2449 product source
hashes reconciled; /var/tmp/axeyum-wasm-fp-arithmetic-native-v1-population-audit.json.
Two isolated native rounding edits each kill exactly their intended test within
the five-test regression suite (baseline5, each mutant4+1). Independent committed
source, exact edit, six command exits and log/population hashes audited PASS:
/var/tmp/axeyum-wasm-fp-rounding-controls-v1-independent-audit.json. Focused
controls are not a full FP71 mutant-population claim. Arithmetic portable
build68881 still live, source40d fixed; prospective29171 runtime assertions
not executed.
Construction b8bc both debug/release29117 Node/29117 Chromium/430 UI PASS.
Independent2448 product/26 runtime source, retained-artifact/stage-log/package
audit PASS; release package restored. Combined receipt:
/var/tmp/axeyum-wasm-construction-both-profile-independent-audit.json.

### Strict arithmetic negative replay expectation, 2026-12-11

Before any arithmetic runtime execution, strengthened the false-assignment
assertion to require status rejected and reason unsatisfied_original_term;
unknown no longer passes this negative case. This follows the original replay
Unsatisfied contract. Assertion count remains54 (prospective29171 combined).
Syntax PASS. Runtime authority revision2 records changed test-source hash and
parent authority hash; original proposal retained. Product source40d hashes
remain unchanged; test JavaScript is outside the2449 product file snapshot.
No actual rejection/runtime-pass claim until execution.

### Arithmetic release closes; reusable validation checkout, 2026-12-11

Product40d with runtime authority revision2 (strict rejection case from c9f):
actual release29171 Node/29171 Chromium/430 UI and target Clippy PASS.
Independent2449 product/27 runtime source, retained artifact/stage logs,
completed build phase and installed-package audit PASS:
/var/tmp/axeyum-wasm-fp-arithmetic-runtime-release-v1-independent-audit.json.
Arithmetic debug build50598 running, no debug-runtime claim yet.

Active implementation moves to wasm-topdown-implementation-2026-12-11 at c9f.
Keep wasm-fp-arithmetic-ops-2026-12-11 as the stable validation checkout/cache.
Do not update it while any source-checking Cargo/runtime controller is live.
After a frame closes, retain its artifacts/logs/source hashes, then fast-forward
the validation branch to an active implementation descendant; run required merge
hygiene and inventory reconciliation. Evidence must retain product/test source
identities, and historical audits use immutable Git sources after synchronization.
No validation-only commits on that branch; record evidence in active lane files.
This avoids rebuilding unchanged dependencies merely because checkout paths differ.

Older frozen aac workspace kernel completed2654 passed/1 ignored,25322.17s.
Driver73396 confirmed live and advanced through later workspace crates; this is
not a completed workspace gate and does not validate current IR/FP changes.

### Typed FP format conversion and exponent precision, 2026-12-11

Added fp_convert with source/target format fields, static native rounding,
typed/BV checks and native result stamp. Native to_fp working width includes
both exponent widths; source63 allowed, source64+/target63+ decline for signed
constant range. Seven focused regressions/FP Clippy and full FP73 PASS. Tests
include signed quarter ties in five modes with wide exponents. Shape reserves
peak/source/target precision separately from output precision. Four tests cover
exact bits, verified/explicitly rejected original replay, format/operand declines
and405 symbolic format-pair/mode structural cases. Binding/Clippy53717 running;
no conversion WASM claim. Initial insertion missed the shape-width arm; source
review caught it before binding validation. Explicit peak/output tests protect
that account. ADR5540 records decisions.

Arithmetic40d/c9 both debug/release29171 Node/29171 Chromium/430 UI PASS;
independent2449 product/27 runtime source/artifact/log/package audit PASS and
release restored. Combined /var/tmp/axeyum-wasm-fp-arithmetic-both-profile-independent-audit.json.
These frames do not validate the newly added format-conversion slice.

### Native conversion gate closes, 2026-12-11

Current1bab full FP73/binding300 tests and all-target FP/WASM Clippy PASS.
Independent compiled binary populations equal all successful executed names;
current2449 product source hashes recorded with immutable head. Receipt:
/var/tmp/axeyum-wasm-fp-conversion-native-v1-population-audit.json. This includes
405 symbolic format-pair/mode structural cases and explicit peak/output shape
checks. Conversion runtime and isolated controls remain next; no cross-frame
claim from arithmetic29171 runtime evidence.

### Format-conversion runtime cases prepared

Added a shared Node/browser suite with 55 prospective assertions: exact widening
and narrowing, source exponent63, all five signed rounding modes, typed special
values, positive and rejected original-term replay, and format/width/admission
declines. Aggregate prospective count is29226 (previous29171 plus55). Both changed
JavaScript modules pass node --check. These are prepared cases, not executed WASM
evidence; actual debug/release builds and runtime execution remain pending.

### Conversion validation started; older broad gate terminal

Stable validation checkout fast-forwarded c9f5b690b to be61e6f42 after previous
frame jobs closed. Product snapshot2449 files retained at
/var/tmp/axeyum-wasm-fp-conversion-runtime-v1-product-sources.json. Release WASM
build/target Clippy driver5070 started against that immutable source frame; no
pass claimed. Merge hygiene driver62214 is still running.

Older core gate73396 is terminal exit1: workspace solver suite2010 passed and
one failed, check_qf_uf_with_config_is_bounded_by_timeout. The generous600-second
case returned Unknown(boolean skeleton undecided) instead of expected Unsat.
This is a failed gate, not evidence of an incorrect SAT/UNSAT verdict. Cause is
not established. Kernel2654 pass/1ignored remains a completed subresult; later
frontdoor/frontier/ledger stages did not run after the workspace failure.

### Refresh stale census metadata

Merge hygiene62214 failed on frontier census staleness. Regeneration followed
by --check PASS changes exactly two hashes (frontier and ledger), with no
population, bucket or fact changes. Refreshed the generated artifact in the
active checkout; frozen validation checkout remains unchanged. Log:
/var/tmp/axeyum-wasm-frontier-census-refresh-v1.log. Pinned inventory recount
returned2/no subject for creal/inventory.rs, not a count pass. Other hygiene
skips remain explicitly unverified.

Conversion release build5070, debug build73242 and isolated controls34333 were
confirmed live. The controls use scratch copies, seven focused native baseline
tests and two separate guard edits; their outcomes remain pending.

### Conversion controls audited; debug target built

Controls34333 terminal PASS: baseline7, each of two isolated edits kills exactly
one intended new conversion test. Independent audit verified source edits from
immutable be61e6f42, six command exits [0,0,0,101,0,101], log hashes and executed
seven-test populations. Receipts: /var/tmp/axeyum-wasm-fp-conversion-controls-v1-
receipt.json and -independent-audit.json. This is not a full73 mutant run.

Debug build73242 terminal0: actual wasm32 build and target Clippy PASS. Release
5070 remains live. Focused debug runtime86664 started for the55 conversion
assertions using separately generated glue and source/artifact hash checks;
outcome pending. Full Node/Chromium/UI runtime remains separate.

### Conversion release runtime validated (2026-12-12)

Release build5070 terminal0, including target Clippy. Focused debug86664
terminal0 with55 assertions. Full release48152 terminal0:29226 Node and29226
Chromium assertions plus430 UI assertions. Independent audit checks2449 product
files,28 runtime/UI files, raw/glue hashes, stage log hashes and exits, source
identity be61e6f42 and exact counts. Receipts use prefix
/var/tmp/axeyum-wasm-fp-conversion-runtime-release-v1. Full debug98897 is live;
its UI stage restores the measured release package. Active-checkout hygiene9099
was started after the census refresh and remains pending.

Next FP remainder review: native rem_sym has distinct F16 scaled and F32/F64
iterative paths; work/depth grow with exponent span. Existing arithmetic
reservations cannot be reused without deriving and checking separate bounds.
This source inspection is not a coverage or correctness result.

### Conversion frame complete; integer-to-FP preparation

Debug98897 terminal0:29226 Node/Chromium and430 UI, release restored. Combined
independent audit verifies both receipts,2449 product/28 runtime sources, raw
and glue hashes, stage log hashes/exits/counts and restored package. Receipt:
/var/tmp/axeyum-wasm-fp-conversion-both-profile-independent-audit.json. All
validation drivers in this checkout are now terminal. Active hygiene9099
terminal0; shape-duplicates and kernel projection remain explicitly unverified.

Native integer-to-FP from_int_bits now includes destination exponent width in
working precision and refuses exponent63+ before signed packing constants.
Two new valid-input tests cover signed/unsigned5 rounding to4/6 under five
modes for exponent10/15/62 and explicit exponent63 refusal. Focused9 and FP
all-target Clippy PASS (98958); full75 suite started. No WASM API yet and no
claim of observed old wrong solver verdict. Isolated controls remain required.

### Integer bit-vector conversion binding implemented

Added fp_from_bit_vector with explicit source width and signedness, destination
format and five static modes. Shape admission separates peak/output precision
and reserves native packing nodes/depth before construction. Native dispatch
requires exactly matching BV input; resource declines retain named unknowns.
ADR5640 and guide record semantics. Added300 structural cases plus exact signed
values and invalid-width/format/resource cases. Full binding/Clippy79983 running;
FP75 suite88760 still pending. Original-query replay and actual WASM runtime
checks remain required; implementation is not yet validated as a whole.

### Integer conversion replay and shared runtime prepared

First native binding79983 terminal0:302 tests and all-target Clippy PASS. Added
a third binding regression for peak/output shape and original signed-input
positive/rejected query replay; updated303/Clippy2488 running. Native FP75
88760 remains live. Shared runtime52 prospective assertions cover exact signed,
unsigned, minimum signed, zero, ties/all modes, overflow, replay and refusals.
Both JavaScript files pass node --check. Prospective combined count29278 derives
from previous29226 plus52; execution remains pending.

### Integer conversion validation frame started

Binding2488 terminal0:303 tests and all-target Clippy PASS. Independent audit
compares compiled --list population with303 executed successful names, binary
and log hashes and2449 source hashes at immutable efede9554. Receipt:
/var/tmp/axeyum-wasm-fp-integer-binding-native-v2-population-audit.json.

Stable validation checkout fast-forwarded to efede9554 after all conversion
frame drivers were terminal. Integer release63124/debug71385 builds and
isolated native guard controls31703 started. Preexecution runtime authority
contains29 files and prospective29278 checks (29226+52), UI430; no runtime pass
claimed. Drivers preserve the same stable cache/checkouts and retained historical
artifacts. Merge hygiene38275 passed available checks; combined command exit2
comes from pinned recount/no subject, not a failing pin count. Shape duplicates
and kernel projection remain unavailable. Native FP75 suite88760 is still live.

### Integer native validation and focused WASM passed

FP88760 terminal0:75 tests, serial529.53s. Independent compiled/listed/executed
population audit PASS, source subject hash matches efede frame. Receipt:
/var/tmp/axeyum-wasm-fp-integer-native-v1-population-audit.json. Controls31703
terminal0:baseline9; each separate guard edit kills exactly its intended test.
Independent edit/log/population audit PASS; receipts use
/var/tmp/axeyum-wasm-fp-integer-controls-v1 prefix. Scope is focused9, not full75
mutant population. Debug71385 build/target Clippy terminal0. Focused debug35137
terminal0 with52 assertions and hash-checked source/artifact. Full debug51721
started before release runtime, backing up/restoring the previously measured
conversion release package. Package mutation controllers use an outer flock;
integer release runtime must take the same lock. Release build63124 remains live.

### Integer conversion full portable validation complete

Release63124 terminal0:actual release WASM build and target Clippy PASS. Debug
51721 terminal0:29278 Node/29278 Chromium/430 UI, restoring the earlier conversion
release package. Integer release87208 then ran under the same package lock and
terminal0:29278 Node/29278 Chromium/430 UI, leaving the measured integer release
package installed locally. Independent combined audit verifies2449 product and29
runtime/UI sources, exact source frame efede9554, both raw/glue artifact hashes,
all stage log hashes/exits and exact counts; current package matches measured
integer release. Receipt:
/var/tmp/axeyum-wasm-fp-integer-both-profile-independent-audit.json.

Next bridge review located native shared internal functions for FP-to-BV and
FP-to-Real exceptional cases in smtlib parse.rs:8354/8375. Typed exposure must
preserve semantic congruence and interpretation replay. No bridge API or
exceptional-case behavior was changed by this review. Full27-role migration
and final-source broad gates remain open; no deployment or parity claim.

### Real-to-FP promoted rational native preparation

Native from_real now uses checked component access and the shared arbitrary-
precision scaled-ratio rounding helper for promoted values, preserving exact
quotient/remainder rounding. It validates supported format widths before both
paths. ADR5740 records the decision; no typed WASM API has been added yet.
New regression covers2^200,2^-200 and1+2^-200, signed directed tiny/near-one
rounding in all5 modes and exact2^200 in FP64. Focused10 PASS. First Clippy run
rejected two test literals lacking separators; corrected focused10 and all-target
Clippy80064 PASS. Full76/Clippy53333 running after documentation correction.
No old wrong solver verdict is claimed. Controls, admission and WASM runtime
are still required before the bridge is considered exposed.

### Exact rational constant conversion binding added

fp_from_rational accepts decimal numerator/denominator, destination format and
five static rounding modes. It maps to the native constant producer; symbolic
Real conversion is not claimed. Admission reserves lexical component precision
plus2*sig+8,64 logical allocation/work units,depth8, with destination output
precision kept distinct. The native rational literal parser normalizes through
the shared pool and preserves pool exhaustion as unknown.

Two binding regressions cover promoted rounding, peak/output precision, native
node/depth reservation, equivalent fractions, syntax/zero errors and original
positive/rejected replay. Full305/Clippy67773 running; native76/Clippy53333
remains pending. ADR5740 and guide updated. WASM runtime and negative controls
remain required.

### Rational conversion shared runtime prepared

Native76/FP Clippy53333 terminal0 (76 tests138.42s). Binding305 tests PASS;
all-target Clippy67773 still live. Added shared67 prospective runtime assertions:
small/promoted numerator and denominator, signed directed tiny/near-one values,
normalization, original positive/rejected replay, invalid inputs and admission
refusal. Both JavaScript modules pass node --check. Prospective aggregate29345
(29278+67),UI430; no WASM execution claim.

### Rational portable validation frame started

Binding67773 terminal0:305 tests and all-target Clippy PASS. Independent audit
compares compiled/listed/executed FP76 and binding305 populations, binary/listing/
log hashes and2449 source hashes at58de225fd. Stable validation checkout
fast-forwarded after prior frame jobs were terminal. New release57652 and
debug44328 builds running. Preexecution authority has30 runtime/UI sources and
29345 prospective assertions,UI430. Merge hygiene27564 running. No actual
rational-conversion WASM runtime pass claimed.

### Rational focused WASM and isolated control passed

Debug44328 build/target Clippy terminal0. Focused8870 terminal0 with67 assertions
on actual debug WASM; source/raw hashes checked. Full debug28893 started under
the package-validation lock, with the measured integer release as restoration
source. Release57652 remains live. Control8415 terminal0:focused10 baseline,
removing the promoted rounding route kills exactly promoted_rationals_round_to_fp_
without_narrowing. Independent audit verified exact edit, four command exits,
log hashes and both ten-test populations. Receipts use
/var/tmp/axeyum-wasm-fp-rational-controls-v1 prefix. This is not a full76 mutant
run. Merge hygiene27564 available checks PASS; aggregate exit2 is pinned recount
no-subject, with unavailable duplicate/projection checks still unverified.

### Rational conversion portable frame complete

Release57652 terminal0:actual release WASM build/target Clippy PASS. Debug28893
terminal0:29345 Node/29345 Chromium/430 UI, restoring prior integer release.
Release93768 terminal0 under the package lock:29345 Node/29345 Chromium/430 UI.
Independent combined audit verifies2449 product/30 runtime sources, source frame
58de225fd, raw/glue hashes, stage log hashes/exits/counts, and current local
package matches measured rational release. Receipt:
/var/tmp/axeyum-wasm-fp-rational-both-profile-independent-audit.json. All frame
drivers are terminal; no deployment or universal coverage claim.

Next design inspection: SMT-LIB exceptional FP conversions use shared internal
functions; typed query function bindings currently index source-declared
functions. Direct exposure must add deterministic completion discovery and
interpretation import/replay rather than independent fresh values per occurrence.
No completion API behavior changed in this frame. Full27-role migration and
final-source broad gates remain open.

### Named function model target foundation

Added native-derived function_signatures to typed build and query results.
Interpretation import accepts exactly one index or function_name, resolves names
only within request declarations, checks native signatures and deduplicates by
FuncId across selector forms. Projected models retain index serialization.
Two new regressions cover construction/planning discovery, positive/rejected
original replay, invalid selectors and duplicate aliases. Full307/Clippy4761
running. ADR5840 records this plumbing increment; shared completion registration
and exceptional FP operation exposure are not implemented yet.

Named-function first full native run4761 terminal0:307 tests/Clippy PASS. Added
explicit name-search work admission and a budget regression where indexed
import fits and named lookup declines before search. Updated308/Clippy77836
running. Isolated guard controls and actual WASM runtime remain required.

### Named function runtime cases prepared

Updated native77836 terminal0:308 tests/Clippy PASS. Compiled/listed/executed
population audit matches308 names; focused function-module population is8.
Added22 shared runtime assertions for native signatures, named replay across
full/support/exact policies, rejected interpretations, invalid selectors,
index/name alias duplicates, signature mismatch and source digest preservation.
JavaScript syntax PASS. Prospective total29367 (29345+22),UI430. Actual WASM and
isolated selector/lookup guard controls remain pending.

### Named model portable validation frame started

Stable validation checkout fast-forwarded to08d1b5e70 after previous frame
drivers were terminal. Product snapshot2449 source hashes paired with the308
compiled/listed/executed native population audit. Release70355/debug45973 builds
and isolated selector/lookup controls95216 running. Controls target actual
function-module population8, not full308. Preexecution authority31 runtime/UI
files,29367 prospective assertions,UI430. Merge hygiene55003 running. Frozen
validation sources remain unchanged while controllers run; active implementation
may progress separately. No named-function WASM pass claimed yet.

### FP-to-integer native preparation; named model focused WASM

Named model release70355/debug45973 builds and target Clippy terminal0. Focused
18192 terminal0 with22 assertions on actual debug WASM. Full profile controller
11941 and isolated controls95216 remain live. Merge hygiene available checks
PASS; pinned recount returned2/no subject, unavailable checks remain unverified.

Native to_ubv_sym/to_sbv_sym now share checked width admission including source
exponent headroom. Source63 preserved; source64+ declines before signed unpacking
constants. Two new regressions cover signed/unsigned1.5, five modes, exponent
10/15/63 and explicit64 refusal, with distinct fallback99. Focused12 and FP
all-target Clippy82665 PASS. Full78 suite started. ADR5940 records the native
contract and distinction between resource refusal and semantic completion. No
FP-to-BV WASM node or observed old wrong solver verdict is claimed.

### Named interpretation full portable runtime passed

Focused18192 terminal0:22 debug assertions. Combined controller11941 terminal0:
debug and release each29367 Node/29367 Chromium/430 UI. Both actual WASM builds
and target Clippy previously passed. Independent combined audit verifies2449
product/31 runtime sources at08d1b5e70, raw/glue hashes, all stage logs/exits/counts
and current local package matches measured named release. Receipt:
/var/tmp/axeyum-wasm-named-functions-both-profile-independent-audit.json.
Isolated selector/lookup controls95216 are still live; keep that validation
checkout frozen. Full native FP-to-BV78 suite24168 remains live on the active
checkout's later source. Compacted status under the3000-byte cap.

### FP-to-BV shared completion implementation

Added fp_to_bit_vector with admitted native signed/unsigned conversion and
automatically sorted/deduplicated internal Float-to-BV completion declarations.
Generated metadata is stripped/rederived before source hashing and recursive
projected-model replay. Signatures mark completion targets; existing named/index
model import, alias checks and native projection apply. ADR6040 records contracts.
Four new regressions cover200 structural cases, finite values/refusals, distinct
NaN encodings sharing a table entry, missing models, native model projection
and original digest replay. Full312/Clippy93316 compiling; no portable claim.

FP78 suite24168 terminal0:78 pass184.45s. Named controls95216 terminal0:baseline8,
each of2 guard edits kills exactly its intended test; independent exact-edit/log/
population audit PASS. Receipt prefix /var/tmp/axeyum-wasm-named-functions-controls-v1.
All frozen named-frame drivers are terminal, so validation checkout can advance
once the new completion source/runtime cases are ready.

Completion first native run93316 failed:310 pass/2 fail. Finite ground output
retained an unbound completion under strict native evaluation; oversized node
requests returned the new function-limit reason. Corrected with native exact
constant fold before the completion application and preservation of ir_node_limit.
Added a registry test for all200 distinct static signatures, duplicate requests,
sorted discovery and idempotent rederivation. Updated313 tests PASS; Clippy22609
finishing. First-run failure log retained; it is not counted as a pass.

### Completion runtime cases and valid-width refusal fixtures

Updated native61918 terminal0:313 tests/Clippy PASS. Resource-refusal inputs now
use the stated source encoding width, so the fixture tests admission without a
separate operand mismatch. Added80 shared runtime assertions: exact signed/
unsigned results, ties/all modes, NaN table sharing across planning policies,
missing/rejected interpretations, digest binding, source63, metadata distinctions,
resource ranges and namespace collision. Both JavaScript modules pass syntax
checks. Prospective total29447 (29367+80),UI430; no new WASM pass claimed yet.

### FP completion portable validation frame started

Stable checkout fast-forwarded to543b05450 after named-frame controllers closed.
Independent native audit matches compiled/listed/executed FP78 and binding313
populations and2449 source hashes. Focused binding arithmetic population17;
FP regression population12. Receipt prefix /var/tmp/axeyum-wasm-fp-completion-
native-v3-population-audit.json. Release85464/debug60940 builds running;
preexecution authority32 runtime/UI files,29447 prospective assertions,UI430.
Isolated native source-exponent controls84195 and completion key/resource
controls2249 started. Keep validation sources frozen while these run. Merge
hygiene14936 running. No actual completion-route WASM pass claimed.

### Completion portable frame complete; FP Real native normalization

Debug72388 and release12369 terminal0:each29447 Node/29447 Chromium/430 UI.
Release85464 build/target Clippy terminal0. Both-profile independent audit PASS:
2449 product/32 runtime sources at543b05450, raw/glue hashes, stage logs/exits/
counts, current package matches measured completion release. Native controls84195
(12 baseline) and binding controls2249 (17 baseline) terminal0; all4 isolated
edits kill exactly1 intended test each. Independent exact-edit/log/population
audits PASS. Receipt prefixes /var/tmp/axeyum-wasm-fp-completion and fp-to-integer.
All frozen frame drivers are terminal.

Native to_real reduces significand trailing zeros before checked fraction
conversion. to_real_sym performs bounded BV reduction, masks zero/exceptional
scaling inputs, and sends unit factors to unused multiply/divide branches.
Three new tests cover five formats (incl exponent62), signed zeros/fractions/
reduced powers/NaN/infinity and unsupported metadata. First focused15 PASS,
Clippy rejected a test naming similarity; corrected and extended focused15 plus
all-target Clippy44435 PASS. Full81 suite started. ADR6140 records the exact
contract; no new typed FP-to-Real route or universal native range claim.

### Typed FP-to-Real bridge implemented

Prior full81 native26774 terminal0 (140.18s). Enriched symbolic native regression
with dense1+ulp and its negative, including FP128 where unused multiplication
would overflow. Added fp_to_real with exact constant fold, normalized symbolic
producer, admitted node/depth/precision bounds and shared Real-valued completions.
Assigned-source accounting defers numeric work through bridge consumers.

Four new binding tests cover six structural formats, finite signs/zeros/reduced
powers, supported/unsupported metadata, NaN table sharing, missing models,
assigned dense FP128 exactness, finite tiny-value unknown and mixed Real/BV
completion model projection/digest replay. Updated FP81/binding317/Clippy46620
running. ADR6240 and guide record contracts. Actual WASM and isolated controls
remain required; constructed models are not search-discovery evidence.

Typed FP-to-Real native46620 terminal0:81 FP tests,317 binding tests and all-target
FP/WASM Clippy PASS on the dense-case-enriched source. Mixed Real/BV completion
projection and original-source digest replay passed. Actual WASM execution,
compiled population/source audit and isolated normalization/admission controls
remain next; no new portable coverage claim.

### FP-to-Real shared runtime prepared

Added82 prospective runtime assertions: exact finite component strings, assigned
zeros/dense FP128/reduced powers/custom exponent62, infinities/NaN completions,
finite numeric unknown, NaN table identity across planning policies, missing and
rejected models, metadata/resource declines, mixed Real/BV completions, namespace
collision and digest preservation. JavaScript syntax PASS. Prospective total
29529 (29447+82),UI430. Actual execution remains pending.

### FP-to-Real portable frame started

Stable checkout fast-forwarded to a486d4299 after prior completion-frame
controllers were terminal. Native81/317 compiled/listed/executed populations and
2449 product source hashes independently audited; focused populations15/20.
Receipt /var/tmp/axeyum-wasm-fp-to-real-native-v1-population-audit.json.
Release47063/debug39168 builds and native normalization controls13510/binding
format-depth controls13796 running. Preexecution authority33 runtime/UI files,
29529 prospective assertions,UI430. Merge hygiene36444 running. Keep validation
sources frozen while controllers run; no new portable pass claimed.

### 2026-12-12 remainder bounded constant arithmetic WIP

Replaced constant remainder exponent-aligned integer quotient with reduction
modulo twice the divisor, retaining quotient parity for nearest-even adjustment.
Negative exponent gaps return x when below half, otherwise use a significand-
bounded shift. Metadata is checked before shifts; constants use this exact route
instead of a host-float fallback. No symbolic/WASM remainder addition yet.
Two new regressions PASS (2 tests,81 filtered): all1024 pairs of IEEE(2,3),
compared to the separate host remainder implementation, and exact expected values
for extreme gaps in IEEE(15,113),(62,3),(63,3), including both operand signs and
signed zero. Removed newly unused BigInt import after focused compile warning.
Full FP tests and all-target Clippy running; log
/var/tmp/axeyum-wasm-remainder-native-v1.log. Changes remain uncommitted pending
broader verification and ADR. Prior turn was a requested status response, not
implementation progress.
FP-to-Real debug runtime receipt now terminal with successful browser/UI stages
and previous release package restoration. Release driver started under package
lock (session5189); independent frame audit still pending.

Remainder third focused regression PASS:1280 deterministic finite operand pairs
across F16,F32,F64,F128 and IEEE(62,3), compared to aligned full integer quotient.
Shares decode/pack helpers; not independent evidence for those helpers. Focused
population3 PASS,81 filtered. ADR6340 records algorithm and bounds; index regen
PASS. Full83 run still live (36211), including first two new tests; third added
subsequently and checked separately. FP-to-Real release5189 terminal PASS:
29529 Node/Chromium and430 UI. Independent artifact/source audit pending.

### 2026-12-12 symbolic remainder modular circuit WIP

Previous turn made code/test/ADR progress. Full earlier native83 and Clippy
completed successfully (remainder-native-v1.log), but source subsequently changed.
F32/F64 rem_iterative now uses modulo twice the divisor with repeated squaring:
eb steps,2*sb+4-bit registers, residue and quotient parity retained together.
Exceptional-case selection and nearest adjustment retained. Updated stale public
docs to actual validated F16/F32/F64 allowlist. F64 regression also compares the
constant reference to the independent host fmod/nearest-even implementation;
focused1 PASS,83filtered,0.60s (remainder-symbolic-host-v1.log). Earlier focused
four-test controller30315 still needs terminal poll; it compiled the first modular
revision. Full current84/Clippy started session18287, log remainder-current-native-v1.log. No WASM remainder exposure yet;
ADR for symbolic encoding and binding admission still required. Native changes
remain uncommitted until current-source gates finish.

Runtime independent audit PASS at frozen a486:2449 product and33 runtime hashes,
raw artifacts, generated web files, stage exit/log hashes, declared29529/430
counts in both profiles and installed release package. Receipt:
/var/tmp/axeyum-wasm-fp-to-real-runtime-independent-audit-v1.json. This audit does
not replace native/mutation control audits. All4 first-revision symbolic rem
tests PASS,80filtered,41.90s. Current full84 still live18287. ADR6440 records
symbolic modular choice and its limitations (no solver performance claim).

Current native remainder source full84 tests PASS,0failed/ignored/filtered,
136.90s; all-target FP Clippy PASS. Controller18287 terminal0. Log:
/var/tmp/axeyum-wasm-remainder-current-native-v1.log. These gates cover native FP,
not workspace integration, portable execution or unimplemented binding.

### 2026-12-12 typed remainder binding WIP

Previous turn committed native remainder2657da48e (verified7 files), full84 and
Clippy PASS. Added FpRemainder node, no rounding argument, backward lhs/rhs,
format metadata, typed result; native exact fold then symbolic construction.
Admission uses F16 scaled width42, F32/F64 register widths52/110; provisional
allocations1028+64peak and depth132+8peak require structural tests. Added two
binding tests: symbolic widths/nodes/depth in all3formats and ground7rem2=-1,
format declines plus JSON build. First build84535 started before tests (zero-test
success would not be evidence). Updated focused5549 is running, log
/var/tmp/axeyum-wasm-remainder-binding-v2.log; solver and binding compilation
observed live. Fixed test JSON to omit unsupported width field before binding
compile. ADR6540 and user guide added, not yet indexed/committed. Native rem_sym
stale comments and scratch-width check updated to actual2sig+4 modular width;
validated allowlist unchanged. Must rerun relevant native checks for this edit.
No portable build/runtime claim for remainder. Full binding/Clippy, query replay,
resource boundary/control tests, runtime suite and artifact audit remain next.

### 2026-12-12 remainder replay/resource/runtime cases

Prior turn made binding/test/ADR progress. Focused v2 controller5549 terminal0:
2tests PASS,317filtered,0.18s. Structural width/node/depth reservations covered
actual symbolic F16/F32/F64 circuits. Added third test for assigned original query
replay (7rem2 verifies -1,5rem2 rejects) and each construction-limit account
lowered to1; v3 controller77501 compiling (binding rustc observed), no result yet.
Added shared JS checkFPRemainder: prospective80 assertions (1capability,
3formats*7exact cases*3assertions,2replays*2assertions,4declines*2assertions,
4construction-limit assertions). Wired shared aggregator; both JS syntax checks
PASS. Prospective combined runtime29609=29529+80, UI430 unchanged; not executed.
Full native binding and FP/WASM all-target Clippy controller64526 started; log
/var/tmp/axeyum-wasm-remainder-full-native-v1.log. Source/compiled-population audit,
mutation controls, portable builds/runtime and integration remain outstanding.

Full binding320 PASS (4.87s,0failed/ignored/filtered) and FP/WASM all-target
Clippy64526 terminal0. Focused v3 remainder3 PASS,317filtered,0.24s. Final native
FP84 rerun90369 pending after rem_sym scratch-width guard/comment alignment.
Shared JS syntax checks PASS; portable runtime remains unexecuted. Status lane
condensed below3000bytes; detailed historical evidence remains in these notes.

### 2026-12-12 remainder portable frame34c started

Prior turn committed34c809912; verified11 files. Stable validation clean checkout
ff a486->34c; release44628/debug2893 builds running (targetClippy included).
Product source authority uses2483 tracked files including the34 runtime files;
previous frame2449 excluded runtime files, so this is a changed audit selection,
not34 new native files. Independent runtime authority fixed34files and29609
prospective checks=29529+80,UI430 before execution. Generated new debug/release
runtime drivers; debug restoration receipt correctly names prior FP-to-Real
release, not older completion frame. Neither driver executed yet.
Final current native FP84 controller90369 terminal0,165.64s,0failed/ignored/
filtered. Merge hygiene72218 available checks PASS; shape duplicates skipped,
kernel projection not answerable. Combined exit2 from pinned recount finding no
inventory subject; no pinned-count pass claimed.
Isolated F64 quotient-parity control53102 running via mutation_controls snapshot,
not shared source mutation. Baseline filter is one F64 regression; one isolated
parity edit must kill exactly that test. Receipt/audit pending. Both builds,
control and stable frame must be polled before advancing the validation checkout.

### 2026-12-12 remainder runtime first failure and correction

Previous turn advanced native/build/control evidence. Frozen34c debug runtime27494
terminalFAIL at Node stage: older wasm-ir-cases exact capability population lacked
fp_remainder. New checkFPRemainder runs before that assertion; separately executed
it against the generated debug Node module:80checks PASS. This is focused debug
Node evidence, not a full Node/browser/UI pass. Added missing expected node to
existing capability test; count unchanged. Failed v1 logs retained. Release44628
still live; do not alter stable checkout until its source verification completes.
Debug build/targetClippy2893 terminal0. Native parity53102 terminal0: baseline1
F64 regression green, isolated q_lsb=false kills exactly that test. Receipt exact
edit/source/population audit still pending. Corrected runtime frame needs new
source authority and v2 paths; no first-frame full runtime pass claimed.

### 2026-12-12 corrected remainder frame and explicit min/max native inputs

Previous turn fixed capability expectation, focused80debug PASS and parity audit
PASS. Full corrected Node suite1439 now terminal0:29609checks PASS, log
fp-remainder-corrected-node-v1.log. Stable release44628 terminal0, build5m49s
plus targetClippy. Stable ff cf70ffa5e; v2 product hash comparison establishes
only selected source change from34c is scripts/wasm-ir-cases.mjs (not native
code). v2 source/34-runtime authority fixed,29609/430 unchanged. v2 debug
build/runtime33733 reached browser; release build59150 started. Do not advance
stable while these run. v1 failed logs retained; v2 receipts not yet audited.

ADR6640: native min/max explicit BV1 signs for ordered (+0,-0),(-0,+0) pairs,
shared by consumer across same-format/operator applications. Existing native
constructors retain internal-symbol behavior; no new typed binding yet. Added
min_with_zero_signs/max_with_zero_signs sharing select_by_order, checks both
completion sorts even when inactive. Corrected stale per-application docs to
actual per-format/operator/ordered-pair choices. Focused2 PASS,84filtered,0.04s;
Clippy first declined two unreadable test literals, corrected separators then
focused2/all-targetFPClippy PASS (fp-minmax-native-v2.log). Full86 started;
log fp-minmax-full-native-v1.log. Native edits/ADR uncommitted pending full gate.
Next: nullary completion signature registry and typed min/max replay/projection.

### 2026-12-12 typed min/max completion registry WIP

Previous turn native min/max interface focused2/Clippy PASS; full86 still live.
Corrected remainder cf70 v2 debug33733 and release16567 terminal0:both29609
Node/Chromium plus430 UI. Release package installed locally; independent v2
source/artifact consistency audit started, no audit result yet.
Added FpSelect(kind min/max) typed node and native delegation to explicit zero
sign constructors. Generalized completion registry values to parameter vectors
so existing Float->BV/Real and new nullaryBV1 signatures share sorted discovery,
deduplication and model import. Two completion keys performat/operator, distinct
ordered pairs. Provisional allocation256/depth64 bounds, peak encoded width.
Structural test covers six formats/two operators; replay test checks4signatures,
ordered-pair and flavor independence, supplied interpretations and digest
stability. Focused binding5086 compiling, no test result yet. Exact node-population
expectation updated immediately; user guide appended. No portable min/max claim.

Corrected remainder v2 independent audit PASS after correcting audit profile-path
interpolation (first attempt sought missing v1 receipt and failed; no product
change). Receipt runtime-independent-audit-v2.json binds cf70,2483 selected product
files (including runtime),34runtime files, retained raw/glue, stage log hashes/
exits/count markers and installed measured release package. Native min/max full86
PASS,0failed/ignored/filtered,150.53s;16776 terminal0. Typed focused5086 terminal0:
2structural/replay tests PASS,320filtered,0.22s. Full binding/FP+WASM Clippy91111
running; log fp-select-full-native-v1.log. No portable min/max pass yet.

### 2026-12-12 min/max projection and runtime cases

Previous turn implemented typed selection and generalized completion parameter
vectors. Full binding322 and FP/WASM Clippy91111 terminal0 (4.67s tests).
Added dedicated nullary completion model projection test, building native model
functions then replaying original source/digest; repeated select nodes share the
same native term, two completions deduplicated. Focused projection48512 PASS,
1test/322filtered,0.36s. Current full323/Clippy controller started, log
fp-select-full-native-v2.log; must use this newer frame for final claims.
Added shared checkFPSelect runtime module: prospective102 assertions (1capability,
3formats*2operators*4ground cases*3assertions=72,3formats*7plan/replay assertions
=21,2non-IEEE declines*2=4,collision1,missing choices1,resource2). Wired shared
runtime and updated exact node capability expectation in same source frame.
Both JS syntax checks PASS. Prospective combined29711=29609+102,UI430;
not executed. Native/typed additions and ADR6640 remain uncommitted.

Current min/max binding323 tests PASS,0failed/ignored/filtered,4.72s. FP/WASM
all-target Clippy PASS,3170 terminal0. Native FP86 source gate remains applicable;
no native edits since that run. Portable min/max remains pending.

### 2026-12-12 flat-sequence admission foundation

Prior turn committed9027da3f2; verified14 files. Frozen stable ff9027, source
selection2484files including35runtime files; prospective29711=29609+102/UI430.
Debug92573 build/targetClippy terminal0; debug runtime14696 started, reached glue.
Release build started separately, still needs terminal poll. Merge hygiene started
separately; pinned no-subject limitation remains applicable until new result.

Typed string review found native admitted evaluator explicitly rejects Seq sorts.
Before adding wire constructors/replay, ADR6740 extends admitted evaluation to
flat sequences over supported scalar element keys. Node admission recognizes
those sorts; vector slots reserved before copies/concat; per-element admitted
copies preserve numeric policy; owning-sort canonicalization handles scalar
sequence elements; checked bit sums/linear construction work. Native legacy and
bounded routes share sequence helpers. Nested Seq values explicitly declined.
First compilation failed because apply() lacks admission parameter; corrected by
calling shared helpers with unbounded policy from legacy apply and bounded policy
from operation(). Failed v1/v2 logs retained. Focused2 and initial full153/Clippy
PASS. Strengthened512-byte fixture detects missing vector reservation via zero
consumption; added assigned/shared concatenation and nested decline. Full153 v2
PASS/Clippy (9.04s). Enriched same comparison test to all6 scalar element families
(BV18,Bool,Int,Real,Float,rounding mode); full153 v3/Clippy51823 running. Changes
uncommitted; native structural/control audit and typed string codecs/construction/
model projection remain required. No new string browser API claimed.

Final enriched sequence source full153 IR tests PASS,0failed/ignored/filtered,
9.26s; all-targetIRClippy PASS,51823 terminal0. These native IR gates do not
validate workspace consumers or yet-unimplemented typed string codecs.

### 2026-12-12 typed string boundary WIP

Previous turn committed5459ff2f0 native sequence admission (verified7files).
Min/max9027 both portable profiles29711Node/Chromium+430UI now PASS; independent
2484 selected product/35 runtime file, raw/glue/log/count/package audit PASS.
Sequence storage1132 baseline1 and2 isolated removed guards eachkill1 intended
test; independent exact-edit/source/log/population audit PASS at5459.

ADR6840: typed String(code_points),StringVariable,StringConcat,StringLength,
exact0..=0x2ffff codec including surrogates; native Seq(BV18), balanced literal
construction, separate sequence-length/retained-payload shape fields,4k materialized
length admission and assigned-shape recomputation. Generic ITE carries max string
length; Eq/ITE retain native sort checking. Query literal/matching/variable lookup
and model projection include strings; functions remain scalar-only in this slice.
String-bearing direct builds use native admitted shared memo. Added public native
eval_with_memo_admitted with arena/assignment/budget contract; scalar entry delegates.
Sequence output vectors have no numeric component precision; lengths use integer
length bits, equality sums per-element comparison work. Native test covers1024
assigned chars/doubling,shared memo and zero-work cache-hit decline. Full154 IR
and Clippy99338 PASS (9.10s).

Initial binding compile50135 found missing leaf reference arms; corrected String/
StringVariable references. First v2/v3 builds compiling dependencies/solver; v3
21460 focused3 includes exact NUL/surrogate/non-BMP/alphabet points,balanced native
structure/evaluation through4096points,assigned replay and materialized doubling
admission. No focused result yet. Full binding/IR+WASM Clippy67767 queued before
projection test was added. Projection4137 now queued for exact and empty string
models replay/digest; need newer full population after it. Existing exact node
capability expectation updated; JS syntax PASS. User guide appended; no string
runtime module or portable pass yet. Product edits and ADR uncommitted.

### 2026-12-12 string search exposed native preprocessing cost-probe panic

Focused strings21460 PASS:3tests,324filtered,0.26s. Literal structure/evaluation
includes4096points. Projection4137 PASS:1test,326filtered,0.35s, exact and empty
models replay original digest. First full327 run325pass/2fail: advertised binding
population fixtures omitted string. Added real fixtures, preserving full expected
population checks; v2 full326pass/1fail now reaches native string search panic.
Backtrace25830 identifies auto::reduction_shrinks_encoding -> lower_terms ->
lower_symbol Seq unreachable. No wrong SAT/UNSAT verdict observed.

ADR6940 adds canonical axeyum_bv::first_unsupported_sort preflight to the optional
cost probe's existing feature/deadline screen, on both original/reduced terms.
Native regression covers Seq both directions plus actual supported Boolean
positive/negative cost comparisons. Native solver focused71921 compiling;
updated binding full327/IR+solver+WASM Clippy38337 started, log
strings-full-native-v3.log. All solver/full, frontier/workspace gates required
for dispatch edit remain outstanding. Old v1/v2 failures retained.
Updated JS advertised binding-kind expectation to include string; syntax PASS.
No shared string runtime module yet. Product edits/ADRs6840+6940 uncommitted.

### 2026-12-12 string native checkpoint ready

Corrected full binding327 PASS,0failed/ignored/filtered,6.31s; IR/solver/WASM
all-target Clippy full features PASS,37950 terminal0. Includes strengthened
assigned4096+tail overflow and4097literal refusal cases. Native IR154/Clippy
PASS remains current. Cost probe71921 focused1 PASS,2011filtered,0.22s.
Full solver/full then progress_frontier controller14012 live; source Rust frozen
since it started. Required string frontdoor/workspace gates still outstanding.

Added checkStrings shared runtime module, prospective148 assertions:3capability,
5exact cases*4=20,balanced1000literal3,3assignment states*2=6,2search models*4=8,
literal/codec bounds4,doubling2,reduced accounts4,ITE2,32reference concat/length
cases*3=96. Combined29859=29711+148/UI430; no portable execution yet. JS syntax
checks PASS, exact node and binding-kind population expectations updated. Native
string search observed successful current replay; no claim for every string
operator/workflow. Runtime/build/control source authority remains next.

### 2026-12-12 frozen string portable/control frame cdc

Committed cdc36734c, verified20 files. Stable validation clean ff9027->cdc;
selected product authority2486 files (adds ir_strings.rs and wasm-string-cases),
runtime authority36 files, prospective29859=29711+148/UI430 fixed before execution.
Debug build/targetClippy16171 running. Isolated cost-guard control88565 running
from stable snapshot: baseline filter1, remove canonical sort preflight, require
exactly encoding_cost_probe_uses_native_sort_preflight death. No result yet.
Merge hygiene2717 running after ff; pinned recount remains separate/no-subject
until inspected. Full solver/frontier14012 still live in active checkout, same
native Rust source as cdc; last output kernel-construction tests exceeded60s,
not a terminal timeout. Required frontdoor/workspace/MSRV/final gates remain.
Release string build/runtime drivers prepared, not started yet. Stable checkout
must remain frozen until current controls/build/runtime jobs close.

### 2026-12-12 string runtime correction and next native export work

Previous goal turn committed cdc and recorded49aa. Native broad14012 terminal143
without final test summary; frontier not reached, cause not established. Retained
solver-gates-v1.log. Restart82110 same full population then frontier, currently
live. Debug16171/release96235 builds/targetClippy terminal0. First debug runtime
62897 terminalFAIL at exact string model JSON-object comparison; returned native
values were correct (empty and [0,65,55296,196607]), both SAT+verified replay.
Native JSON sorted object keys while expected object insertion order differed.
Changed assertion to explicit kind and exact code-point fields; still148 checks.
Focused corrected Node module148 PASS against retained cdc debug package; full
corrected profile runtime remains pending. Do not count failed v1 as pass.
Cost control88565 terminal0:baseline1, remove canonical sort preflight kills exactly
auto::tests::encoding_cost_probe_uses_native_sort_preflight. Audit pending.

Native writer review before export exposure:RealConst used i128-only accessors,
SeqEmpty lacked owning-sort qualification,nullable Apply rendered empty parens.
ADR7040/new code addresses these. New ordinary wide test first found decimal
parser unsupported above i128; added bounded exact decimal promotion through
shared pool, then constant-fold division panic observed. Checked fold falls back
to native RealDiv when it cannot represent result. Removed narrowing accessors
from floor/integrality/error text. Correction: the initial hypothesis that wide IntToReal reaches expect() was
not reproduced. The existing wide-operand dispatch returns Unsupported first.
Reverted the redundant production change; new regression preserves that explicit
decline. No IntToReal panic was observed. Existing writer focused5
PASS at v4,252filtered,0.07s. Earlier v1/v2/v3 failures retained:unsupported
initial decimal,division panic,then test misclassified negative i128 boundary
as necessarily promoted. Expanded to both2^127/2^128 signs/boundaries; tests use
admitted exact evaluation. Another test assumed FP(4,4) declined but it succeeds;
changed decline fixture to the explicit native exp>=63 boundary. Full SMT/IR/
Clippy31009 running (export-full-native-v2.log), prior fullv1 failed two test
expectations. New native work remains uncommitted, separate from string test fix.
Native export route needs output/work/storage admission and namespace review
before public exposure; no new WASM writer claim.

### 2026-12-12 corrected string frame audited; native export foundations

Corrected stable e0a9 debug72557/release57777 terminal0:29859 Node/Chromium and
430UI in each. Independent strings-runtime-independent-audit-v2.json PASS binds
2486 selected product/36runtime hashes,raw/glue/stage logs/counts/local measured
release package. Only selected change from cdc was JS object-field comparison;
failedv1 kept. Cost-control independent audit PASS,exactremoved sortguard and
baseline1/mutant1 one intended death atcdc.

Debug full82110 also terminated143 without summary. Scope-specific journal
confirmed both original full scopes hit8G MemoryMax and OOMPolicy stopped them:
run-p1636471-i5831023 and run-p1653615-i5844164,oom-kill,8Gpeak. Second log also
marked pathological_overbound_stays_terminal_under_every_policy FAILED before
termination; captured details lost with aborted summary. Isolated exact oldcdf
binary64999 passed1test/2011filtered,10.86s. This does not explain or erase the
parallel failure. Full population serial release16G84323 started; same assertions,
no tests skipped; frontier follows only on success. Source changed ResourceLimit
classification after gate began, so current-source applicability needs recheck.

Native export foundations:all SMT package suites380 PASS (96+16+5+5+257+1doc),
IR155 PASS; latest current SMT380/binding328 and IR/SMT/WASM all-targetClippy49583
PASS. Writer focused90114 5PASS/252filtered,0.05s includes correct owning empty
sorts and both0/1 nullary interpretations. Full328 covers ordinary large decimal
front-door cases with valid verdict or explicit unknown. New numeric resource
case first exposed prototype's Unsupported->error classification; changed to
existing SmtError::ResourceLimit, preserving unknown, then passed. No new error
variant needed. Clippy explicitLimits::default fixes applied. Common small writer
path keeps small accessors behind !is_big; promoted values use shared exact pool.
IR final-current155 rerun started for style-clean source, log export-ir-final-v6.
Native writer/parser/test/ADR work still uncommitted, separate from string frame.
No bounded WASM export API yet:output/work/storage admission and namespace review
remain before exposure. Required broader/frontdoor/workspace gates remain.

### 2026-12-12 native serialization checkpoint verified

Current native package v6 passed SMT380 (96+16+5+5+257+1doc),binding328 and
IR/SMT/WASM all-targetClippy;49583 terminal0. Strong writer5/252filtered PASS,
90114 terminal0. Final-current IR155/0failed/ignored/filtered PASS,9.20s,67167
terminal0. Native writer/parser and ordinary front-door regression ready for
checkpoint; bounded WASM export and namespace review still pending.

### Export namespace review, 2026-12-12

Native checkpoint `0f0981645` verified:10 named files. Source review found
shared-definition freshness reserved symbols but omitted declared functions.
Added ordinary shared-BV-term/declared-function regression:
`writer_reserves_declared_function_names_for_shared_definitions`. Baseline
`/var/tmp/axeyum-wasm-export-namespace-baseline-v1.log`:0pass/1fail/257filtered,
exit101. Writer now reserves all reachable declared function names before
generating definitions. Full SMT package controller1877/log
`/var/tmp/axeyum-wasm-export-namespace-fixed-v1.log` running at this update.
No new WASM export route; output/work/storage admission remains pending.

### Native streaming export checkpoint, 2026-12-12

At `761b6b2fe`, two writer controls completed terminal0(controller51291).
`/var/tmp/axeyum-wasm-export-writer-controls-v1-receipt.json` records eight
build/run calls. Removing promoted-Real dispatch kills only
`writer_round_trips_promoted_rational_components_without_small_accessors`;
removing declared-function reservation kills only
`writer_reserves_declared_function_names_for_shared_definitions`. Each focused
baseline1 and mutant1; mutant101,build0. Independent exact source/edit/hash/
population/classifier audit PASS:
`/var/tmp/axeyum-wasm-export-writer-controls-v1-independent-audit.json`.
No current-refactor or full-package mutation claim.

ADR7140 replaces inline rendered-subtree memo with direct iterative token
emission into a fallible fmt::Write sink. Naming/planning/syntax stay native.
Deep8192-not chain emits49156bytes with linear sink calls; limit17 refuses
before full traversal. SMT package controller42908 terminal0:
`/var/tmp/axeyum-wasm-export-streaming-native-v1.log`:97+16+5+5+258+1=382,
zero failures/ignored/filtered. Clippy v1 rejected items_after_statements for
test DEPTH; moved constant before statements, v2 controller10159 running.
Numeric/sort/name buffers and whole-script planning still require admission.
No new public WASM route; quantifier scope/datatype spelling review pending.

Frontdoor controller97505 terminal0,log
`/var/tmp/axeyum-wasm-export-frontdoor-gates-v1.log`:corpus_regression2,
online_string_front_door48,qf_slia_fixed_splice82,stoi_len_abstraction13,
word_first_fallback13 (all full;158total). Built before streaming refactor.
Release gate84323 terminal0,log
`/var/tmp/axeyum-wasm-export-solver-gates-v3.log`:full solver2012PASS276.76s,
frontier12PASS174.47s. Broad solver compiled before final parser classification;
not a final current-source full gate. Frontier-generated five tracked metrics
were copied with hash receipt to `/var/tmp/axeyum-wasm-export-frontier-v3-retained`
and only these known test-owned outputs restored after terminal completion.

Streaming Clippy v2 controller10159 terminal0:all-target SMT -D warnings PASS.

### Whole-script sink, 2026-12-12

ADR7240 adds native `write_script_into` with caller-owned fmt::Write. All
preamble/declaration/parameter/shared-definition/assertion/check-sat writes
propagate refusal; the existing String API wraps it. Removes whole-preamble,
parameter-list and body temporary output Strings. Sort/name/numeric local
buffers and arena planning are still independently unbounded by this sink.
No WASM API or full resource guarantee follows.

Every-byte-boundary regression uses declared U,constants,functions,array
selection,shared BV addition and two assertions. Accepts exactly full length
or greater; all shorter allowances return error without exceeding allowance.
Full output reparses. Controller53325 terminal0,log
`/var/tmp/axeyum-wasm-export-script-sink-native-v1.log`:98+16+5+5+258+1=383
PASS,zero failed/ignored/filtered. Initial compile warned about now-unused
fmt::Write import; removed. All-target Clippy -D warnings controller56824
terminal0,log `/var/tmp/axeyum-wasm-export-script-sink-clippy-v1.log` PASS.

Broad gate driver20358 was started at a11f10658:serial release full solver16G
then workspace release lib. That source frame predates whole-script sink;
source applicability must remain explicit.

### Native export admission, 2026-12-12

ADR7340/native `write_script_with_limits` adds typed ExportLimits/ExportLimit:
reachable nodes,argument edges,numeric component precision,source-name bytes,
expanded sort components,work,storage and appended output. Node/edge metadata
is admitted before growth; names before copies; sort expansion uses an iterative
preflight and declines depth>128 before recursive legacy formatting. Promoted
component_bits reads metadata without materializing pooled values. Numeric
conversion work/scratch are charged live per rendered occurrence. Output is
fallible and partial output is discarded; allocation refusal is Storage.
Logical reservations are conservative accounts,not a measured allocator or
hard CPU/time guarantee. Explicit address/edge/counter restrictions decline.
Unlimited writer behavior stays available; function-name sorting borrows names.

Tests cover all eight allowances,exact output boundary,ordinary promoted-real
formatting work,unused arena terms and overdeep interned sort refusal. Initial
test fixtures needed correction:borrow String names for bv_var; construct nested
array symbols through general declare rather than scalar-component convenience
builder; use a variable equality because parsed identical constants fold true.
These were fixture errors,not native product findings. Logs v2/v3 compilefail,
v4 100pass/2fail retained. Final native v5 controller92981 terminal0:
`/var/tmp/axeyum-wasm-export-admission-native-v5.log`,102+16+5+5+258+1=387PASS,
zero failed/ignored/filtered. Clippy v1 rejected wildcard import and missing
unit-branch semicolon; corrected. V2 controller86954 terminal0 all-target
-D warnings PASS,`/var/tmp/axeyum-wasm-export-admission-clippy-v2.log`.
Binding controller85534/log
`/var/tmp/axeyum-wasm-export-admission-binding-v1.log` running at this update.
Isolated budget-guard controls and portable native-export adapter remain next;
no new public WASM export or semantic-parity claim.

Driver20358 a11f full solver terminal summary2012PASS285.03s; workspace
release stage started. Later writer/admission changes are outside that full run.

### Canonical WASM query export, 2026-12-12

Active worktree moved to `wasm-smtlib-export-2026-12-12`, branch
`agent/wasm/smtlib-export-2026-12-12`, forked at cf60f7a62. This keeps original
workspace/control source fixed. Original native binding85534 terminal0:
328PASS5.76s. Admission controls42153 terminal0:8 population guards plus live
numeric-work and sort-depth guards,three focused baselines,26build/run calls,
each mutant kills exactly1 selected test. Independent exact source/edit/hash/
exit/population classification audit PASS:
`/var/tmp/axeyum-wasm-export-admission-controls-v1-independent-audit.json`.
These controls establish cf60,not later canonical/wire changes.

ADR7440 adds native canonical export receipts with disjoint identity-derived
symbol/function/sort names,stable reachable identity maps and ALL header.
Legacy source-name output unchanged. Ordinary native same-name user/internal
symbols produce duplicate source-name declarations; canonical output distinguishes
them and function names,with all16 Boolean model interpretations independently
evaluated before/after reparse. Sort mapping covers quoted names and unused
declarations. Native v2 had fixture u128/value type mismatches; corrected.
Native v3 controller89798 terminal0:
`/var/tmp/axeyum-wasm-export-canonical-native-v3.log`,104+16+5+5+258+1=389PASS.

New query_json op export_smtlib reuses full original source admission/planning/
digest checks and serializes all assertions/assumptions. Maps retain source-node
aliases and declaration/signature indices,including completions. Mapping work/
storage and JSON result volume are independently admitted; serializer counting
sink reserves common envelope space and never returns partial text/maps.
No solver verdict or kernel admission. Native typed source has no quantifier/
datatype builders; no arbitrary-native semantic-parity claim.

Binding v1 controller75669 terminal101:330PASS/1FAIL. The test assumed one parsed
assertion for a Seq declaration. Source review of declare_seq_symbol shows the
parser packs Seq and inserts one canonical well-formedness assertion in both
flat/incremental views. Corrected test checks uses_bounded_strings,source syntax
assert count1 and exact parsed count2 for sequence (1 for Real). Added escaped
name/result-counter test. V2 controller83492 terminal0,332PASS5.22s:
`/var/tmp/axeyum-wasm-export-adapter-binding-v2.log`. Native Clippy v1 rejected
planner line count and one missing unit-branch semicolon; scoped annotation and
semicolon fixed. Clippy v2 controller9695 terminal0 for SMT/WASM all-target
-D warnings. Final-source v3 controller83377 running at this update.

`scripts/wasm-export-cases.mjs` added to shared runtime authority; both JS files
pass node --check. It covers mappings,digests,complete Boolean UNSAT export,
wide rationals,exact strings,output/result refusals and ceilings. No portable
execution/build claim yet. User guide and crate README document source maps,
ALL consumer requirement,limits and serialization assurance.

Final current-source Clippy v3 controller83377 terminal0:SMT/WASM all-target
-D warnings PASS16.91s. Shared JS module includes serialized-response refusal
with escaped source names; node syntax checks PASS. Portable runs still pending.

### Portable export frame v1 and catalog correction, 2026-12-12

Validation tree fast-forwarded e0a9->e81a1d04c. Merge hygiene terminal0:
`/var/tmp/axeyum-wasm-export-merge-hygiene-v1.log`,available checks PASS;
shape duplicate binary absent and kernel projection not answerable. Pinned
recount exit2,no pinned array subject (not a pass). Preexecution authority
`/var/tmp/axeyum-wasm-export-runtime-v1-authority.json` pins37runtime files and
prospective29924=29859+65,UI430. Selected product authority pins2491files,
including .cargo config; aggregate algorithm stated in JSON.

Debug build91509 terminal0 plus target Clippy,logs
`/var/tmp/axeyum-wasm-export-debug-build-v1.log`. Release18631 still running.
Debug runtime39072 terminal1 at Node:old `wasm-query-cases.mjs` exact method
catalog expected4 whereas implementation advertises5. This is a stale fixture,
not an observed native export semantic defect. Source/retained raw/glue/stage
logs kept under export-runtime-debug-v1. No Chromium/UI stage ran; prior local
strings release package not replaced. Focused actual debug Node invocation
`/var/tmp/axeyum-wasm-export-focused-node-v1.mjs` terminal0:65PASS,log sameprefix.
Correct exact catalog by appending export_smtlib; do not weaken equality. This
is the only product/test change for prospective v2; expected count unchanged.

Six isolated wire/canonical controls74479 launched from frozen validation e81:
namespace identities(2),variable aliases,digest equality,response byte sink and
ceilings. Snapshots only;record three relevant source hashes per build/run.
Root stays frozen until control completion. V2 build/runtime frame follows;
no whole-profile portable pass or deployment claim.

Portable release build18631 terminal0:release8m54s,target Clippy0.64s. Both v1
portable build coordinators passed. New65-case focused Node run passed; full
v1 debug runtime failed only at old exact method catalog fixture. Correction
committed4a9697b89 (4 files verified). V2 prospective manifests/helpers prepared:
`/var/tmp/axeyum-wasm-export-runtime-v2-{authority,product-sources}.json`,
2491selected product/37runtime hashes,29924expected per profile plus430UI.
Selected product comparison e81->4a9697 proves only wasm-query-cases.mjs changed.
Frozen validation root cannot advance until wire74479 terminal;no v2 runtime
claim yet.

Installed missing wasm32 standard library for existing Rust1.88 toolchain.
MSRV target check52903 terminal0,log
`/var/tmp/axeyum-wasm-export-msrv-1.88-target-v1.log`:explicit Cargo/rustc1.88
versions,locked/offline check -p axeyum-wasm --target wasm32-unknown-unknown,
2m56s. This is target typechecking,not runtime/tests/full-workspace MSRV.

### Export portable/wire checkpoint complete, 2026-12-12

Wire74479 terminal0 at frozen e81a1d04c:4 focused baselines,6 mutants,20build/run
calls. Every mutant builds and kills exactly1 selected regression. Independent
three-file baseline/individual-edit identities,log hashes,exit/population/death
classification audit PASS:
`/var/tmp/axeyum-wasm-export-wire-controls-v1-independent-audit.json`.
Partial5-of6 audit retained separately with complete=false;final covers6of6.

Validation tree then fast-forwarded e81->4a9697b89. Selected product comparison
proves only scripts/wasm-query-cases.mjs changed (exact catalog5,not weakened).
Merge hygiene10783 terminal0,available checks PASS;shape duplicate binary absent,
kernel projection unavailable. Pinned recount exit2,no array subject,not a pass.
V2 debug55752/release64871 builds and target Clippy terminal0;cached unchanged
Rust product files,0.50/0.41s builds and0.36/0.27s Clippy.

Debug runtime92119 terminal0;release runtime23008 terminal0. Each actual
29924Node+29924Chromium+430playground assertions PASS,logs/receipts under
`/var/tmp/axeyum-wasm-export-runtime-{debug,release}-v2`. Raw WASM copies retained
in portable cache export-runtime-{debug,release}-v2-retained;both generated
glue targets hashed before/after stages. Debug restored measured e0a9 strings
package,release installs only locally measured4a9697 package. No deployment.

Independent audit PASS:
`/var/tmp/axeyum-wasm-export-runtime-independent-audit-v2.json`:2491selected
product/37runtime source hashes plus aggregate,source revision,raws,Node/web
glue,controller/stage-log hashes,exits/exact counts,debug prior-package backup
and installed release package. Audit count/status parser also positive1 and
negative2 refusals verified (incidental expected number and failed status),
receipt `/var/tmp/axeyum-wasm-export-runtime-count-controls-v2.json`.
Native389/binding332 semantic tests and isolated controls remain separately
scoped. No universal theorem,interoperability,full migration or percentage claim.

### Older workspace gate terminated, 2026-12-12

Driver20358 terminal143 in workspace release lib stage (first solver2012 pass
retained). Kernel binary axeyum_lean_kernel-3877d7f3491f4889 had no final summary;
last active test was creal_point::creal_point_tests::
a_theorem_here_proves_only_its_own_statement. Scope
run-p1759817-i5949803.scope exact journal/manager properties confirm oom-kill,
MemoryMax=MemoryPeak=17179869184,04:36:17->05:37:04 EST. Receipt:
`/var/tmp/axeyum-wasm-export-workspace-resource-audit-v1.json`. Initial recent
journal window had no matches and was not evidence of absence;exact failed
scope lookup established cause. Overall workspace gate is incomplete.

Launched same compiled release kernel test in isolation under the same16GiB
scope via cargo-serialized AXEYUM_CARGO_BIN,controller96118/log
`/var/tmp/axeyum-wasm-export-kernel-point-focused-v1.log`. Observed running1test;
no pass/failure conclusion yet. Per-test demand versus process accumulation is
unestablished. Read prelude-build-cost guidance and test source;no kernel code
or test assertions changed. Export-specific native,portable and control passes
remain separately scoped and do not substitute for this workspace gate.

Kernel isolation96118 terminal0:1PASS/2654filtered118.09s under same16GiB ceiling.
This does not explain/erase full-workspace OOM or establish accumulation as cause.
Started full workspace release lib retry3996,standard24GiB cap,serial,locked/
offline,all tests selected. Frozen source4a9697b89 in portable validation tree,
2491selected product hashes checked before/after. Controller
`/var/tmp/axeyum-wasm-export-workspace-24g-v1.py`,log sameprefix. No test removals
or production kernel changes. Gate remains unverified until final summaries and
source checks pass.

### Flat scalar sequence checkpoint, 2026-12-12

ADR7540 adds sequence_empty/unit/concat/length over six scalar sorts. Native
evaluation and shared memo are reused;per-source encoding preserves String
aliases. Nested elements decline;length4096;retention charges128 logical bytes
plus precision per element. Free generic variables/models remain pending.
Native v3 log /var/tmp/axeyum-wasm-sequences-native-v3.log:338PASS,0failed/
ignored/filtered,5.42s. Clippy v1 log successful1m20s;MSRV v1 log Rust1.88
WASM target successful9.81s,with existing CNF dead-code warning. Prospective
159 runtime assertions are not yet portable evidence. Isolated reservation
control and actual debug/release runtimes pending. Workspace coordinator1870636
and cargo1870676 confirmed live;frozen validation source unchanged.

### Sequence validation and next boundary, 2026-12-12

8215aa4ac committed14files,stat verified. Source tree now frozen for sequence
debug build71720/controller1898336 and runtime72532;raw and all selected product
source hashes pinned. Prospective30083Node/Chromium+430UI;38runtime sources.
Prior export release package copied into ignored local pkg only after every
receipt hash matched;debug controller restores this measured package. No run
pass claimed. Slot mutation14136/controller1897798 uses harness snapshots,
recorded build/run source+log hashes;independent audit helper prepared.
Both controllers and workspace1870636 verified live.

New implementation worktree wasm-sequence-models-2026-12-12 created from8215,
leaving validation trees unchanged. ADR7640 Proposed records required owning
element sorts,source wire aliases,balanced literals,expanded-node/vector/numeric
admission and original-model replay. Current generic variable/model API is
absent;this review does not establish a solver defect or implementation pass.

### Generic sequence models and native owning-sort repair, 2026-12-12

Implementation in wasm-sequence-models adds sequence literals/variables over six
scalar sorts. Literal expansion is balanced and pre-admitted;embedded scalars
count toward MAX_NODES and native helpers/retained slots carry separate charges.
Assignments carry owning sorts even when empty. Projection uses each scalar's
existing exact codec,then original-query replay;generic aliases are preferred
over String aliases of the same native symbol. Function signatures stay scalar.
New portable module has prospective67 checks,not yet executed.

Native IR regression logs /var/tmp/axeyum-wasm-sequence-owning-sort-before-v1.log
and ...sequence-mixed-sort-before-v1.log each built/ran1 and failed:valid empty
Seq(Bool) rejected as Seq(BV18),and a mixed Bool/Int assignment accepted. These
are admitted evaluator findings,not evidence of an observed wrong solver verdict.
Core repair defers sequence payload validation to owning-sort canonical_copy,
after vector admission,and checks every scalar element. Full IR after log
/var/tmp/axeyum-wasm-sequence-owning-sort-after-v1.log:157PASS,0failed/ignored/
filtered,9.71s. Binding native v1:339PASS/3FAIL(two capability populations plus
empty owning-sort replay). Populations extended without weakening equality.
Binding v2 /var/tmp/axeyum-wasm-sequence-models-native-v2.log:343PASS,5.77s;
IR/WASM all-target Clippy still running33216. MSRV34457 queued/running,not a pass.
Four snapshot controls prepared in sequence-model-controls-v1.py:owning-sort
branch,every-element check,generic alias preference,expanded helper accounting.
They must run from the committed implementation;no mutation result claimed yet.

Earlier frozen8215 flat constructors:debug71720 terminal0;runtime72532 complete
actual30083Node+30083Chromium+430UI PASS. Independent audit
/var/tmp/axeyum-wasm-sequences-debug-independent-audit-v1.json validates2493
product/38runtime sources,raw,all glue,controller/stages/exits/exact counts and
restored measured export package. Initial audit expected JSON while CDP helper
prints JS objects;corrected exact full-match parser with positive1/negative2
controls. Slot14136 terminal0,one baseline and one built mutant killing exactly
1selected test;independent source/edit/log audit
/var/tmp/axeyum-wasm-sequence-slot-independent-audit-v1.json PASS. Release94136
and follow-on runtime10856 running;source stays frozen. Workspace3996 still
running on separate4a9697 frame;partial crate passes do not establish full gate.

Binding v2 tests343PASS but batch terminal101:IR test hex literal formatting
violated Clippy unreadable_literal. Grouped the same literal's digits;no value
change. Added pre-projection expanded model-node accounting with positive/
negative boundary regression. Native v3 log ...sequence-models-native-v3.log:
344PASS,0failed/ignored/filtered,5.74s;IR/WASM all-target Clippy45023 running.
MSRV34457 terminal0:explicit Cargo/rustc1.88,locked/offline WASM target check
PASS1m59s,typechecking only. Five snapshot controls now prepared,including
pre-projection element counting;no control pass claimed. JS syntax checks PASS
for new67-case module and changed catalog/runtime files. The prospective full
profile count is30150=30083+67;this is not execution evidence.

Native v3 batch45023 terminal0:344binding tests plus IR/WASM all-target
Clippy-Dwarnings PASS59.02s. Final read-only formatting check found one test
assertion needing line wrapping;named-file rustfmt applied,semantics unchanged.
Plan/ADR generated checks PASS;preexisting duplicate ADR0166/0167 retained.

### Native array repair before structured exposure, 2026-12-12

New worktree wasm-array-admission from99f keeps model controls/runtime roots
frozen. ADR7840 fixes five native regressions:Bool/BV1 complete-domain arrays
equal pointwise but structural Eq false;constant FP/RMode elements inferred as
physical BV sorts;257-bit index selected compact u128 representation and valid
store/select panicked. Before logs array-extensional-before-v1:0PASS/2FAIL;
array-owning-before-v1:0PASS/3FAIL,2filtered. These are evaluator findings.
Compiled99f WASM front-door observation array-ground-frontdoor-before-v1.json:
positive equality returns error(array SAT original replay false);negative
returns expected unsat. No observed wrong solver verdict.

New native helper compares total maps across compact/generic representations,
uses actual finite coverage and owning constant-array sorts. Int/Real domains
are infinite;Bool/BV/RMode/valid FP cardinalities are known. Unknown carriers
with ambiguous full coverage decline;unequal constants over nonempty SMT
carriers are already different. Native representation Eq/Hash remains unchanged.
Legacy evaluation remains unbounded;no admitted/typed array JSON API introduced.

Focused after-v1 did not build(Cow temporary coercion);corrected explicit scalar
borrows. After-v2 focused5PASS. Native-v1 did not build(a test used wrong sort
declaration method);corrected actual declare_uninterpreted_sort API. Native-v2
all303 tests PASS across11 nonempty binaries,then Clippy found two style issues;
corrected. Clippy-v2 PASS7.60s. Added explicit nonempty opaque-carrier boundary
case;native-v3 all303PASS,Clippy-v3 PASS6.68s. All0failed/ignored/filtered.
Binding v1 345PASS;v2 validates final native change:345PASS5.07s and IR/WASM
all-target Clippy PASS0.80s. MSRV97329 terminal0:explicit Cargo/rustc1.88 WASM
locked/offline check PASS1m49s,typechecking only. Final v2 commands wrap each
heavy Cargo job individually;batch supervisors alone reserve slots and do not
prove a process memory cap for bare inner Cargo commands. No such cap claimed.
Seven snapshot controls prepared;must run from committed source,not yet evidence.
Four prospective SMT-LIB runtime cases bring full profile to30154;not yet run.

### Sequence checkpoints independently audited, 2026-12-12

Five controls32912 terminal0:5baselines/5built mutants,each kills1,20calls.
Independent audit sequence-model-controls-independent-audit-v1.json PASS:four
source-file hashes per call,exact individual edits,builds,logs,populations/deaths.
Model debug runtime v2 at ea66 terminal0:actual30150Node/Chromium+430UI PASS.
Independent sequence-models-debug-independent-audit-v2.json PASS:2494product/
39runtime sources,raw,allglue,controller/stages/exits/exactcounts,restored package
and unchanged-native reuse proof. Sole selected difference from compiled99f is
documented {node,value} fixture mapping. Assertion count67 unchanged. Native
array repair differs and requires its own build/runtime frame.
Flat8215 both profiles30083/430 combined independent audit also PASS;model
release remains pending. These finite profiles do not prove full migration.

### Workspace24G failure audited, 2026-12-12

Full retry3996 at frozen4a9697 ended wrapper-15/controller1. Exact systemd scope
run-p1870676-i6057172.scope Result=oom-kill,MemoryMax=MemoryPeak25769803776,
06:11:51->07:22:25EST;exact journal confirms kernel OOM killer. Resource audit
export-workspace-24g-resource-audit-v1.json validates source2491files unchanged
and log/journal properties. Last printed intspace::l1_tests::l1_headline_types_render
has no full-suite completion. Same compiled release test in fresh24G process
15391 terminal0:1PASS/2654filtered. Neither this nor prior16G focused pass
establishes demand/accumulation cause or erases full-gate failure. Broader
current-source gates remain required.

## ADR8040 admitted flat-array implementation — 2026-12-12

Active isolated worktree wasm-array-evaluation-2026-12-12 descends from8f7503831.
Native Value constructors/copy/select/store/equality and admitted evaluator now
support all36 pairs of Bool/BV/Int/Real/Float/RoundingMode. Shared extensional
comparison accepts an explicit bounded scalar-comparison policy;retained source
vectors,temporary keys,rendered key output and sorting are admitted before work.
Physical BV encodings never replace owning FP/RMode metadata. Exact promoted
and algebraic values use existing scalar admission. Conflicting semantic aliases
in unordered legacy maps decline;new stores implement semantic last-write.

Native log /var/tmp/axeyum-wasm-array-evaluation-native-v6.log contains316PASS
across12 nonempty binaries,including10 new integration and3 new unit tests.
Clippy-v5 failed one test-only default_trait_access lint;explicit Limits::default
fixed it. All-target IR Clippy-v6 PASS. Binding-v1 contains345PASS;MSRV-v1
Rust1.88 wasm32 check PASS. Final-source binding/Clippy/MSRV refresh is running;
isolated controls and portable8040 execution are still pending. No typed JSON
array exposure or full-workspace pass is claimed.

Parent8f completed both actual portable profiles:each30154Node,30154Chromium,
430UI. /var/tmp/axeyum-wasm-array-both-independent-audit-v1.json verifies2497
selected product/40runtime source files,raw WASM,all generated glue,controllers,
stage exits,exact populations and local package. Seven isolated native array
controls each killed exactly1 test;28 calls audited in
/var/tmp/axeyum-wasm-array-native-controls-independent-audit-v1.json. Neither
parent audit covers the new8040 provider. No push/deploy occurred.

## ADR8040 final native checks and isolated controls — 2026-12-12

Frozen fa4bd402853481ad049a334a015e94be68106c57:binding-v2 actual345PASS;
bindings-clippy-v2 all-target PASS1m27;Rust1.88 wasm32 msrv-v2 PASS21.87s.
IR316 and IR all-target Clippy-v6 retained. Six isolated admission guards each
built and killed exactly1 corresponding test;24Cargo calls. Independent audit
/var/tmp/axeyum-wasm-array-admitted-controls-independent-audit-v1.json checks
four source files against Git objects and the exact single edits for every call,
retained log digests,baseline1/mutant1 and exit statuses. Controls cover array
node admission,source entry reserve,bounded numeric comparison,owning sort,
formatter output bound and operator/result index consistency. No8040 portable
execution or full solver correctness claim follows from these controls.

## ADR8240 typed array adapter in progress — 2026-12-12

Active isolated wasm-typed-arrays-2026-12-12 descends fromfa4. Typed DAG adds
array_variable,const_array,array_select,array_store;Eq and ITE remain existing
operators. Replay/model Array literals carry scalar component declarations,
default and ordered overrides;native admitted stores give semantic last-write.
Scalar parsing shares exact numeric/algebraic codecs. Projection keeps owning
FP/RMode metadata,source IDs and required original-query replay. Construction
tracks conservative retained entry counts;binding/model counts include scalar
keys/defaults/overrides. Compound components decline before recursive parsing.

Six new Rust regressions cover36component pairs,missing/false assignments,
conditional copying,solver model roundtrips,malformed sorts,retained storage,
finite coverage/ordered overrides,promoted values and genuine algebraic aliases.
The runtime fixture has229 prospective checks;syntax and count authority PASS,
actual runtime not run. Initial cargo check found one missing array_entries
initializer in the string Shape;fixed. Full binding tests and Rust1.88 target
checking are running. ADR8240 remains Proposed until required evidence arrives.

ADR8240 native-v1 executed351 tests:350PASS/1FAIL. All six new array tests
passed;the existing exact literal binding-kind census omitted arrays. Extended
that census with an actual source array variable/constant/equality and replayed
array assignment;kept set equality and increased original checks7to8.
Native-v2 actual351PASS/0failed/0ignored4.69s. Rust1.88 wasm32 msrv-v2 PASS4.64s
with existing CNF WATCH_BYTES_ON_TARGET dead-code warning;no CNF source changed.
All-target Clippy running. Exact JS node and binding catalogs were extended,
not relaxed;array node names append after the old sequence names. Runtime
prospective total30383=30154+229;UI430 unchanged. No execution result inferred.

## Typed arrays d3 debug package independently verified — 2026-12-12

Frozen d3cb28ac99d4f980ccfb4962fae8e20a483586ea:all-target native Clippy PASS
2m57;Rust1.88 target v2 PASS4.64s. Actual debug build6m01 and target Clippy3m
PASS. Actual debug30383Node/30383Chromium/430UI PASS. Independent audit
/var/tmp/axeyum-wasm-typed-array-debug-independent-audit-v1.json verifies2501
selected product files,41runtime inputs,aggregate source hash,controller/raw/
allglue hashes,stage exits,exact counts,status-parser positive1/negative2 and
measured8f package backup. Raw486bc02e31f45ea06fae937cd6030ea355f89aa52b11fbac50cec020c3ac0799.
Debug restored prior local measured8f package. Release build75311 remains live;
release runtime controller prepared,not run. No deployment.

Boundary control v1 mistakenly selected axeyum-ir:baseline compiled then ran0,
correctly rejected by the harness;retained failed invocation is not evidence.
Corrected v2 selects axeyum-wasm,session42961;first guard baseline1/mutant1
built and killed1,remaining suites still running. Four selected guards cover
construction retained slots,binding population,admitted import and projection.
Independent full-control and both-profile audit scripts prepared,not yet run.

## ADR8440 compound equality repair before further exposure — 2026-12-12

Separate wasm-compound-equality-2026-12-12 begins atd3;d3 remains frozen.
Before log /var/tmp/axeyum-wasm-compound-equality-before-v1.log:4tests,
1positive scalar PASS/3FAIL. Equal sqrt2 descriptors x^2-2 and x^4-4 compare
true directly but false under sequence/datatype construction. Equal finite
Bool-index arrays compare true directly but false in a datatype field.
These are native ground-evaluation findings;no wrong solver verdict observed.

New private owning-sort comparator uses constructor field declarations and
sequence component keys;array comparisons reuse equal_with_policy with that
context. Scalar exact Real comparisons and Float/RMode canonicalization remain
native. Malformed field arities/foreign constructors decline. Admitted flat
sequence Eq now returns admitted scalar comparisons directly,with per-visit
and numeric accounting;no legacy/unbounded numeric fallthrough. Datatype
admission and typed JSON declarations remain separate pending work.

Focused initial4 PASS. Native-v1 actual325PASS across13 nonempty binaries:
161unit,10admitted-array,10array,8compound,6datatype,83IR,13Real,7BigReal,
5scalar,16function,and3suitesof2. New compound tests include owner-dependent
NaN/signed-zero/RMode versus BV distinctions,recursive constructors,bad arities
and exact admitted algebraic Seq assignment equality. New unit discriminates
zero coefficient allowance from a same-kind positive exact comparison.
IR all-target Clippy-v1 PASS11.26s. Binding/MSRV,isolated controls and actual
portable execution of8440 remain pending. No full migration claim.

## User-requested pause and main publication handoff — 2026-12-12

The user paused implementation,then requested a written current state,updated
roadmap and commit/push to main. The full objective remains paused,not complete.
The [consolidated roadmap](wasm-roadmap-2026-12-12.md) records all29crate
roles,the complete remaining objective,source-qualified evidence and resume
criteria. Historical WASM lane files are archived with explicit paused banners.
The [evidence bundle](../evidence/wasm-2026-12-12/README.md) retains completed
portable audits/source manifests/logs and latest IR regression results.

Typed-array d3 both debug/release actual30383Node/Chromium and430UI per profile
PASS,combined independent audit PASS2501product/41runtime. Latest d50 repair
IR325/all-target Clippy PASS. Typed-array controls v2,compound controls and
compound final-source compatibility/binding/solver checks are pending;live or
queued jobs remain unverified. Prior full-workspace and aggregate failures
are retained. No universal correctness,coverage percentage or deployment claim.

Main integration uses a separate clean worktree and fast-forwards the complete
443commit WASM campaign from origin/main5a9a70189 throughd50c8f5f2;it does not
include the separate session checkout's dirty SMT-LIB parser edit. Publication
verification and remote outcome are to be reported from actual gate/push output.

Inventory correction during handoff:root Cargo.toml has27workspace members,
including both macro crates,not29workspace crates. Standalone axeyum-render
and cas-capability-corpus are listed separately in the current roadmap;three
verification fixture crates remain test inputs. Historical27roles/29crates
wording above is retained as history and superseded by this manifest census.
The full relevance-review objective is unchanged. Compound Rust1.88 target
check subsequently PASS2m34;binding/Clippy/solver and control results remain
pending until their own actual terminal outcomes.

Handoff checks before publication:generated PLAN and planning catalog current;
links PASS;read-only workspace formatting PASS;post-merge hygiene PASS with
shape-duplicate checking unavailable(no prebuilt binary) and kernel projection
not answerable without its live count. Changed Rust pinned-inventory recount:
193files considered,9applicable files,20without definition subjects,0mismatches.
The repository pre-push hook is not installed globally;publication invokes it
through command-scoped core.hooksPath rather than bypassing its battery.
