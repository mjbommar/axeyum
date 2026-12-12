# ADR-5240: Numeric real equality is not representation identity

Status: accepted
Date: 2026-12-11

## Context

The native `Value` derives representation Eq/Hash. Algebraic values may denote
the same real through different defining polynomials, and a rational may also
be represented algebraically. The evaluator's scalar real equality must compare
the denoted values rather than their variants or polynomial representations.
Interval overlap alone does not prove that two root brackets share a root.
These source concerns do not claim an observed wrong solver verdict or an
accepted invalid certificate. No operational reproduction is supplied.

Linear algebraic result normalization currently narrows coefficients before
arithmetic. Exact components and shared rational-pool admission are required for
promoted values. Bounded replay must also admit copies and rational lifting.

## Decision

Add exact numeric comparison through the shared native arithmetic context.
Independently check both defining intervals. Disjoint intervals establish order;
a polynomial GCD with one root in the intersection establishes equality.
Otherwise refine the independently isolated roots until disjoint or exactly
rational, sharing the cumulative allowance. Exhaustion is a typed decline, never
a Boolean inequality. The native unbounded entry retains an explicit refinement
round guard. Neither path treats representation Eq/Hash as a numeric proof.

Use that comparison in the existing evaluator's scalar real equality/ordering
path. Preserve the evaluator body and its totality/unknown contracts. Admit
algebraic copies, exact rational lifts and linear-result normalization. Read
shared-pool component metadata before conversion and admit the retained pool
copy before insertion; pool capacity refusal remains explicit. A nonlinear
representation failing the linear-normalization test is not classified as
irrational.

Representation Eq/Hash is a separate container contract. This increment does
not redesign its hashes or declare generic function/array keys checked. Those
model domains must gain admitted semantic key comparison and congruence checks,
and the shared-polynomial identity shortcut must be tightened, before exposure.

## Verification and remaining work

Use genuine checked values and exact positive comparisons across representations,
natural irrational pairs, promoted rational components and discriminating resource
limits. Finite tests support implementation coverage, not a universal theorem.
No forged certificate, trigger construction or operational reproduction is needed.

Complete admitted evaluator traversal/copying and original-query replay still
precede algebraic WASM model exposure. Full native/portable/binding/runtime and
integration gates remain required; this ADR is not evidence that migration or
kernel theorem admission is complete.

## Ground scalar evaluation admission

The admitted entry uses the same iterative evaluator body as native evaluation,
with one request allowance for traversal, memo and operand copies, numeric
operations and root normalization. It checks assignment sorts before use and
preserves model interpretations of rational division at zero. The initial entry
accepts ground Bool/BV/Int/Real DAGs. Quantifiers, aggregate values and function
key congruence require further admission before this entry accepts them. Logical
work and nominal storage estimates are not hard heap or time limits. This entry
is a prerequisite for WASM model replay, not an exported binding by itself.

Original-query admission uses the same replay result handling as native replay.
One mutable allowance covers every original assertion and assumption, including
conjuncts omitted from the solver plan. Admission failure retains original role
and term provenance and never accepts a partial replay.

The structured query binding retains its shape/work preflight and adds one
native numeric allowance spanning binding literals, division choices and full
original replay. It reports logical usage and advertises the native allowance
ceilings. This does not yet extend the wire's model value kinds.

Decimal algebraic-value conversion belongs to the native request allowance.
Admit a conservative four bits per input digit before scanning or BigInt parsing;
admit coefficient vector dimensions and slots before growth and rational
normalization before gcd arithmetic. Conversion consumes the same allowance as
subsequent independent isolation checking and model replay. Exact BigRational
conversion does not itself allocate a shared machine-rational pool entry.

Exact decimal output similarly admits scalar conversion work and string storage
before formatting borrowed components. Polynomial string vectors reserve their
dimensions and slots before collection. Neither direction narrows coefficients
or endpoints, and input/output conversion retains the request's cumulative
allowance. Native model projection must retain that allowance through replay.

The structured query request creates its numeric allowance at entry. Search
returns to original-query replay with the same mutable allowance; recursive
projection/replay does not create a fresh numeric budget. Scalar model
projection retains its existing separate metadata admission until exact-value
projection is connected.

## Algebraic model wire

Add algebraic_real to structured assignment values: low-first exact integer
polynomial coefficients and exact rational lower/upper endpoints. This is a
numeric descriptor, not a kernel theorem. Native admitted conversion precedes
independent unique-root/strict-bracket checking. Model projection checks legacy
native descriptors before exact formatting. Projection, import and original
replay retain one numeric allowance. Algebraic bindings create no dummy DAG
constants; explicit positions track appended scalar literals and division choices.

Rational shape estimates apply only to statically bounded rational subterms.
Root-dependent subterms carry a deferred flag and are admitted dynamically by
the shared native evaluator, while dependency closure still includes every
original assertion and assumption. Report syntax/work estimates separately from
native numeric usage. Generic function/array key congruence remains pending.

## Admitted scalar function interpretations

Add a checked lookup for Bool/BV/Int/Real parameters and results. Full-value
override rows are inspected in stable order with the evaluator's exact numeric
scalar equality; the first numeric match defines the result. Independently
check algebraic argument/key/result isolation, admit encoded key allocation and
comparison work, and admit owned result copies. Exhaustion propagates and never
selects the default as a fallback. Bounded ground evaluation uses this entry.

This does not change representation Eq/Hash or the legacy representation-keyed
builder/lookup APIs. Checked construction, function wire declarations/projection,
aggregate extensionality and other domain admission remain required before
claiming full interpretation coverage. No observed wrong solver verdict is
claimed; positive tests use genuine computed scalar values.

The admitted scalar interpretation constructor validates every supplied row,
including rows later overridden. Numeric key aliases use last-definition wins;
numerically default-valued results remove a row. Construction uses full-value
storage for all supported scalar sorts and publishes no partial interpretation
on refusal. Vector storage, owned values, comparisons and removal shifts consume
one cumulative allowance. Legacy construction and representation equality remain
unchanged. This constructor is a prerequisite for function-model wire import.

The query binding exposes `apply_function` as an interpretation-value operation:
explicit scalar signature, default, ordered rows and arguments. Import,
normalization, lookup and exact result projection share one allowance. This
operation does not declare a source symbol or claim solver-model completeness.
Sorts are Bool, bounded-width BV, Int and Real; algebraic literals undergo
independent unique-root checking. Existing source digests are unchanged. Value
count/request-byte ceilings bound boundary metadata, and projection charges a
conservative scalar-output allowance before copying/formatting. Source-level
function declarations and solver model projection remain separate obligations.

`Budget::admit_boundary` exposes cumulative nominal work/storage/precision
accounting to binding layers. It delegates to the evaluator's existing admission
implementation; callers charge before boundary copies and formatting. It does
not relax limits, reset usage, or claim a hard allocation/deadline guarantee.

Structured query sources may carry a `functions` signature list. Empty lists
are omitted from canonical serialization to preserve prior source digests.
Nonempty signatures are source-owned, bounded and declared through the native
arena, which shares same-name/same-signature identities and rejects conflicts.
Planning reports declaration-to-native identity mapping. This declaration stage
does not yet supply application nodes or interpretation completeness; those
remain required before claiming structured function-model replay.

Query `apply` nodes reference a source declaration index and earlier argument
node indices. Declaration-aware shape admission uses the declared result sort;
native arena application independently checks argument arity and sorts. Int/Real
results carry no invented magnitude bound. Replay marks function applications
and their dependents dynamic and incomplete until a function interpretation is
supplied. An omitted interpretation yields unknown, including for zero-argument
functions; it must never count as a closed ground expression. Direct IR builds
also accept a bounded declaration environment and construct typed applications;
their applications remain unevaluated without query interpretation replay.

Replay accepts supplied function bindings by declaration index. Interpretation
signatures must match native source declarations; duplicate bindings to aliases
of the same native FuncId are rejected. Numeric import/normalization and original
replay consume one allowance. Application closure requires both a supplied native
interpretation and complete argument dependencies. Source aliases share that
completeness through native identity. Original dropped assertions remain checked.
Empty declaration/binding lists perform no numeric admission so requests without
functions retain their prior evaluation-budget behavior.

Solver model projection carries source-owned function defaults and every native
row in deterministic order. Scalar-code and full-value storage use explicit
branches, signature/key/result checks and cumulative value-count/bit allowances.
Aliases export one binding. Missing native interpretations remain absent and
cannot satisfy replay completeness. Projected functions are reimported through
the checked table constructor and passed to original query replay under the same
allowance; SAT publication still requires that replay. Defaults use the native
admitted scalar-default copy API. Scalar literals format borrowed exact values
under admission; there is no unadmitted clone/JSON conversion intermediate.
Output-copy allowances scale with admitted component bits before serialization.

Admitted scalar values/functions also support native valid Float formats and
RoundingMode. Their values reuse BV payloads, so matching and equality use the
owning signature. Reuse native canonicalization: one NaN theory representative,
signed zeros remain distinct under theory equality, and rounding-bit completion
matches the existing native conversion. This does not implement fp.eq by BV Eq.
Copies and canonicalization are charged before traversal/allocation, including
wide FP encodings. Formats require valid exponent/significand widths and checked
total width before canonicalization. Numeric Real equality retains its existing
exact-root path. `Value::scalar_at_sort_admitted` provides this validated context-
aware copy for binding layers. Aggregate/uninterpreted domains remain declined.
Admitted evaluation uses owning-sort symbol matching and canonical copies for
FP/RM conversions and FP theory equality. Function application checks the
interpretation signature against its owning declaration before lookup.
WASM FP schema and model projection remain separate obligations; native
evaluator support alone is not a WASM functionality claim.

Function wire signatures include valid Float formats and RoundingMode, using
full-width bit-vector literals interpreted at their owning signatures. Application
responses include result_sort; model projection revalidates and canonicalizes
FP/RM values under the shared allowance, including encoded scalar-code stores.
Invalid formats are input errors; total-width overflow or the WASM width policy
limit are resource refusals. Direct FP term/variable APIs remain separate work.

Typed wire conversion nodes stamp earlier BV terms using native fp_from_bits
and rounding_mode_from_bits. Format bounds, owning widths and dependency depth
are admitted before native construction; native operand checks remain authoritative.
Rows report owning sorts alongside exact physical bits. Generic equality retains
native theory semantics. Variables/model workflows remain separate obligations.

FP/RM source variables declare native owning sorts. Supplied BV-backed values
are shape-checked and independently canonicalized under the shared allowance
before assignment. Native variable models use the same owning-sort projection
as function models, then reimport into original-query replay. Physical BV storage
does not determine the source variable's sort. No search-discovery or universal
soundness claim follows from constructed-model roundtrip tests.

Native FP formula-builder exposure uses axeyum-fp directly for classification,
sign operations and IEEE comparisons. Format admission enforces native128-bit
support before any mask construction. Matching typed FP and BV operands retain
native validation. Sign results are stamped back to Float; predicates are Bool.
Conservative128-node/32-depth reservations precede each builder. IEEE equality
and theory equality remain distinct. Arithmetic and hidden-choice min/max
require their own admission and replay contracts before exposure.

IEEE comparison operands validate matching owning formats or BV widths, then
use native full-width extraction before formula construction. This permits mixed
FP/BV inputs without generic Eq sort mismatch and keeps FP theory equality
separate from IEEE equality. The extraction nodes fit the conservative reserve.
