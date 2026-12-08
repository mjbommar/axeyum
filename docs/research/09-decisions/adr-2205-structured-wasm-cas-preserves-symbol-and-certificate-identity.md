# ADR-2205: Structured WASM CAS preserves symbol and certificate identity

Status: accepted
Date: 2026-12-08

## Decision

Expose cas_json over the existing pure-Rust CAS. Requests are an internally
tagged op enum; expressions are a kind-tagged tree. Unknown fields and variants
are errors. A capabilities request lists operations from the same macro that
defines the request enum, and every native unary-function variant is matched
exhaustively in both conversion directions.

Exact rational input numerator/denominator components are i128 decimal strings,
matching the native constructor. Reject zero denominators before calling
Rational::checked_new, whose zero-denominator behavior is a panic. Output
rational components and unbounded witness coefficients are decimal strings.
Responses carry schema axeyum.cas.v1. Native declines remain unknown; malformed
wire data is error. Ordinary results are computed; an equality witness crosses
as certified/cas_rechecked only after native recheck_zero_test accepts it.
Unknown is handled before that checker, whose unknown branch is vacuous.

## Symbol identity and lifting

Native CAS reserves I for the imaginary unit, uses pi in special-function
conventions, and represents canonical transcendental atoms with control-marker
names. Atom keys also rely on unescaped renderings. Passing arbitrary JSON
variable names straight into CasExpr::Var would permit constant/atom collisions
(e.g. a variable spelled 2 as an argument versus the rational constant 2).

Injectively encode every ordinary UTF-8 variable name as _axeyum_wasm_var_
followed by lowercase UTF-8 hex. Apply the same mapping to variable parameters
and evaluation bindings. Decode it when serializing ordinary variables. Named
constants have explicit pi/imaginary_unit nodes. Canonical atoms have a distinct
output-only node; callers cannot submit them as native atoms. Big witnesses
carry structured symbol nodes and exponents, preserving ordinary variables,
constants and opaque atoms even when their displayed names overlap.

## Evidence contract

Equality is a symbolic identity test under native CAS domain conventions.
An unequal identity may still coincide at particular inputs. Integration
returns its candidate and the rechecked symbolic-derivative certificate, whose
status and equal flag must both be inspected. Domain/branch conventions and
mechanical differentiation rules are the native ones. This does not perform
kernel theorem admission or establish global analytic side conditions.

No new CAS algebra or checking algorithm is introduced. The wrapper's rejection
of a certificate for another input is regressed and mutation-tested out of the
shared tree using scripts/tests/mutation_controls.py wasm-cas: deleting the
revalidation guard must kill exactly that one test.

## Runtime

CAS calls are synchronous and have no native wall-clock budget. The playground
uses its cancellable worker, disables the solver timeout input in CAS mode, and
shows the candidate/certificate JSON. Root degrees below two are rejected before native arithmetic. Derivative
operations decline unrepresentable polygamma successors through the fallible
native API (ADR-2206); Bessel heads retain their full native order range. Computation may still decline or need
worker cancellation; linking the CAS does not imply algorithmic completeness.
