//! The ground evaluator: the executable semantic reference.
//!
//! Every other layer (rewriter, bit-blaster, backends) is validated against
//! this evaluator; its semantics follow the SMT-LIB conventions recorded in
//! the bv-semantics research note. All operators are total.

use std::collections::HashMap;

#[path = "eval_admission.rs"]
mod admission;
#[path = "eval_array_equality.rs"]
pub(crate) mod array_equality;
#[path = "eval_compound_equality.rs"]
mod compound_equality;
use admission::Admission;

use crate::arena::TermArena;
use crate::error::IrError;
use crate::fast_map::FastMap;
use crate::rational::Rational;
use crate::sort::{ArraySortKey, Sort, mask};
use crate::term::{ConstructorId, DatatypeId, FuncId, Op, SymbolId, TermId, TermNode};
use crate::value::{ArrayValue, FuncValue, GenericArrayValue, Value, canonicalize_for_sort};

/// One recorded wrong-constructor selector interpretation:
/// `(the selector's constructor, the field index, the operand's value, the
/// value the model chose)`. See [`Assignment::set_dt_select_witness`].
pub type DtSelectWitness = (ConstructorId, u32, Value, Value);

/// A binding of symbols to concrete values (and uninterpreted functions to
/// interpretations), used as evaluator input.
#[derive(Debug, Clone, Default)]
pub struct Assignment {
    bindings: FastMap<SymbolId, Value>,
    functions: FastMap<FuncId, FuncValue>,
    /// Model-chosen interpretation of real division-by-zero, keyed by the
    /// **numerator** value. SMT-LIB leaves real `(/ x 0)` unspecified (a
    /// consistent function of `x` only); the evaluator's *total* convention is
    /// `x/0 = 0`, but a model may carry the solver's chosen value for each
    /// forced `x/0`. In `Op::RealDiv`, a zero denominator consults this map by
    /// the numerator value: a hit returns the chosen quotient, a miss keeps the
    /// total `0` convention. An absent/empty map is exactly the total
    /// convention, so this is backwards compatible — the interpretation is part
    /// of the model, like [`FuncValue`]. Boxed lazily so the common
    /// witness-free assignment pays one `Option` word, not a `HashMap`.
    #[allow(
        clippy::box_collection,
        reason = "deliberate: keeps `Assignment` (embedded in downstream error \
                  types) at one extra word instead of a full inline HashMap"
    )]
    real_div_zero: Option<Box<FastMap<Rational, Rational>>>,
    /// Model-chosen interpretation of a **wrong-constructor selector**, keyed by
    /// `(the selector's constructor, field index, the operand's value)`.
    ///
    /// SMT-LIB leaves `sel_{c,i}(t)` UNSPECIFIED when `t` was not built by `c`:
    /// it is *some* function of the operand's value, and each solver picks its
    /// own. This evaluator's *total* convention is [`well_founded_default`] of
    /// the field's sort; a model may instead carry the value its search chose.
    /// `Op::DtSelect`'s wrong-constructor arm consults this map first and falls
    /// back to the default on a miss, so an absent/empty map is exactly the
    /// previous behaviour.
    ///
    /// Keyed by the operand's **value**, not by the operand *term*, on purpose:
    /// that is what makes the recorded interpretation a genuine (congruent)
    /// function, so two syntactically different terms that denote the same
    /// value cannot be given two different selector results. Recording a
    /// conflicting value for one key is a model bug the caller must reject; the
    /// setter reports it rather than overwriting.
    ///
    /// A `Vec` rather than a map: one entry per distinct wrong-constructor
    /// selector *result* a query actually forces (single digits to low hundreds
    /// in the measured `QF_DT` corpus), lookup is a linear scan, and insertion
    /// order is deterministic — which a `FastMap` iteration would not be.
    #[allow(
        clippy::box_collection,
        reason = "deliberate: keeps `Assignment` (embedded in downstream error \
                  types) at one extra word instead of a full inline Vec"
    )]
    dt_select_wrong_ctor: Option<Box<Vec<DtSelectWitness>>>,
}

impl Assignment {
    /// Creates an empty assignment.
    pub fn new() -> Self {
        Self::default()
    }

    /// Binds `symbol` to `value`, replacing any previous binding.
    pub fn set(&mut self, symbol: SymbolId, value: Value) {
        self.bindings.insert(symbol, value);
    }

    /// The value bound to `symbol`, if any.
    pub fn get(&self, symbol: SymbolId) -> Option<Value> {
        self.bindings.get(&symbol).cloned()
    }

    /// Binds uninterpreted function `func` to interpretation `value`, replacing
    /// any previous binding.
    pub fn set_function(&mut self, func: FuncId, value: FuncValue) {
        self.functions.insert(func, value);
    }

    /// The interpretation bound to `func`, if any.
    pub fn function(&self, func: FuncId) -> Option<&FuncValue> {
        self.functions.get(&func)
    }

    /// Iterates over bound uninterpreted-function interpretations, ordered by
    /// `FuncId`.
    ///
    /// Sorted rather than raw `HashMap` iteration order deliberately: this is
    /// a public API and callers across the workspace fold it into model
    /// output (e.g. `axeyum-py`'s `results.rs`) and dispatch loops
    /// (`axeyum-solver`), so an order that depends on the hasher would
    /// violate the "no hash-map iteration order in output" determinism
    /// promise the moment the hasher (or its seed) changes. The backing map
    /// is small (one entry per uninterpreted function in a model), so the
    /// sort is not on any measured hot path.
    pub fn functions(&self) -> impl Iterator<Item = (FuncId, &FuncValue)> + '_ {
        let mut entries: Vec<(FuncId, &FuncValue)> = self
            .functions
            .iter()
            .map(|(func, value)| (*func, value))
            .collect();
        entries.sort_by_key(|(func, _)| *func);
        entries.into_iter()
    }

    /// Records the model-chosen value of `(/ numerator 0)` — the interpretation
    /// of real division-by-zero for this numerator value (see the field docs).
    /// Replaces any previous binding for the same numerator.
    pub fn set_real_div_zero(&mut self, numerator: Rational, quotient: Rational) {
        self.real_div_zero
            .get_or_insert_with(Box::default)
            .insert(numerator, quotient);
    }

    /// The model-chosen value of `(/ numerator 0)`, if the model fixes one for
    /// this numerator value; `None` falls back to the total `x/0 = 0` convention.
    pub fn real_div_zero(&self, numerator: Rational) -> Option<Rational> {
        self.real_div_zero
            .as_ref()
            .and_then(|map| map.get(&numerator).copied())
    }

    /// Iterates over the recorded real division-by-zero interpretations
    /// (`numerator -> quotient`), ordered by numerator.
    ///
    /// Sorted for the same reason as [`Assignment::functions`]: this crosses
    /// into model output (`incremental.rs` checks emptiness of this
    /// iterator, but a future caller that folds it into a printed model
    /// should not inherit hasher-dependent order silently).
    pub fn real_div_zeros(&self) -> impl Iterator<Item = (Rational, Rational)> + '_ {
        let mut entries: Vec<(Rational, Rational)> = self
            .real_div_zero
            .iter()
            .flat_map(|map| map.iter().map(|(&n, &q)| (n, q)))
            .collect();
        entries.sort();
        entries.into_iter()
    }

    /// Records the model-chosen value of `sel_{constructor,index}(operand)`
    /// where `operand` was built by a **different** constructor (see the field
    /// docs).
    ///
    /// Returns `false` — and changes nothing — when a *different* value is
    /// already recorded for the same key. That is a congruence violation: the
    /// same selector applied to the same value would have to answer twice, so
    /// the candidate model does not describe any interpretation and the caller
    /// must reject it (`unknown`), never silently keep one of the two.
    pub fn set_dt_select_witness(
        &mut self,
        constructor: ConstructorId,
        index: u32,
        operand: Value,
        value: Value,
    ) -> bool {
        let entries = self.dt_select_wrong_ctor.get_or_insert_with(Box::default);
        for (c, i, key, recorded) in entries.iter() {
            if *c == constructor && *i == index && *key == operand {
                return *recorded == value;
            }
        }
        entries.push((constructor, index, operand, value));
        true
    }

    /// The model-chosen value of `sel_{constructor,index}(operand)` for an
    /// operand built by a different constructor, if the model fixes one;
    /// `None` falls back to the total [`well_founded_default`] convention.
    #[must_use]
    pub fn dt_select_witness(
        &self,
        constructor: ConstructorId,
        index: u32,
        operand: &Value,
    ) -> Option<Value> {
        self.dt_select_wrong_ctor.as_ref().and_then(|entries| {
            entries
                .iter()
                .find(|(c, i, key, _)| *c == constructor && *i == index && key == operand)
                .map(|(_, _, _, value)| value.clone())
        })
    }

    /// Iterates the recorded wrong-constructor selector interpretations in
    /// insertion order (deterministic by construction — see the field docs).
    pub fn dt_select_witnesses(
        &self,
    ) -> impl Iterator<Item = (ConstructorId, u32, &Value, &Value)> + '_ {
        self.dt_select_wrong_ctor
            .iter()
            .flat_map(|entries| entries.iter())
            .map(|(c, i, key, value)| (*c, *i, key, value))
    }

    /// Number of bound symbols.
    pub fn len(&self) -> usize {
        self.bindings.len()
    }

    /// Returns `true` if no symbols are bound.
    pub fn is_empty(&self) -> bool {
        self.bindings.is_empty()
    }
}

/// The well-founded default value of `sort` — the chosen-total convention for
/// `select` over a wrong constructor (ADR-0022 step-B gate).
///
/// Selecting field `i` of constructor `c` from a value built with a *different*
/// constructor returns this default of field `i`'s sort, so the evaluator stays
/// total and a projected `Value::Datatype` model (from native datatype solving)
/// replays soundly. Any expansion of datatype variables must use this same
/// default.
///
/// Returns `None` only for an *uninhabited* datatype (no well-founded
/// constructor — e.g. `Stream = cons(head, tail: Stream)` with no base case),
/// where no finite value exists. For inhabited sorts the result is `Some`, so
/// `select` is total in practice.
#[must_use]
pub fn well_founded_default(arena: &TermArena, sort: Sort) -> Option<Value> {
    well_founded_default_rec(arena, sort, &mut Vec::new())
}

/// Recursive worker for [`well_founded_default`]; `visiting` tracks the
/// datatypes currently being constructed so a cyclic (non-well-founded) path is
/// abandoned in favour of a base constructor.
fn well_founded_default_rec(
    arena: &TermArena,
    sort: Sort,
    visiting: &mut Vec<DatatypeId>,
) -> Option<Value> {
    match sort {
        Sort::Bool => Some(Value::Bool(false)),
        Sort::BitVec(width) if width > 128 => {
            Some(Value::WideBv(crate::wide::WideUint::zero(width)))
        }
        Sort::BitVec(width) => Some(Value::Bv { width, value: 0 }),
        // A floating-point default is +0.0: the all-zero `exp + sig`-bit pattern.
        Sort::Float { exp, sig } => Some(Value::Bv {
            width: exp + sig,
            value: 0,
        }),
        Sort::Int => Some(Value::Int(0)),
        Sort::Real => Some(Value::Real(Rational::zero())),
        Sort::RoundingMode => Some(Value::Bv { width: 3, value: 0 }),
        Sort::Uninterpreted(sort) => Some(Value::Uninterpreted { sort, value: 0 }),
        Sort::Array { index, element } => {
            if let Some((index_width, element_width)) = sort.array_widths()
                && index_width <= 128
                && element_width <= 128
            {
                Some(Value::Array(ArrayValue::constant(
                    index_width,
                    element_width,
                    0,
                )))
            } else {
                let default =
                    well_founded_default_rec(arena, arena.array_key_sort(element), visiting)?;
                Some(Value::GenericArray(GenericArrayValue::constant(
                    index, element, default,
                )))
            }
        }
        Sort::Datatype(dt) => {
            if visiting.contains(&dt) {
                // Recursing back into `dt` mid-construction: this path is not
                // well-founded. Another constructor (a base case) may still be.
                return None;
            }
            visiting.push(dt);
            let mut chosen = None;
            for &ctor in arena.datatype_constructors(dt) {
                let fields = arena.constructor_fields(ctor);
                let mut field_vals = Vec::with_capacity(fields.len());
                let mut ok = true;
                for (_, fsort) in fields {
                    if let Some(v) = well_founded_default_rec(arena, *fsort, visiting) {
                        field_vals.push(v);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    chosen = Some(Value::Datatype {
                        datatype: dt,
                        constructor: ctor,
                        fields: field_vals,
                    });
                    break;
                }
            }
            visiting.pop();
            chosen
        }
        // No sequence capability yet (P2.7): decline to synthesise a default.
        Sort::Seq(_) => None,
    }
}

/// Evaluates `term` under `assignment`.
///
/// # Errors
///
/// Returns [`IrError::UnboundSymbol`] if the term references a symbol the
/// assignment does not bind. Sort errors cannot occur on terms built through
/// the typed builders.
///
/// # Panics
///
/// Panics if `term` does not belong to `arena`, or on arena corruption
/// (internal invariant violations).
pub fn eval(arena: &TermArena, term: TermId, assignment: &Assignment) -> Result<Value, IrError> {
    let mut memo: FastMap<TermId, Value> = FastMap::default();
    eval_with_memo(arena, term, assignment, &mut memo)
}

/// Like [`eval`], but evaluates against a caller-supplied `memo` of already-known
/// subterm values, leaving every newly-computed subterm value in it.
///
/// This is the primitive for **incremental** re-evaluation: a caller that keeps a
/// persistent `memo` across many assignments — invalidating (removing) only the
/// subterms whose value depends on a changed symbol — recomputes just those nodes,
/// reusing every unchanged subterm from `memo`. The values left in `memo` are valid
/// only for `assignment`; **the caller owns invalidation** when the assignment
/// changes (a stale entry is silently trusted). With an empty `memo` this is exactly
/// [`eval`].
///
/// # Errors
///
/// Same as [`eval`] ([`IrError::UnboundSymbol`] for an unbound symbol).
///
/// # Panics
///
/// Same as [`eval`].
///
/// Generic over the memo's hasher (`S: BuildHasher`) rather than pinned to
/// `std::collections::HashMap`'s default `RandomState`: this lets [`eval`]
/// pass a [`crate::FastMap`]-backed memo internally (the hot, per-call-fresh
/// path) while every existing external caller that still builds a plain
/// `HashMap<TermId, Value>` (`axeyum-solver`, `axeyum-rewrite`) keeps
/// compiling unchanged — `RandomState` is just one valid instantiation of
/// `S`. No `Default` bound: this function only reads/writes an
/// already-constructed `memo`, never constructs one.
#[allow(clippy::too_many_lines)]
pub fn eval_with_memo<S: std::hash::BuildHasher>(
    arena: &TermArena,
    term: TermId,
    assignment: &Assignment,
    memo: &mut HashMap<TermId, Value, S>,
) -> Result<Value, IrError> {
    eval_in(arena, term, assignment, memo, &mut Admission::unbounded())
}

/// Evaluate a supported ground scalar DAG under one shared numeric allowance.
/// Float and rounding-mode values use the native owning-sort canonicalization.
/// Uses the native evaluator body and admits node/memo/operand storage before
/// growth. Algebraic arithmetic, comparison, copies and normalization are admitted.
/// Scalar function interpretations use admitted numeric key comparison.
/// Flat sequences over supported scalar elements admit vector storage and copies.
/// Other aggregate and quantified domains remain explicitly unsupported.
///
/// # Errors
/// Returns ordinary evaluation errors or `IrError::AdmissionLimited`; no partial
/// mathematical result is returned on exhaustion.
///
/// # Panics
/// As with `eval`, term handles must belong to the arena.
pub fn eval_scalar_admitted(
    arena: &TermArena,
    term: TermId,
    assignment: &Assignment,
    budget: &mut crate::poly_big::admitted::Budget,
) -> Result<Value, IrError> {
    let mut memo: FastMap<TermId, Value> = FastMap::default();
    eval_with_memo_admitted(arena, term, assignment, &mut memo, budget)
}

/// Evaluate supported scalar/flat-sequence terms with caller-owned memo storage.
/// The memo must belong to this arena and assignment. Invalidate every dependent
/// entry before changing an assignment, as for [`eval_with_memo`]. Keep one
/// cumulative budget while populating and reusing the memo; cache hits still
/// admit result copying. A declined call may retain valid intermediate entries.
///
/// # Errors
/// Returns native evaluation errors or admission exhaustion before growth.
///
/// # Panics
/// Term and memo handles must belong to the arena.
pub fn eval_with_memo_admitted<S: std::hash::BuildHasher>(
    arena: &TermArena,
    term: TermId,
    assignment: &Assignment,
    memo: &mut HashMap<TermId, Value, S>,
    budget: &mut crate::poly_big::admitted::Budget,
) -> Result<Value, IrError> {
    eval_in(
        arena,
        term,
        assignment,
        memo,
        &mut Admission::bounded(budget),
    )
}

#[allow(clippy::too_many_lines)]
fn eval_in<S: std::hash::BuildHasher>(
    arena: &TermArena,
    term: TermId,
    assignment: &Assignment,
    memo: &mut HashMap<TermId, Value, S>,
    admission: &mut Admission<'_>,
) -> Result<Value, IrError> {
    // Iterative post-order evaluation with memoization, so deep terms cannot
    // overflow the call stack and shared subterms evaluate once.
    admission.vector(1)?;
    let mut stack: Vec<(TermId, bool)> = vec![(term, false)];

    while let Some((t, children_ready)) = stack.pop() {
        if memo.contains_key(&t) {
            continue;
        }
        admission.node(arena, t)?;
        match arena.node(t) {
            TermNode::BoolConst(b) => {
                memo.insert(t, Value::Bool(*b));
            }
            TermNode::BvConst { width, value } => {
                memo.insert(
                    t,
                    Value::Bv {
                        width: *width,
                        value: *value,
                    },
                );
            }
            TermNode::WideBvConst(w) => {
                admission.payload(u64::from(w.width()))?;
                memo.insert(t, Value::WideBv(w.clone()));
            }
            TermNode::IntConst(value) => {
                memo.insert(t, Value::Int(*value));
            }
            TermNode::WideIntConst(value) => {
                admission.payload(value.bits())?;
                memo.insert(t, Value::WideInt(value.clone()));
            }
            TermNode::RealConst(value) => {
                memo.insert(t, admission.copy(&Value::Real(*value))?);
            }
            TermNode::Symbol(s) => {
                let v = assignment
                    .bindings
                    .get(s)
                    .ok_or(IrError::UnboundSymbol(*s))?;
                let sort = arena.symbol(*s).1;
                // Sequence payloads omit their element sort (especially when
                // empty). The admitted copy checks every element at the owning
                // sort after reserving vector storage.
                if admission.bounded_mode()
                    && !matches!(sort, Sort::Seq(_))
                    && !crate::value::value_matches_sort(v, sort)
                {
                    return Err(IrError::SortsDiffer(sort, v.sort()));
                }
                memo.insert(t, admission.canonical_copy(v, sort)?);
            }
            TermNode::App { op, args } => match op {
                // Quantifiers bind a symbol and range over its domain, so their
                // body is *not* evaluated in the shared memo: each binding gets a
                // fresh sub-evaluation (ADR-0016).
                Op::Forall(var) | Op::Exists(var) => {
                    if admission.bounded_mode() {
                        return Err(IrError::Unsupported(
                            "quantified model evaluation admission is pending",
                        ));
                    }
                    let is_forall = matches!(op, Op::Forall(_));
                    let value = eval_quantifier(arena, *var, args[0], is_forall, assignment)?;
                    memo.insert(t, value);
                }
                _ => {
                    if children_ready {
                        admission.vector(args.len())?;
                        let vals: Vec<Value> = args
                            .iter()
                            .map(|a| admission.copy(&memo[a]))
                            .collect::<Result<_, _>>()?;
                        let value = match op {
                            // Uninterpreted functions have no fixed semantics: the
                            // interpretation comes from the model, the result sort
                            // from the function's declaration (carried by the term).
                            Op::Apply(func) => {
                                let interp = assignment
                                    .function(*func)
                                    .ok_or(IrError::UnboundFunction(*func))?;
                                if admission.bounded_mode() {
                                    let (_, params, result) = arena.function(*func);
                                    if interp.params() != params || interp.result() != result {
                                        return Err(IrError::Unsupported(
                                            "function interpretation differs from owning declaration",
                                        ));
                                    }
                                }
                                // `apply_value` handles both storage modes: scalar
                                // (`Bool`/`BitVec`/`Float`) functions code their
                                // keys to `u128` internally, while arithmetic
                                // (`Int`/`Real`) functions compare full `Value`
                                // keys — so `QF_UFLIA`/`QF_UFLRA` interpretations
                                // replay through the same path.
                                let value = if let Some(budget) = admission.numeric_budget() {
                                    interp.apply_scalar_admitted(&vals, budget)?
                                } else {
                                    interp.apply_value(&vals)
                                };
                                let sort = arena.sort_of(t);
                                if admission.bounded_mode()
                                    && matches!(sort, Sort::Float { .. } | Sort::RoundingMode)
                                {
                                    admission.canonical_copy(&value, sort)?
                                } else {
                                    canonicalize_for_sort(sort, value)
                                }
                            }
                            // Model-interpreted real division-by-zero (P2.5
                            // free-division witnesses, see [`real_div_zero_hit`]);
                            // a miss delegates to `apply`'s total `x/0 = 0`
                            // convention (an empty map is exactly the prior
                            // behavior).
                            Op::RealDiv => {
                                admission.division_lookup(assignment)?;
                                match real_div_zero_hit(&vals, assignment) {
                                    Some(value) => admission.copy(&value)?,
                                    None => apply_in(*op, &vals, arena.sort_of(t), admission)?,
                                }
                            }
                            Op::DtConstruct {
                                constructor,
                                datatype,
                            } => Value::Datatype {
                                datatype: *datatype,
                                constructor: *constructor,
                                fields: vals.clone(),
                            },
                            Op::DtSelect { constructor, index } => match &vals[0] {
                                Value::Datatype {
                                    constructor: built,
                                    fields,
                                    ..
                                } if built == constructor => fields[*index as usize].clone(),
                                Value::Datatype { .. } => {
                                    // Selecting a field of `constructor` from a value built
                                    // with a *different* constructor is UNSPECIFIED in
                                    // SMT-LIB (ADR-1930). A model may carry the value its
                                    // search chose, keyed by the operand's value so the
                                    // recorded interpretation is a congruent function; a
                                    // miss keeps the chosen-total convention (ADR-0022
                                    // step-B gate) and returns the well-founded default of
                                    // the field's sort, so `select` stays total.
                                    if let Some(chosen) =
                                        assignment.dt_select_witness(*constructor, *index, &vals[0])
                                    {
                                        chosen
                                    } else {
                                        let field_sort = arena.constructor_fields(*constructor)
                                            [*index as usize]
                                            .1;
                                        match well_founded_default(arena, field_sort) {
                                            Some(v) => v,
                                            // Only an *uninhabited* field sort has no value.
                                            None => {
                                                return Err(IrError::DatatypeConstructorMismatch);
                                            }
                                        }
                                    }
                                }
                                _ => unreachable!("builder guaranteed datatype operand"),
                            },
                            Op::DtTest(constructor) => match &vals[0] {
                                Value::Datatype {
                                    constructor: built, ..
                                } => Value::Bool(built == constructor),
                                _ => unreachable!("builder guaranteed datatype operand"),
                            },
                            Op::Eq
                                if !admission.bounded_mode()
                                    && matches!(
                                        arena.sort_of(args[0]),
                                        Sort::Array { .. } | Sort::Seq(_) | Sort::Datatype(_)
                                    ) =>
                            {
                                Value::Bool(compound_equality::equal(
                                    arena,
                                    arena.sort_of(args[0]),
                                    &vals[0],
                                    &vals[1],
                                )?)
                            }
                            Op::Eq if matches!(arena.sort_of(args[0]), Sort::Float { .. }) => {
                                let sort = arena.sort_of(args[0]);
                                Value::Bool(
                                    admission.canonical_copy(&vals[0], sort)?
                                        == admission.canonical_copy(&vals[1], sort)?,
                                )
                            }
                            _ => apply_in(*op, &vals, arena.sort_of(t), admission)?,
                        };
                        memo.insert(t, value);
                    } else {
                        admission.vector(args.len().checked_add(1).ok_or(
                            IrError::AdmissionLimited(
                                crate::poly_big::admitted::Error::AddressSpace,
                            ),
                        )?)?;
                        stack.push((t, true));
                        for &a in &**args {
                            stack.push((a, false));
                        }
                    }
                }
            },
        }
    }

    admission.copy(&memo[&term])
}

/// The model-chosen value of a real division whose divisor is `0`, if the
/// assignment carries an interpretation for this numerator value (P2.5
/// free-division witnesses).
///
/// Real `(/ x 0)` is unspecified in SMT-LIB — a consistent function of the
/// numerator. The total convention is `x/0 = 0` (see `apply`), but the model
/// may carry a first-class interpretation of the division-at-zero value keyed
/// by the numerator. On a zero divisor with a rational numerator this consults
/// it: a hit returns `Some(chosen quotient)`; anything else (non-zero divisor,
/// algebraic operand, no entry) returns `None` and the caller delegates to
/// `apply` (the total `0` convention + overflow / algebraic handling).
fn real_div_zero_hit(vals: &[Value], assignment: &Assignment) -> Option<Value> {
    let (Value::Real(num), Value::Real(den)) = (vals.first()?, vals.get(1)?) else {
        return None;
    };
    if !den.is_zero() {
        return None;
    }
    assignment.real_div_zero(*num).map(Value::Real)
}

/// The largest bit-vector width a quantifier may range over in the evaluator
/// (`2^16` enumerated values); wider domains are an error.
const QUANTIFIER_EVAL_BIT_LIMIT: u32 = 16;

/// Evaluates `forall var. body` (or `exists`) by enumerating every value of
/// `var`'s sort, binding it, and conjoining (`forall`) / disjoining (`exists`)
/// the body's value, short-circuiting on the decisive case.
fn eval_quantifier(
    arena: &TermArena,
    var: SymbolId,
    body: TermId,
    is_forall: bool,
    assignment: &Assignment,
) -> Result<Value, IrError> {
    let sort = arena.symbol(var).1;
    let mut sub = assignment.clone();
    let mut check = |value: Value| -> Result<Option<bool>, IrError> {
        sub.set(var, value);
        let outcome = eval(arena, body, &sub)?
            .as_bool()
            .expect("quantified body is Bool-sorted");
        // Short-circuit: `forall` fails on the first false, `exists` succeeds on
        // the first true — i.e. when `outcome` differs from `is_forall`.
        if outcome ^ is_forall {
            Ok(Some(outcome))
        } else {
            Ok(None)
        }
    };
    match sort {
        Sort::Bool => {
            for value in [Value::Bool(false), Value::Bool(true)] {
                if let Some(decisive) = check(value)? {
                    return Ok(Value::Bool(decisive));
                }
            }
        }
        Sort::BitVec(width) if width <= QUANTIFIER_EVAL_BIT_LIMIT => {
            for value in 0..(1u128 << width) {
                if let Some(decisive) = check(Value::Bv { width, value })? {
                    return Ok(Value::Bool(decisive));
                }
            }
        }
        // A floating-point domain enumerates its `exp + sig`-bit patterns; an FP
        // value is represented as that bit-vector (ADR-0026).
        Sort::Float { exp, sig } if exp + sig <= QUANTIFIER_EVAL_BIT_LIMIT => {
            let width = exp + sig;
            for value in 0..(1u128 << width) {
                let raw = Value::Bv { width, value };
                let canonical = canonicalize_for_sort(sort, raw.clone());
                if canonical != raw {
                    continue;
                }
                if let Some(decisive) = check(canonical)? {
                    return Ok(Value::Bool(decisive));
                }
            }
        }
        other => return Err(IrError::UnsupportedQuantifierDomain(other)),
    }
    // No decisive case: `forall` holds, `exists` does not.
    Ok(Value::Bool(is_forall))
}

pub(crate) fn copy_scalar_admitted(
    value: &Value,
    budget: &mut crate::poly_big::admitted::Budget,
) -> Result<Value, IrError> {
    Admission::bounded(budget).copy(value)
}

pub(crate) fn equal_scalar_admitted(
    left: &Value,
    right: &Value,
    budget: &mut crate::poly_big::admitted::Budget,
) -> Result<bool, IrError> {
    let mut admission = Admission::bounded(budget);
    let values = [admission.copy(left)?, admission.copy(right)?];
    match apply_in(Op::Eq, &values, Sort::Bool, &mut admission)? {
        Value::Bool(value) => Ok(value),
        _ => Err(IrError::Unsupported("scalar equality result invariant")),
    }
}

fn apply_in(
    op: Op,
    values: &[Value],
    sort: Sort,
    admission: &mut Admission<'_>,
) -> Result<Value, IrError> {
    match admission.operation(op, values, sort)? {
        Some(value) => Ok(value),
        None => match op {
            Op::ConstArray { index } => array_equality::constant(sort, index, &values[0]),
            _ => apply(op, values),
        },
    }
}

/// Applies an operator to already-evaluated operand values.
///
/// Operand sorts are guaranteed by the typed builders, so mismatches here
/// are internal invariant violations and panic. By contrast, arithmetic
/// *overflow* (an `i128`-range result for Int/Real/bv2nat) is user-triggerable,
/// not an invariant violation, so it is reported as
/// [`IrError::ArithmeticOverflow`] (never a panic, never a wrapped wrong value):
/// the evaluator is the soundness trust anchor.
// A flat dispatch over the whole operator enum reads better than an
// artificial split; length is inherent to the operator count.
#[allow(clippy::too_many_lines)]
fn apply(op: Op, vals: &[Value]) -> Result<Value, IrError> {
    if matches!(op, Op::Eq)
        && let Some(value) = array_equality::equal(&vals[0], &vals[1])?
    {
        return Ok(Value::Bool(value));
    }

    // `bv2nat` of a WIDE (> 128-bit) operand crosses BV → Int, so it does NOT
    // belong on the "infallible, pure mod-2^width" wide path below (which has no
    // `Bv2Nat` arm and would panic). A wide value is non-negative; it has a
    // non-negative `i128` representation iff no bit at index ≥ 127 is set (i.e. it
    // is < 2^127 = i128::MAX + 1). Otherwise report overflow — never crash, never
    // wrap to a wrong (negative) integer.
    if matches!(op, Op::Bv2Nat)
        && let Some(Value::WideBv(w)) = vals.first()
    {
        if (127..w.width()).any(|i| w.bit(i)) {
            return Err(IrError::ArithmeticOverflow { op: "bv2nat" });
        }
        // No bit at index ≥ 127 is set, so the value is < 2^127 ≤ i128::MAX:
        // reconstruct it from its low bits (`to_u128` is unavailable for
        // width > 128). Each set bit contributes `2^i` with `i < 127`.
        let mut value: u128 = 0;
        for i in 0..127 {
            if w.bit(i) {
                value |= 1u128 << i;
            }
        }
        #[allow(clippy::cast_possible_wrap)] // guarded: value < 2^127 ≤ i128::MAX.
        return Ok(Value::Int(value as i128));
    }
    // Integers outside the `i128` range (ADR-1702 slice 2) are handled before
    // wide-BV result dispatch: int2bv can cross from WideInt to WideBv. This
    // guard must also come BEFORE the `int(...)` closure below: that
    // closure is `as_int().expect(...)`, and `as_int` returns `None` for a
    // `Value::WideInt`, so without this the evaluator would PANIC on a parsed
    // `2^256` literal — a panic on user input, on the one path every `sat` is
    // replayed through.
    if vals.iter().any(is_wide_int_value) {
        if supports_wide_int_path(op) {
            // Exact integer arithmetic and modular integer/BV conversion.
            // Integer results demote whenever they fit the narrow range.
            return Ok(apply_wide_int(op, vals));
        }
        return Err(IrError::Unsupported(
            "integer operand outside the i128 reference range",
        ));
    }
    // Bit-vectors wider than 128 bits take a separate path; the `u128` fast path
    // below is unchanged for the common case. This triggers when an operand is
    // already wide, or when a width-*growing* op produces a `> 128`-bit result
    // from `≤ 128`-bit operands (zero/sign-extend, concat, int2bv).
    let needs_wide_bv_path = vals.iter().any(is_wide_bv_value) || result_exceeds_128(op, vals);
    if needs_wide_bv_path && supports_wide_bv_path(op, vals) {
        // The wide path is all mod-2^width bit-vector arithmetic (no Int/Real
        // crossing), so it is infallible: no overflow can occur there.
        return Ok(apply_wide(op, vals));
    }
    let b = |v: &Value| v.as_bool().expect("builder guaranteed Bool operand");
    let bv = |v: &Value| v.as_bv().expect("builder guaranteed BitVec operand");
    let int = |v: &Value| v.as_int().expect("builder guaranteed Int operand");
    let real = |v: &Value| v.as_real().expect("builder guaranteed Real operand");
    Ok(match op {
        // --- Boolean ------------------------------------------------------
        Op::BoolNot => Value::Bool(!b(&vals[0])),
        Op::BoolAnd => Value::Bool(b(&vals[0]) && b(&vals[1])),
        Op::BoolOr => Value::Bool(b(&vals[0]) || b(&vals[1])),
        Op::BoolXor => Value::Bool(b(&vals[0]) ^ b(&vals[1])),
        Op::BoolImplies => Value::Bool(!b(&vals[0]) || b(&vals[1])),
        // --- bitwise -------------------------------------------------------
        Op::BvNot => {
            let (w, v) = bv(&vals[0]);
            Value::Bv {
                width: w,
                value: !v & mask(w),
            }
        }
        Op::BvAnd => bin_bv(vals, |x, y| x & y),
        Op::BvOr => bin_bv(vals, |x, y| x | y),
        Op::BvXor => bin_bv(vals, |x, y| x ^ y),
        Op::BvNand => bin_bv(vals, |x, y| !(x & y)),
        Op::BvNor => bin_bv(vals, |x, y| !(x | y)),
        Op::BvXnor => bin_bv(vals, |x, y| !(x ^ y)),
        // --- arithmetic ------------------------------------------------------
        Op::BvNeg => {
            let (w, v) = bv(&vals[0]);
            Value::Bv {
                width: w,
                value: v.wrapping_neg() & mask(w),
            }
        }
        Op::BvAdd => bin_bv(vals, u128::wrapping_add),
        Op::BvSub => bin_bv(vals, u128::wrapping_sub),
        Op::BvMul => bin_bv(vals, u128::wrapping_mul),
        Op::BvUdiv => bin_bv(vals, |x, y| x.checked_div(y).unwrap_or(u128::MAX)),
        Op::BvUrem => bin_bv(vals, |x, y| x.checked_rem(y).unwrap_or(x)),
        Op::BvSdiv => signed_bin(vals, |x, y| {
            if y == 0 {
                // SMT-LIB expansion: -1 for non-negative dividend, +1 else.
                if x >= 0 { -1 } else { 1 }
            } else {
                // Truncating division; i128::MIN / -1 wraps (width 128).
                x.checked_div(y).unwrap_or(x)
            }
        }),
        Op::BvSrem => signed_bin(vals, |x, y| {
            if y == 0 {
                x
            } else {
                // Sign follows the dividend; i128::MIN % -1 is 0.
                x.checked_rem(y).unwrap_or(0)
            }
        }),
        Op::BvSmod => signed_bin(vals, |x, y| {
            if y == 0 {
                x
            } else {
                let r = x.checked_rem(y).unwrap_or(0);
                // Sign follows the divisor (SMT-LIB bvsmod expansion).
                if r == 0 || (r < 0) == (y < 0) {
                    r
                } else {
                    r + y
                }
            }
        }),
        // --- shifts ----------------------------------------------------------
        Op::BvShl => {
            let (w, x) = bv(&vals[0]);
            let (_, k) = bv(&vals[1]);
            let value = if k >= u128::from(w) {
                0
            } else {
                (x << k) & mask(w)
            };
            Value::Bv { width: w, value }
        }
        Op::BvLshr => {
            let (w, x) = bv(&vals[0]);
            let (_, k) = bv(&vals[1]);
            let value = if k >= u128::from(w) { 0 } else { x >> k };
            Value::Bv { width: w, value }
        }
        Op::BvAshr => {
            let (w, x) = bv(&vals[0]);
            let (_, k) = bv(&vals[1]);
            let sign = (x >> (w - 1)) & 1 == 1;
            let value = if k >= u128::from(w) {
                if sign { mask(w) } else { 0 }
            } else {
                // i128 shift-right is arithmetic; k < w <= 128 here.
                #[allow(clippy::cast_possible_truncation)]
                let shift = k as u32;
                from_signed(w, to_signed(w, x) >> shift)
            };
            Value::Bv { width: w, value }
        }
        // --- comparisons -------------------------------------------------------
        Op::BvUlt => cmp_bv(vals, |x, y| x < y),
        Op::BvUle => cmp_bv(vals, |x, y| x <= y),
        Op::BvUgt => cmp_bv(vals, |x, y| x > y),
        Op::BvUge => cmp_bv(vals, |x, y| x >= y),
        Op::BvSlt => cmp_signed(vals, |x, y| x < y),
        Op::BvSle => cmp_signed(vals, |x, y| x <= y),
        Op::BvSgt => cmp_signed(vals, |x, y| x > y),
        Op::BvSge => cmp_signed(vals, |x, y| x >= y),
        // --- polymorphic ---------------------------------------------------------
        // Real-sorted equality may involve an *algebraic* operand, which is not
        // comparable by the derived structural `==` against a rational (and two
        // algebraic numbers need root-aware equality). Route any pair with a real
        // operand through the exact `real_cmp` (which handles
        // rational/algebraic/mixed); everything else uses structural equality.
        Op::Eq if is_real_value(&vals[0]) || is_real_value(&vals[1]) => {
            Value::Bool(real_cmp(&vals[0], &vals[1])?.is_eq())
        }
        Op::Eq if is_real_value(&vals[0]) && is_real_value(&vals[1]) && has_algebraic(vals) => {
            Value::Bool(real_cmp(&vals[0], &vals[1])?.is_eq())
        }
        Op::Eq => Value::Bool(vals[0] == vals[1]),
        Op::Ite => {
            if b(&vals[0]) {
                vals[1].clone()
            } else {
                vals[2].clone()
            }
        }
        // --- structural -----------------------------------------------------------
        Op::BvComp => {
            let (_, x) = bv(&vals[0]);
            let (_, y) = bv(&vals[1]);
            Value::Bv {
                width: 1,
                value: u128::from(x == y),
            }
        }
        Op::Extract { hi, lo } => {
            let (_, v) = bv(&vals[0]);
            let out = hi - lo + 1;
            Value::Bv {
                width: out,
                value: (v >> lo) & mask(out),
            }
        }
        Op::Concat => {
            let (wa, a) = bv(&vals[0]);
            let (wb, bb) = bv(&vals[1]);
            Value::Bv {
                width: wa + wb,
                value: ((a << wb) | bb) & mask(wa + wb),
            }
        }
        Op::ZeroExt { by } => {
            let (w, v) = bv(&vals[0]);
            Value::Bv {
                width: w + by,
                value: v,
            }
        }
        Op::SignExt { by } => {
            let (w, v) = bv(&vals[0]);
            let out = w + by;
            let sign = (v >> (w - 1)) & 1 == 1;
            let value = if sign { v | (mask(out) ^ mask(w)) } else { v };
            Value::Bv { width: out, value }
        }
        Op::RotateLeft { by } => rotate(&vals[0], by, true),
        Op::RotateRight { by } => rotate(&vals[0], by, false),
        // --- arrays (ADR-0010) ---------------------------------------------------
        Op::Select => match &vals[0] {
            Value::Array(array) => {
                let (_, index) = bv(&vals[1]);
                Value::Bv {
                    width: array.element_width(),
                    value: array.select(index),
                }
            }
            Value::GenericArray(array) => array.select(&vals[1]),
            _ => unreachable!("builder guaranteed Array operand"),
        },
        Op::Store => match &vals[0] {
            Value::Array(array) => {
                let (_, index) = bv(&vals[1]);
                let (_, element) = bv(&vals[2]);
                Value::Array(array.store(index, element))
            }
            Value::GenericArray(array) => {
                Value::GenericArray(array.store(vals[1].clone(), vals[2].clone()))
            }
            _ => unreachable!("builder guaranteed Array operand"),
        },
        Op::ConstArray { .. } => {
            return Err(IrError::Unsupported(
                "constant array evaluation requires owning sort",
            ));
        }
        Op::IntToReal => {
            let i = vals[0].as_int().expect("builder guaranteed Int operand");
            Value::Real(crate::rational::Rational::integer(i))
        }
        Op::RealToInt => {
            let r = real(&vals[0]);
            // Keep the small fast path. Promoted rational components must not
            // pass through the narrowing accessors; their floor can itself be
            // a wide integer, with canonical demotion when it fits again.
            if let (Some(n), Some(d)) = (r.checked_numerator(), r.checked_denominator()) {
                Value::Int(n.div_euclid(d))
            } else {
                let big = r.to_big_rational();
                let numerator = crate::WideInt::from_big(big.numer().clone());
                let denominator = crate::WideInt::from_big(big.denom().clone());
                Value::from_wide_int(numerator.div_euclid(&denominator))
            }
        }
        Op::RealIsInt => {
            let r = real(&vals[0]);
            Value::Bool(r.is_integer())
        }
        Op::Bv2Nat => {
            let (_, value) = bv(&vals[0]);
            // Unsigned BV value as a non-negative integer (within the i128
            // reference range; widths up to 127 are exact). A `u128` with the
            // high bit set is `> i128::MAX` and has no non-negative `i128`
            // representation: report overflow rather than wrapping to a (wrong)
            // negative integer — bv2nat is always non-negative.
            if value > i128::MAX as u128 {
                return Err(IrError::ArithmeticOverflow { op: "bv2nat" });
            }
            #[allow(clippy::cast_possible_wrap)] // guarded: value <= i128::MAX.
            Value::Int(value as i128)
        }
        Op::Int2Bv { width } => {
            let x = vals[0].as_int().expect("builder guaranteed Int operand");
            // x mod 2^width: the low `width` bits of x's two's-complement form.
            #[allow(clippy::cast_sign_loss)]
            let value = (x as u128) & mask(width);
            Value::Bv { width, value }
        }
        // Float's concrete representation is canonicalized because SMT-LIB has
        // one NaN value per format, not one value per IEEE NaN payload.
        Op::FpFromBits { exp, sig } => {
            let (_, value) = bv(&vals[0]);
            canonicalize_for_sort(
                Sort::Float { exp, sig },
                Value::Bv {
                    width: exp + sig,
                    value,
                },
            )
        }
        Op::RoundingModeFromBits => canonicalize_for_sort(Sort::RoundingMode, vals[0].clone()),
        // Handled in `eval` (needs the model interpretation and result sort).
        Op::Apply(_) => unreachable!("Op::Apply is evaluated against the model in `eval`"),
        // --- linear integer arithmetic (ADR-0014) --------------------------------
        // Integers are exact within the i128 reference range; out-of-range
        // intermediate values are a usage error (the bounded-LIA contract).
        Op::IntNeg => {
            let x = int(&vals[0]);
            // abs(i128::MIN) has no i128 representation: overflow, not a panic.
            Value::Int(
                x.checked_neg()
                    .ok_or(IrError::ArithmeticOverflow { op: "int_neg" })?,
            )
        }
        Op::IntAdd => int_bin(vals, "int_add", i128::checked_add)?,
        Op::IntSub => int_bin(vals, "int_sub", i128::checked_sub)?,
        Op::IntMul => int_bin(vals, "int_mul", i128::checked_mul)?,
        // Euclidean div/mod for nonzero divisors: `mod` is in `0..|b|`. Our
        // chosen zero-divisor completion is `div a 0 = 0`, `mod a 0 = a` (not
        // a universal SMT-LIB identity). `div_euclid`/`rem_euclid` implement
        // exactly the Euclidean semantics for `b ≠ 0`.
        Op::IntDiv => {
            let x = vals[0].as_int().expect("builder guaranteed Int operand");
            let y = vals[1].as_int().expect("builder guaranteed Int operand");
            let q = if y == 0 {
                0
            } else {
                // i128::MIN / -1 overflows: report it rather than panic.
                x.checked_div_euclid(y)
                    .ok_or(IrError::ArithmeticOverflow { op: "int_div" })?
            };
            Value::Int(q)
        }
        Op::IntMod => {
            let x = vals[0].as_int().expect("builder guaranteed Int operand");
            let y = vals[1].as_int().expect("builder guaranteed Int operand");
            let r = if y == 0 {
                x
            } else if y == -1 {
                // The remainder is zero even when the corresponding quotient
                // exceeds i128. Avoid the primitive's quotient-overflow trap.
                0
            } else {
                x.rem_euclid(y)
            };
            Value::Int(r)
        }
        Op::IntAbs => {
            let x = vals[0].as_int().expect("builder guaranteed Int operand");
            // abs(i128::MIN) has no i128 representation: overflow, not a panic.
            Value::Int(
                x.checked_abs()
                    .ok_or(IrError::ArithmeticOverflow { op: "int_abs" })?,
            )
        }
        // `int.pow2` (cvc5 total semantics, verbatim): `2^x` for `x ≥ 0` and the
        // DEFINED value `0` for `x < 0`. Overflow past the i128 reference range is
        // reported (never a wrapped/wrong value) so a dependent sat model degrades
        // to a graceful `unknown`.
        Op::IntPow2 => {
            let x = vals[0].as_int().expect("builder guaranteed Int operand");
            if x < 0 {
                Value::Int(0)
            } else if x < 127 {
                // 2^x with x ≤ 126 fits i128 (2^126 < i128::MAX); the shift is exact.
                Value::Int(1i128 << x)
            } else {
                return Err(IrError::ArithmeticOverflow { op: "int_pow2" });
            }
        }
        Op::IntLt => int_cmp(vals, |x, y| x < y),
        Op::IntLe => int_cmp(vals, |x, y| x <= y),
        Op::IntGt => int_cmp(vals, |x, y| x > y),
        Op::IntGe => int_cmp(vals, |x, y| x >= y),
        // --- linear real arithmetic (ADR-0015) -----------------------------------
        // Exact rational arithmetic. An `i128`-range overflow inside `Rational`
        // (a huge numerator/denominator, or `abs(i128::MIN)`) is reported as
        // `ArithmeticOverflow` rather than panicking — the evaluator never crashes.
        // Real field arithmetic over an *algebraic* operand is deferred past
        // ADR-0038 slice 1: decline exactly (graceful error → caller's `unknown`)
        // rather than return a wrong value. The rational fast path is unchanged.
        Op::RealNeg => {
            if matches!(&vals[0], Value::RealAlgebraic(_)) {
                algebraic_neg(&vals[0])?
            } else {
                Value::Real(
                    real(&vals[0])
                        .checked_neg()
                        .ok_or(IrError::ArithmeticOverflow { op: "real_neg" })?,
                )
            }
        }
        Op::RealAdd => {
            if has_algebraic(vals) {
                algebraic_add(&vals[0], &vals[1], "real_add")?
            } else {
                Value::Real(
                    real(&vals[0])
                        .checked_add(real(&vals[1]))
                        .ok_or(IrError::ArithmeticOverflow { op: "real_add" })?,
                )
            }
        }
        Op::RealSub => {
            if has_algebraic(vals) {
                // a − b = a + (−b).
                let neg_b = algebraic_neg(&vals[1])?;
                algebraic_add(&vals[0], &neg_b, "real_sub")?
            } else {
                Value::Real(
                    real(&vals[0])
                        .checked_sub(real(&vals[1]))
                        .ok_or(IrError::ArithmeticOverflow { op: "real_sub" })?,
                )
            }
        }
        Op::RealMul => {
            if has_algebraic(vals) {
                algebraic_mul(&vals[0], &vals[1], "real_mul")?
            } else {
                Value::Real(
                    real(&vals[0])
                        .checked_mul(real(&vals[1]))
                        .ok_or(IrError::ArithmeticOverflow { op: "real_mul" })?,
                )
            }
        }
        Op::RealDiv => {
            reject_algebraic(vals, "real_div")?;
            let (a, b) = (real(&vals[0]), real(&vals[1]));
            // Convention: x / 0 = 0 (SMT-LIB leaves it unspecified).
            if b == crate::rational::Rational::integer(0) {
                Value::Real(crate::rational::Rational::integer(0))
            } else {
                Value::Real(
                    a.checked_div(b)
                        .ok_or(IrError::ArithmeticOverflow { op: "real_div" })?,
                )
            }
        }
        Op::RealLt => Value::Bool(real_cmp(&vals[0], &vals[1])?.is_lt()),
        Op::RealLe => Value::Bool(real_cmp(&vals[0], &vals[1])?.is_le()),
        Op::RealGt => Value::Bool(real_cmp(&vals[0], &vals[1])?.is_gt()),
        Op::RealGe => Value::Bool(real_cmp(&vals[0], &vals[1])?.is_ge()),
        // --- sequences (ADR-0051, P2.7) ------------------------------------------
        // The empty sequence; its element key lives in the operator, not a value.
        Op::SeqEmpty(_) => Value::Seq(Vec::new()),
        // The one-element sequence `[x]` (the builder guarantees `x` is scalar).
        Op::SeqUnit => Admission::unbounded().sequence_unit(&vals[0])?,
        Op::SeqLen => match &vals[0] {
            Value::Seq(elements) => {
                // Length as an `Int` (the shared `len` term). A length exceeding
                // the `i128` reference range is impossible in practice; report it
                // gracefully rather than wrapping — the evaluator never lies.
                let len = i128::try_from(elements.len())
                    .map_err(|_| IrError::ArithmeticOverflow { op: "seq_len" })?;
                Value::Int(len)
            }
            // Well-sorted terms guarantee a `Seq` operand; decline gracefully
            // (never panic) if that invariant is somehow violated.
            _ => return Err(IrError::Unsupported("str.len of a non-sequence value")),
        },
        Op::SeqConcat => Admission::unbounded().sequence_concat(&vals[0], &vals[1])?,
        // Handled in `eval` (they bind a variable and enumerate its domain).
        Op::Forall(_) | Op::Exists(_) => {
            unreachable!("quantifiers are evaluated by enumeration in `eval`")
        }
        // Handled in `eval` (datatype ops need arena + `Result`).
        Op::DtConstruct { .. } | Op::DtSelect { .. } | Op::DtTest(_) => {
            unreachable!("datatype ops are evaluated in `eval`")
        }
    })
}

/// Whether `v` is a real-sorted value (rational or algebraic).
fn is_real_value(v: &Value) -> bool {
    matches!(v, Value::Real(_) | Value::RealAlgebraic(_))
}

/// If any operand is a [`Value::RealAlgebraic`], decline real *field arithmetic*
/// exactly. Used for the operations not yet covered by algebraic field
/// arithmetic (e.g. `RealDiv`).
fn reject_algebraic(vals: &[Value], op: &'static str) -> Result<(), IrError> {
    if vals.iter().any(|v| matches!(v, Value::RealAlgebraic(_))) {
        return Err(IrError::AlgebraicArithmeticUnsupported { op });
    }
    Ok(())
}

/// Whether any operand is a [`Value::RealAlgebraic`] (so the op needs algebraic
/// field arithmetic rather than the rational fast path).
fn has_algebraic(vals: &[Value]) -> bool {
    vals.iter().any(|v| matches!(v, Value::RealAlgebraic(_)))
}

/// Coerce a real-sorted operand into a [`RealAlgebraic`] (lifting a rational `c`
/// to the degree-1 algebraic number with defining poly `q·x − p`). `None` on
/// overflow.
fn as_algebraic(v: &Value) -> Option<crate::real_algebraic::RealAlgebraic> {
    match v {
        Value::RealAlgebraic(a) => Some(a.clone()),
        Value::Real(c) => crate::real_algebraic::RealAlgebraic::from_rational(*c),
        _ => None,
    }
}

/// Map an algebraic result back to a [`Value`]: if its defining polynomial is
/// degree 1 (`q·x − p`), the value is the exact rational `p/q` — return
/// [`Value::Real`] so the model stays rational; otherwise [`Value::RealAlgebraic`].
fn algebraic_to_value(a: crate::real_algebraic::RealAlgebraic) -> Value {
    if let Ok(Some(value)) = crate::poly_big::admitted::linear_rational_unbounded(&a) {
        Value::Real(value)
    } else {
        Value::RealAlgebraic(a)
    }
}

/// `−α` for an algebraic (or lifted-rational) operand, as a [`Value`]. Declines
/// to the graceful algebraic error on overflow / non-isolation.
fn algebraic_neg(v: &Value) -> Result<Value, IrError> {
    let a = as_algebraic(v).ok_or(IrError::AlgebraicArithmeticUnsupported { op: "real_neg" })?;
    let r = a
        .neg()
        .ok_or(IrError::AlgebraicArithmeticUnsupported { op: "real_neg" })?;
    Ok(algebraic_to_value(r))
}

/// `α + β` for real operands at least one of which is algebraic, as a [`Value`].
fn algebraic_add(lhs: &Value, rhs: &Value, op: &'static str) -> Result<Value, IrError> {
    let alpha = as_algebraic(lhs).ok_or(IrError::AlgebraicArithmeticUnsupported { op })?;
    let beta = as_algebraic(rhs).ok_or(IrError::AlgebraicArithmeticUnsupported { op })?;
    let sum = alpha
        .add(&beta)
        .ok_or(IrError::AlgebraicArithmeticUnsupported { op })?;
    Ok(algebraic_to_value(sum))
}

/// `α · β` for real operands at least one of which is algebraic, as a [`Value`].
/// A rational-`0` operand short-circuits to the exact rational `0` (a
/// [`RealAlgebraic`] is never `0`, so only a lifted rational can be zero).
fn algebraic_mul(lhs: &Value, rhs: &Value, op: &'static str) -> Result<Value, IrError> {
    if matches!(lhs, Value::Real(c) if c.is_zero()) || matches!(rhs, Value::Real(c) if c.is_zero())
    {
        return Ok(Value::Real(crate::rational::Rational::zero()));
    }
    let alpha = as_algebraic(lhs).ok_or(IrError::AlgebraicArithmeticUnsupported { op })?;
    let beta = as_algebraic(rhs).ok_or(IrError::AlgebraicArithmeticUnsupported { op })?;
    let prod = alpha
        .mul(&beta)
        .ok_or(IrError::AlgebraicArithmeticUnsupported { op })?;
    Ok(algebraic_to_value(prod))
}

/// Compares two real-sorted operands exactly, supporting *algebraic* operands
/// (ADR-0038): rational vs rational uses cross-multiplication; an algebraic
/// number vs a rational refines its isolating interval ([`crate::RealAlgebraic::compare_rational`]);
/// two algebraic numbers use exact common-root analysis and otherwise refine
/// independently checked intervals until disjoint. Representation Eq is not used.
///
/// Reports [`IrError::ArithmeticOverflow`] (`op: "real_cmp"`) on any `i128`
/// overflow or a refinement that does not converge — never a panic, never a wrong
/// order. The evaluator is the soundness trust anchor.
fn real_cmp(a: &Value, b: &Value) -> Result<core::cmp::Ordering, IrError> {
    let overflow = || IrError::ArithmeticOverflow { op: "real_cmp" };
    match (a, b) {
        (Value::Real(x), Value::Real(y)) => x.checked_cmp(y).ok_or_else(overflow),
        (Value::RealAlgebraic(x), Value::Real(y)) => x.compare_rational(y).ok_or_else(overflow),
        (Value::Real(x), Value::RealAlgebraic(y)) => {
            // α (y) vs c (x): flip the orientation of (c vs α).
            y.compare_rational(x)
                .map(core::cmp::Ordering::reverse)
                .ok_or_else(overflow)
        }
        (Value::RealAlgebraic(x), Value::RealAlgebraic(y)) => {
            algebraic_cmp(x, y).ok_or_else(overflow)
        }
        _ => panic!("real_cmp on non-real operands"),
    }
}

/// Exact numeric ordering of two independently isolated algebraic values.
/// A common root establishes equality; otherwise refinement establishes order.
/// Returns `None` on overflow or non-convergence (caller maps to overflow).
fn algebraic_cmp(
    x: &crate::real_algebraic::RealAlgebraic,
    y: &crate::real_algebraic::RealAlgebraic,
) -> Option<core::cmp::Ordering> {
    crate::poly_big::admitted::compare_algebraic_unbounded(x, y).ok()
}

/// The bit-vector width an operand value carries (`Bv`/`WideBv`), else `None`.
fn bv_width_of(v: &Value) -> Option<u32> {
    match v {
        Value::Bv { width, .. } => Some(*width),
        Value::WideBv(w) => Some(w.width()),
        _ => None,
    }
}

/// Whether `op` over `vals` yields a bit-vector wider than 128 bits — true only
/// for the width-growing operators (the rest preserve or shrink width, so a wide
/// result already implies a wide operand, caught separately).
fn result_exceeds_128(op: Op, vals: &[Value]) -> bool {
    match op {
        Op::ZeroExt { by } | Op::SignExt { by } => {
            bv_width_of(&vals[0]).is_some_and(|w| w + by > 128)
        }
        Op::Concat => {
            matches!((bv_width_of(&vals[0]), bv_width_of(&vals[1])), (Some(a), Some(b)) if a + b > 128)
        }
        Op::Int2Bv { width } => width > 128,
        _ => false,
    }
}

fn is_bv_value(v: &Value) -> bool {
    matches!(v, Value::Bv { .. } | Value::WideBv(_))
}

/// Whether `v` is an integer outside the `i128` reference range.
fn is_wide_int_value(v: &Value) -> bool {
    matches!(v, Value::WideInt(_))
}

/// The operators whose evaluation is defined at arbitrary integer magnitude.
///
/// Deliberately a small, explicit list rather than a fallback: an operator that
/// is not here declines with `IrError::Unsupported`, which the solver turns into
/// `unknown`. Adding one means committing to an exact `BigInt` rule for it in
/// [`apply_wide_int`], not to a narrowing conversion.
fn supports_wide_int_path(op: Op) -> bool {
    matches!(
        op,
        Op::Eq
            | Op::IntNeg
            | Op::IntAdd
            | Op::IntSub
            | Op::IntMul
            | Op::IntDiv
            | Op::IntMod
            | Op::IntAbs
            | Op::IntLt
            | Op::IntLe
            | Op::IntGt
            | Op::IntGe
            | Op::Int2Bv { .. }
    )
}

/// Exact integer evaluation at arbitrary magnitude.
///
/// Integer results go through [`Value::from_wide_int`], which demotes back to
/// [`Value::Int`] when it fits, so a computation that grows past `i128` and
/// cancels back returns the ordinary narrow value and each integer keeps exactly
/// one representation. Integer/BV conversion similarly chooses the canonical
/// narrow or wide bit-vector representation for its output width.
///
/// It cannot fail: `BigInt` has no overflow, `supports_wide_int_path` has
/// already excluded every operator without an exact rule, and the evaluator chooses
/// the completion `div a 0 = 0` / `mod a 0 = a`. So it returns a `Value`, not a `Result` — a
/// `Result` here would be an error channel nothing can ever put anything into.
fn apply_wide_int(op: Op, vals: &[Value]) -> Value {
    let int = |v: &Value| {
        v.integer()
            .expect("wide integer path entered with an Int operand")
    };
    match op {
        Op::Eq => Value::Bool(vals[0] == vals[1]),
        Op::IntNeg => Value::from_wide_int(int(&vals[0]).neg()),
        Op::IntAdd => Value::from_wide_int(int(&vals[0]).add(&int(&vals[1]))),
        Op::IntSub => Value::from_wide_int(int(&vals[0]).sub(&int(&vals[1]))),
        Op::IntMul => Value::from_wide_int(int(&vals[0]).mul(&int(&vals[1]))),
        // Euclidean div/mod, verbatim from the narrow path: `mod` lands in
        // `0..|b|`, and by SMT-LIB convention `div a 0 = 0`, `mod a 0 = a`.
        Op::IntDiv => {
            let (x, y) = (int(&vals[0]), int(&vals[1]));
            if y.is_zero() {
                Value::Int(0)
            } else {
                Value::from_wide_int(x.div_euclid(&y))
            }
        }
        Op::IntMod => {
            let (x, y) = (int(&vals[0]), int(&vals[1]));
            if y.is_zero() {
                Value::from_wide_int(x)
            } else {
                Value::from_wide_int(x.rem_euclid(&y))
            }
        }
        Op::IntAbs => Value::from_wide_int(int(&vals[0]).abs()),
        Op::IntLt => Value::Bool(int(&vals[0]).compare(&int(&vals[1])).is_lt()),
        Op::IntLe => Value::Bool(int(&vals[0]).compare(&int(&vals[1])).is_le()),
        Op::IntGt => Value::Bool(int(&vals[0]).compare(&int(&vals[1])).is_gt()),
        Op::IntGe => Value::Bool(int(&vals[0]).compare(&int(&vals[1])).is_ge()),
        Op::Int2Bv { width } => {
            let value = int(&vals[0]);
            // BigInt::bit reads the signed two's-complement expansion, so
            // keeping precisely `width` low bits is reduction modulo 2^width.
            let bits = (0..width)
                .map(|i| value.big().bit(u64::from(i)))
                .collect::<Vec<_>>();
            let result = crate::wide::WideUint::from_lsb_bits(&bits);
            if width <= 128 {
                Value::Bv {
                    width,
                    value: result.to_u128(),
                }
            } else {
                Value::WideBv(result)
            }
        }
        other => unreachable!("apply_wide_int: {other:?} is not in supports_wide_int_path"),
    }
}

fn is_wide_bv_value(v: &Value) -> bool {
    match v {
        Value::WideBv(_) => true,
        Value::Bv { width, .. } => *width > 128,
        _ => false,
    }
}

fn supports_wide_bv_path(op: Op, vals: &[Value]) -> bool {
    match op {
        Op::BvNot
        | Op::BvAnd
        | Op::BvOr
        | Op::BvXor
        | Op::BvNand
        | Op::BvNor
        | Op::BvXnor
        | Op::BvNeg
        | Op::BvAdd
        | Op::BvSub
        | Op::BvMul
        | Op::BvUdiv
        | Op::BvUrem
        | Op::BvSdiv
        | Op::BvSrem
        | Op::BvSmod
        | Op::BvShl
        | Op::BvLshr
        | Op::BvAshr
        | Op::BvUlt
        | Op::BvUle
        | Op::BvUgt
        | Op::BvUge
        | Op::BvSlt
        | Op::BvSle
        | Op::BvSgt
        | Op::BvSge
        | Op::BvComp
        | Op::Extract { .. }
        | Op::Concat
        | Op::ZeroExt { .. }
        | Op::SignExt { .. }
        | Op::RotateLeft { .. }
        | Op::RotateRight { .. }
        | Op::FpFromBits { .. }
        | Op::Int2Bv { .. } => true,
        Op::Eq => vals.iter().all(is_bv_value),
        Op::Ite => vals.get(1).is_some_and(|then_value| {
            vals.get(2)
                .is_some_and(|else_value| is_bv_value(then_value) && is_bv_value(else_value))
        }),
        _ => false,
    }
}

/// The wide (`> 128`-bit) bit-vector evaluation path, reached from [`apply`] only
/// when an operand is a [`Value::WideBv`]. Operands are normalized to
/// [`crate::wide::WideUint`] (a `Value::Bv` widens losslessly), the operator runs
/// via its validated `WideUint` implementation, and a `≤ 128`-bit result narrows
/// back to a `Value::Bv` (so the two representations never overlap).
#[allow(clippy::too_many_lines)]
fn apply_wide(op: Op, vals: &[Value]) -> Value {
    use crate::wide::WideUint;
    let w = |v: &Value| -> WideUint {
        match v {
            Value::WideBv(x) => x.clone(),
            Value::Bv { width, value } => WideUint::from_u128(*value, *width),
            _ => panic!("apply_wide on a non-bit-vector operand"),
        }
    };
    // Narrow a result back to `Value::Bv` when it fits 128 bits.
    let pack = |r: WideUint| -> Value {
        if r.width() <= 128 {
            Value::Bv {
                width: r.width(),
                value: r.to_u128(),
            }
        } else {
            Value::WideBv(r)
        }
    };
    // The shift amount (second operand) as a `u32`, saturated to the width.
    let shift_amount = |amount: &WideUint, width: u32| -> u32 {
        let width_w = WideUint::from_u128(u128::from(width), amount.width());
        if amount.uge(&width_w) {
            width
        } else {
            // amount < width fits a u32: read its low bits.
            let bits = amount.to_lsb_bits();
            let mut n = 0u32;
            for (i, &bit) in bits.iter().take(32).enumerate() {
                if bit {
                    n |= 1u32 << i;
                }
            }
            n
        }
    };
    let one_bit = |b: bool| Value::Bv {
        width: 1,
        value: u128::from(b),
    };
    match op {
        Op::BvNot => pack(w(&vals[0]).not()),
        Op::BvAnd => pack(w(&vals[0]).and(&w(&vals[1]))),
        Op::BvOr => pack(w(&vals[0]).or(&w(&vals[1]))),
        Op::BvXor => pack(w(&vals[0]).xor(&w(&vals[1]))),
        Op::BvNand => pack(w(&vals[0]).and(&w(&vals[1])).not()),
        Op::BvNor => pack(w(&vals[0]).or(&w(&vals[1])).not()),
        Op::BvXnor => pack(w(&vals[0]).xor(&w(&vals[1])).not()),
        Op::BvNeg => pack(w(&vals[0]).neg()),
        Op::BvAdd => pack(w(&vals[0]).add(&w(&vals[1]))),
        Op::BvSub => pack(w(&vals[0]).sub(&w(&vals[1]))),
        Op::BvMul => pack(w(&vals[0]).mul(&w(&vals[1]))),
        Op::BvUdiv => pack(w(&vals[0]).udiv(&w(&vals[1]))),
        Op::BvUrem => pack(w(&vals[0]).urem(&w(&vals[1]))),
        Op::BvSdiv => pack(w(&vals[0]).sdiv(&w(&vals[1]))),
        Op::BvSrem => pack(w(&vals[0]).srem(&w(&vals[1]))),
        Op::BvSmod => pack(w(&vals[0]).smod(&w(&vals[1]))),
        Op::BvShl => {
            let a = w(&vals[0]);
            let k = shift_amount(&w(&vals[1]), a.width());
            pack(a.shl(k))
        }
        Op::BvLshr => {
            let a = w(&vals[0]);
            let k = shift_amount(&w(&vals[1]), a.width());
            pack(a.lshr(k))
        }
        Op::BvAshr => {
            let a = w(&vals[0]);
            let k = shift_amount(&w(&vals[1]), a.width());
            pack(a.ashr(k))
        }
        Op::BvUlt => Value::Bool(w(&vals[0]).ult(&w(&vals[1]))),
        Op::BvUle => Value::Bool(w(&vals[0]).ule(&w(&vals[1]))),
        Op::BvUgt => Value::Bool(w(&vals[1]).ult(&w(&vals[0]))),
        Op::BvUge => Value::Bool(w(&vals[0]).uge(&w(&vals[1]))),
        Op::BvSlt => Value::Bool(w(&vals[0]).slt(&w(&vals[1]))),
        Op::BvSle => Value::Bool(w(&vals[0]).sle(&w(&vals[1]))),
        Op::BvSgt => Value::Bool(w(&vals[1]).slt(&w(&vals[0]))),
        Op::BvSge => Value::Bool(w(&vals[1]).sle(&w(&vals[0]))),
        Op::Eq => Value::Bool(w(&vals[0]) == w(&vals[1])),
        Op::BvComp => one_bit(w(&vals[0]) == w(&vals[1])),
        Op::Ite => {
            if vals[0].as_bool().expect("ite condition is Bool") {
                vals[1].clone()
            } else {
                vals[2].clone()
            }
        }
        Op::Extract { hi, lo } => pack(w(&vals[0]).extract(hi, lo)),
        Op::Concat => pack(w(&vals[0]).concat(&w(&vals[1]))),
        Op::ZeroExt { by } => pack(w(&vals[0]).zero_ext(by)),
        Op::SignExt { by } => pack(w(&vals[0]).sign_ext(by)),
        Op::RotateLeft { by } => {
            let a = w(&vals[0]);
            let k = by % a.width().max(1);
            pack(a.shl(k).or(&a.lshr(a.width() - k)))
        }
        Op::RotateRight { by } => {
            let a = w(&vals[0]);
            let k = by % a.width().max(1);
            pack(a.lshr(k).or(&a.shl(a.width() - k)))
        }
        Op::FpFromBits { exp, sig } => {
            canonicalize_for_sort(Sort::Float { exp, sig }, pack(w(&vals[0])))
        }
        // `(_ int2bv width)` with width > 128: the integer mod 2^width as a
        // two's-complement wide value (low 128 bits, sign-extended).
        Op::Int2Bv { width } => {
            let x = vals[0].as_int().expect("int2bv operand is Int");
            #[allow(clippy::cast_sign_loss)]
            let low = WideUint::from_u128(x as u128, 128.min(width));
            pack(if width > 128 {
                low.sign_ext(width - 128)
            } else {
                low
            })
        }
        other => panic!("apply_wide: operator {other:?} not supported on wide bit-vectors"),
    }
}

/// Interprets a masked value as a two's-complement signed integer.
fn to_signed(width: u32, value: u128) -> i128 {
    let sign = (value >> (width - 1)) & 1 == 1;
    let extended = if sign { value | !mask(width) } else { value };
    #[allow(clippy::cast_possible_wrap)]
    let signed = extended as i128;
    signed
}

/// Masks a signed result back into `width` bits.
fn from_signed(width: u32, value: i128) -> u128 {
    #[allow(clippy::cast_sign_loss)]
    let unsigned = value as u128;
    unsigned & mask(width)
}

fn bin_bv(vals: &[Value], f: impl Fn(u128, u128) -> u128) -> Value {
    let (w, x) = vals[0].as_bv().expect("builder guaranteed BitVec operand");
    let (_, y) = vals[1].as_bv().expect("builder guaranteed BitVec operand");
    Value::Bv {
        width: w,
        value: f(x, y) & mask(w),
    }
}

fn signed_bin(vals: &[Value], f: impl Fn(i128, i128) -> i128) -> Value {
    let (w, x) = vals[0].as_bv().expect("builder guaranteed BitVec operand");
    let (_, y) = vals[1].as_bv().expect("builder guaranteed BitVec operand");
    Value::Bv {
        width: w,
        value: from_signed(w, f(to_signed(w, x), to_signed(w, y))),
    }
}

fn cmp_bv(vals: &[Value], f: impl Fn(u128, u128) -> bool) -> Value {
    let (_, x) = vals[0].as_bv().expect("builder guaranteed BitVec operand");
    let (_, y) = vals[1].as_bv().expect("builder guaranteed BitVec operand");
    Value::Bool(f(x, y))
}

fn cmp_signed(vals: &[Value], f: impl Fn(i128, i128) -> bool) -> Value {
    let (w, x) = vals[0].as_bv().expect("builder guaranteed BitVec operand");
    let (_, y) = vals[1].as_bv().expect("builder guaranteed BitVec operand");
    Value::Bool(f(to_signed(w, x), to_signed(w, y)))
}

fn int_bin(
    vals: &[Value],
    what: &'static str,
    f: impl Fn(i128, i128) -> Option<i128>,
) -> Result<Value, IrError> {
    let x = vals[0].as_int().expect("builder guaranteed Int operand");
    let y = vals[1].as_int().expect("builder guaranteed Int operand");
    // An out-of-range result (e.g. `i128::MAX + 1`) is reported as overflow
    // rather than panicking — the evaluator is the soundness trust anchor.
    f(x, y)
        .map(Value::Int)
        .ok_or(IrError::ArithmeticOverflow { op: what })
}

fn int_cmp(vals: &[Value], f: impl Fn(i128, i128) -> bool) -> Value {
    let x = vals[0].as_int().expect("builder guaranteed Int operand");
    let y = vals[1].as_int().expect("builder guaranteed Int operand");
    Value::Bool(f(x, y))
}

fn rotate(val: &Value, by: u32, left: bool) -> Value {
    let (w, v) = val.as_bv().expect("builder guaranteed BitVec operand");
    // Builders normalize `by` modulo width, so 0 <= by < w here.
    let k = if left { by } else { (w - by) % w };
    let value = if k == 0 {
        v
    } else {
        ((v << k) | (v >> (w - k))) & mask(w)
    };
    Value::Bv { width: w, value }
}

#[cfg(test)]
mod overflow_tests {
    //! The evaluator is the soundness trust anchor: an out-of-range arithmetic
    //! result must become a graceful `Err(ArithmeticOverflow)` — never a panic,
    //! never a wrapped (wrong) value. Correct in-range results are unchanged.

    use super::{Assignment, eval};
    use crate::error::IrError;
    use crate::rational::Rational;
    use crate::{Sort, TermArena, Value};

    fn overflow(op: &'static str) -> IrError {
        IrError::ArithmeticOverflow { op }
    }

    #[test]
    fn wide_integer_to_real_preserves_explicit_unsupported_decline() {
        let mut arena = TermArena::new();
        let integer = crate::WideInt::parse("170141183460469231731687303715884105728").unwrap();
        let input = arena.int_const_big(integer);
        let term = arena.int_to_real(input).unwrap();
        assert!(matches!(
            eval(&arena, term, &Assignment::new()),
            Err(IrError::Unsupported(_))
        ));
        assert!(matches!(
            super::eval_scalar_admitted(
                &arena,
                term,
                &Assignment::new(),
                &mut crate::poly_big::admitted::Budget::new(
                    crate::poly_big::admitted::Limits::default()
                )
            ),
            Err(IrError::Unsupported(_))
        ));
    }

    #[test]
    fn bv2nat_128bit_high_bit_set_is_graceful_overflow() {
        // value = 2^127: a 128-bit BV with the high bit set. As a non-negative
        // integer this is > i128::MAX, so there is no i128 representation —
        // overflow, NOT a wrapped negative integer, NOT a panic.
        let mut arena = TermArena::new();
        let v = arena.bv_const(128, 1u128 << 127).unwrap();
        let t = arena.bv2nat(v).unwrap();
        assert_eq!(eval(&arena, t, &Assignment::new()), Err(overflow("bv2nat")));
    }

    #[test]
    fn bv2nat_127bit_max_is_correct_positive() {
        // A 127-bit all-ones value = 2^127 - 1 = i128::MAX: still exactly
        // representable, so bv2nat must succeed with the correct positive Int.
        let mut arena = TermArena::new();
        let v = arena.bv_const(127, (1u128 << 127) - 1).unwrap();
        let t = arena.bv2nat(v).unwrap();
        assert_eq!(
            eval(&arena, t, &Assignment::new()),
            Ok(Value::Int(i128::MAX))
        );
    }

    #[test]
    fn bv2nat_small_value_unchanged() {
        let mut arena = TermArena::new();
        let v = arena.bv_const(8, 200).unwrap();
        let t = arena.bv2nat(v).unwrap();
        assert_eq!(eval(&arena, t, &Assignment::new()), Ok(Value::Int(200)));
    }

    #[test]
    fn bv2nat_wide_high_bit_set_is_graceful_overflow() {
        // A 256-bit all-ones value (≫ i128::MAX): bv2nat of a WIDE operand crosses
        // BV → Int. It must report overflow gracefully, NEVER panic on the wide
        // path (regression for the missing `apply_wide` Bv2Nat arm).
        let mut arena = TermArena::new();
        let v = arena.wide_bv_const(crate::wide::WideUint::ones(256));
        let t = arena.bv2nat(v).unwrap();
        assert_eq!(eval(&arena, t, &Assignment::new()), Err(overflow("bv2nat")));
    }

    #[test]
    fn bv2nat_wide_small_value_is_exact() {
        // A 256-bit value whose only set bits are low (42): it fits a non-negative
        // i128, so bv2nat must succeed exactly — not over-conservatively overflow.
        let mut arena = TermArena::new();
        let v = arena.wide_bv_const(crate::wide::WideUint::from_u128(42, 256));
        let t = arena.bv2nat(v).unwrap();
        assert_eq!(eval(&arena, t, &Assignment::new()), Ok(Value::Int(42)));
    }

    #[test]
    fn int_mul_overflow_is_graceful() {
        let mut arena = TermArena::new();
        let a = arena.int_const(i128::MAX);
        let b = arena.int_const(2);
        let t = arena.int_mul(a, b).unwrap();
        assert_eq!(
            eval(&arena, t, &Assignment::new()),
            Err(overflow("int_mul"))
        );
    }

    #[test]
    fn int_add_overflow_is_graceful() {
        let mut arena = TermArena::new();
        let a = arena.int_const(i128::MAX);
        let b = arena.int_const(1);
        let t = arena.int_add(a, b).unwrap();
        assert_eq!(
            eval(&arena, t, &Assignment::new()),
            Err(overflow("int_add"))
        );
    }

    #[test]
    fn int_neg_of_min_is_graceful() {
        let mut arena = TermArena::new();
        let a = arena.int_const(i128::MIN);
        let t = arena.int_neg(a).unwrap();
        assert_eq!(
            eval(&arena, t, &Assignment::new()),
            Err(overflow("int_neg"))
        );
    }

    #[test]
    fn int_abs_of_min_is_graceful() {
        let mut arena = TermArena::new();
        let a = arena.int_const(i128::MIN);
        let t = arena.int_abs(a).unwrap();
        assert_eq!(
            eval(&arena, t, &Assignment::new()),
            Err(overflow("int_abs"))
        );
    }

    #[test]
    fn promoted_rational_floor_has_exact_integer_output() {
        use axeyum_arith::big::{BigInt, BigRational};
        let large = (BigInt::from(1_u8) << 223_u32) + 17_u8;
        let cases = [
            (large.clone(), BigInt::from(1)),
            (-large.clone(), BigInt::from(1)),
            (large.clone(), BigInt::from(3)),
            (-large.clone(), BigInt::from(3)),
            (BigInt::from(1), large.clone()),
            (BigInt::from(-1), large.clone()),
            (&large * 2_u8, large),
        ];
        for (numerator, denominator) in cases {
            // Independent truncating division plus the negative-fraction
            // correction; the native implementation owns Euclidean flooring.
            let mut expected = &numerator / &denominator;
            if numerator < BigInt::from(0) && &numerator % &denominator != BigInt::from(0) {
                expected -= 1;
            }
            let rational =
                Rational::from_big_rational(&BigRational::new(numerator, denominator)).unwrap();
            let mut arena = TermArena::new();
            let literal = arena.real_const(rational);
            let floor = arena.real_to_int(literal).unwrap();
            assert_eq!(
                eval(&arena, floor, &Assignment::new()),
                Ok(Value::from_wide_int(crate::WideInt::from_big(expected)))
            );
        }
    }
    #[test]
    fn promoted_rational_integrality_is_exact() {
        use axeyum_arith::big::{BigInt, BigRational};
        let large = (BigInt::from(1_u8) << 223_u32) + 17_u8;
        for (numerator, denominator, expected) in [
            (large.clone(), BigInt::from(1), true),
            (-large.clone(), BigInt::from(1), true),
            (large.clone(), BigInt::from(3), false),
            (BigInt::from(1), large.clone(), false),
            (BigInt::from(0), large, true),
        ] {
            let rational =
                Rational::from_big_rational(&BigRational::new(numerator, denominator)).unwrap();
            let mut arena = TermArena::new();
            let literal = arena.real_const(rational);
            let integer = arena.real_is_int(literal).unwrap();
            assert_eq!(
                eval(&arena, integer, &Assignment::new()),
                Ok(Value::Bool(expected))
            );
        }
    }

    #[test]
    fn integer_bitvector_crossings_preserve_modular_bits_at_all_widths() {
        use crate::{WideInt, WideUint};

        // Independent expected bits: a sparse positive integer and its
        // additive inverse, with nonzero information above the narrow range.
        let magnitude = WideInt::parse("340282366920938463463374607431768211457").unwrap();
        for negative in [false, true] {
            let value = if negative {
                magnitude.neg()
            } else {
                magnitude.clone()
            };
            for width in [129, 8, 128, 257] {
                let mut arena = TermArena::new();
                let integer = arena.int_const_big(value.clone());
                let term = arena.int2bv(width, integer).unwrap();
                let bits = (0..width)
                    .map(|i| {
                        if negative {
                            i != 128
                        } else {
                            i == 0 || i == 128
                        }
                    })
                    .collect::<Vec<_>>();
                let expected = WideUint::from_lsb_bits(&bits);
                let expected = if width <= 128 {
                    Value::Bv {
                        width,
                        value: expected.to_u128(),
                    }
                } else {
                    Value::WideBv(expected)
                };
                assert_eq!(eval(&arena, term, &Assignment::new()), Ok(expected));
            }
        }
    }

    #[test]
    fn integer_remainder_boundary_population_is_exact() {
        for (dividend, divisor, expected) in [
            (7, 3, 1),
            (-7, 3, 2),
            (7, -3, 1),
            (-7, -3, 2),
            (i128::MIN, 1, 0),
            (i128::MAX, 0, i128::MAX),
            (i128::MIN, -1, 0),
        ] {
            let mut arena = TermArena::new();
            let lhs = arena.int_const(dividend);
            let rhs = arena.int_const(divisor);
            let term = arena.int_mod(lhs, rhs).unwrap();
            assert_eq!(
                eval(&arena, term, &Assignment::new()),
                Ok(Value::Int(expected))
            );
        }
    }

    #[test]
    fn int_arithmetic_in_range_unchanged() {
        let mut arena = TermArena::new();
        let a = arena.int_const(6);
        let b = arena.int_const(7);
        let t = arena.int_mul(a, b).unwrap();
        assert_eq!(eval(&arena, t, &Assignment::new()), Ok(Value::Int(42)));
    }

    #[test]
    fn real_mul_overflow_is_graceful() {
        // (i128::MAX / 1) * (i128::MAX / 1): numerator overflows i128.
        let mut arena = TermArena::new();
        let a = arena.real_const(Rational::integer(i128::MAX));
        let b = arena.real_const(Rational::integer(i128::MAX));
        let t = arena.real_mul(a, b).unwrap();
        assert_eq!(
            eval(&arena, t, &Assignment::new()),
            Err(overflow("real_mul"))
        );
    }

    #[test]
    fn real_neg_of_min_is_graceful() {
        let mut arena = TermArena::new();
        let a = arena.real_const(Rational::integer(i128::MIN));
        let t = arena.real_neg(a).unwrap();
        assert_eq!(
            eval(&arena, t, &Assignment::new()),
            Err(overflow("real_neg"))
        );
    }

    #[test]
    fn real_add_overflow_is_graceful() {
        // 1/(i128::MAX) + 1/2 cross-multiplies a huge denominator → overflow.
        let mut arena = TermArena::new();
        let a = arena.real_const(Rational::new(1, i128::MAX));
        let b = arena.real_const(Rational::new(1, 2));
        let t = arena.real_add(a, b).unwrap();
        assert_eq!(
            eval(&arena, t, &Assignment::new()),
            Err(overflow("real_add"))
        );
    }

    #[test]
    fn real_arithmetic_in_range_unchanged() {
        let mut arena = TermArena::new();
        let a = arena.real_const(Rational::new(1, 3));
        let b = arena.real_const(Rational::new(1, 6));
        let t = arena.real_add(a, b).unwrap();
        assert_eq!(
            eval(&arena, t, &Assignment::new()),
            Ok(Value::Real(Rational::new(1, 2)))
        );
    }

    #[test]
    fn wide_bv_arithmetic_does_not_overflow() {
        // A 200-bit add is mod-2^200: still infallible (no Int crossing), so it
        // must succeed (the Ok-wrapping of the wide path didn't break it).
        let mut arena = TermArena::new();
        let a = arena.bv_const(200, 5).unwrap();
        let b = arena.bv_const(200, 7).unwrap();
        let t = arena.bv_add(a, b).unwrap();
        let result = eval(&arena, t, &Assignment::new()).unwrap();
        // 5 + 7 = 12 at width 200.
        let expected = arena.bv_const(200, 12).unwrap();
        let expected_v = eval(&arena, expected, &Assignment::new()).unwrap();
        assert_eq!(result, expected_v);
        // Sanity: it is a bit-vector of width 200.
        assert!(matches!(arena.sort_of(t), Sort::BitVec(200)));
    }
}

#[cfg(test)]
mod eval_with_memo_tests {
    use std::collections::HashMap;

    use super::{Assignment, eval, eval_with_memo};
    use crate::{Sort, TermArena, Value};

    /// `eval_with_memo` with an empty memo equals `eval`; and reusing a persistent
    /// memo across an assignment change — with the changed symbol's dependent
    /// subterms invalidated — yields the same value as a fresh `eval` (the
    /// incremental contract).
    #[test]
    fn incremental_memo_matches_fresh_eval() {
        let mut arena = TermArena::new();
        let x = arena.declare("x", Sort::BitVec(8)).unwrap();
        let y = arena.declare("y", Sort::BitVec(8)).unwrap();
        let (xv, yv) = (arena.var(x), arena.var(y));
        let sum = arena.bv_add(xv, yv).unwrap(); // depends on x and y
        let ten = arena.bv_const(8, 10).unwrap();
        let goal = arena.eq(sum, ten).unwrap(); // (x + y) == 10

        let mut asg = Assignment::new();
        asg.set(x, Value::Bv { width: 8, value: 3 });
        asg.set(y, Value::Bv { width: 8, value: 7 });

        // Empty memo == eval; memo is populated with subterm values.
        let mut memo: HashMap<_, _> = HashMap::new();
        let inc = eval_with_memo(&arena, goal, &asg, &mut memo).unwrap();
        assert_eq!(inc, eval(&arena, goal, &asg).unwrap());
        assert_eq!(inc, Value::Bool(true)); // 3 + 7 == 10

        // Change x := 4. Invalidate the cone of x — its own symbol node `xv` PLUS
        // every subterm depending on it (`sum`, `goal`); `y` and the constant are
        // reused. (Forgetting `xv` would silently reuse the stale x=3 value — the
        // invalidation contract includes the changed symbol's own node.) The
        // incremental result must equal a fresh eval over the new assignment.
        asg.set(x, Value::Bv { width: 8, value: 4 });
        memo.remove(&xv);
        memo.remove(&sum);
        memo.remove(&goal);
        let inc2 = eval_with_memo(&arena, goal, &asg, &mut memo).unwrap();
        assert_eq!(inc2, eval(&arena, goal, &asg).unwrap());
        assert_eq!(inc2, Value::Bool(false)); // 4 + 7 == 11 ≠ 10
    }
}
