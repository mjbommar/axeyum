//! `axeyum.smt` — decide an SMT-LIB script, and replay the model yourself.
//!
//! One function, [`solve`], over the Rust text front door
//! [`axeyum_solver::smtlib::solve_smtlib`] (ADR-0052). The Python surface adds
//! nothing the Rust API lacks: no logic selection the Rust call cannot make, no
//! access to the declared `:status` on the solving path, and no way to turn an
//! `unknown` into anything other than an `unknown`.
#![allow(
    // PyO3's calling convention hands `PyRef` guards and owned `Vec` arguments
    // in by value; there is no by-reference form.
    clippy::needless_pass_by_value,
    clippy::trivially_copy_pass_by_ref
)]

use std::collections::BTreeMap;
use std::time::Duration;

use std::sync::atomic::{AtomicU64, Ordering};

use axeyum_ir::{Sort, SymbolId, TermArena, TermId, Value};
use axeyum_smtlib::{
    Script, ScriptCommand, SmtError, SourceStringSatProblem, decode_packed_string_value,
    parse_script_within,
};
use axeyum_solver::smtlib::{
    SmtLibSolved, solve_smtlib_get_assertions, solve_smtlib_get_assignment, solve_smtlib_get_info,
    solve_smtlib_get_option, solve_smtlib_get_proof, solve_smtlib_get_value,
    solve_smtlib_incremental, solve_smtlib_least_witness, solve_smtlib_unsat_core,
    solve_smtlib_with_model,
};
use axeyum_solver::{
    BitLoweringMode, CheckResult, Model, SmtLibResponse, SolverConfig, SolverError, UnknownReason,
    check_model, solve_smtlib_session,
};
use pyo3::prelude::*;
use pyo3::types::{PyDict, PyList, PyModule};

use crate::convert::{model_dict, value_to_py};
use crate::error::{AxeyumError, BudgetExceeded, SmtLibParseError};
use crate::ir::types::check_epoch;
use crate::solver::results::parse_model_preference;

/// Script epochs come from a range disjoint from `Arena`'s, so a `Term` and a
/// `ScriptTerm` can never be silently interchanged even by hand-built handles.
static NEXT_SCRIPT_EPOCH: AtomicU64 = AtomicU64::new(1 << 32);

/// Hands out the next script epoch.
fn next_script_epoch() -> u64 {
    NEXT_SCRIPT_EPOCH.fetch_add(1, Ordering::Relaxed)
}

/// A term inside a parsed [`Script`](axeyum.smt.Script).
///
/// Distinct from [`ir.Term`](axeyum.ir.Term) on purpose: a script owns its own
/// arena, so its terms are not usable against an `ir.Arena` and vice versa.
#[cfg_attr(
    feature = "stub-gen",
    pyo3_stub_gen::derive::gen_stub_pyclass(module = "axeyum._native.smt")
)]
#[pyclass(frozen, from_py_object, module = "axeyum", name = "ScriptTerm")]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ScriptTerm {
    epoch: u64,
    id: TermId,
}

impl ScriptTerm {
    fn new(epoch: u64, id: TermId) -> Self {
        Self { epoch, id }
    }

    fn resolve(self, epoch: u64) -> PyResult<TermId> {
        check_epoch(epoch, self.epoch, "ScriptTerm")?;
        Ok(self.id)
    }
}

#[cfg_attr(feature = "stub-gen", pyo3_stub_gen::derive::gen_stub_pymethods)]
#[pymethods]
impl ScriptTerm {
    /// The epoch of the script that minted this handle.
    #[getter]
    fn epoch(&self) -> u64 {
        self.epoch
    }

    /// The dense index inside the owning script's arena.
    #[getter]
    fn raw(&self) -> u32 {
        u32::try_from(self.id.index()).unwrap_or(u32::MAX)
    }

    fn __repr__(&self) -> String {
        format!("ScriptTerm(epoch={}, raw={})", self.epoch, self.id.index())
    }

    fn __eq__(&self, other: &Bound<'_, PyAny>) -> bool {
        other
            .cast::<Self>()
            .is_ok_and(|other| *self == *other.get())
    }

    fn __hash__(&self) -> u64 {
        (self.epoch << 16) ^ (self.id.index() as u64)
    }
}

/// Keep only the assignments and the terms that belong to the same run.
enum ReplayState {
    Length {
        problem: SourceStringSatProblem,
        witness: axeyum_smtlib::SourceStringWitness,
    },
    Skeleton(Box<SmtLibSolved>),
    Flat {
        arena: Box<TermArena>,
        assertions: Vec<TermId>,
        model: Model,
    },
    Words {
        problem: SourceStringSatProblem,
        bindings: BTreeMap<String, Vec<u32>>,
    },
}

impl ReplayState {
    fn check(&self) -> Result<bool, SolverError> {
        match self {
            Self::Length { problem, witness } => {
                problem.check_length_witness(witness).ok_or_else(|| {
                    SolverError::Backend(
                        "admitted source length replay lost its assignment".to_owned(),
                    )
                })
            }
            Self::Skeleton(solved) => solved.replay_word_skeleton().ok_or_else(|| {
                SolverError::Backend("admitted word skeleton lost its assignment".to_owned())
            }),
            Self::Flat {
                arena,
                assertions,
                model,
            } => check_model(arena, assertions, model),
            Self::Words { problem, bindings } => {
                problem.check_word_bindings(bindings).ok_or_else(|| {
                    SolverError::Backend("admitted word replay lost its source view".to_owned())
                })
            }
        }
    }
}

/// The result of deciding one SMT-LIB script.
///
/// `status` is `"sat"`, `"unsat"` or `"unknown"`. **`unknown` is a value**, not
/// an exception (CLAUDE.md hard rule): a budget-exhausted or incomplete run
/// returns an `Outcome` whose `detail` says why.
#[cfg_attr(
    feature = "stub-gen",
    pyo3_stub_gen::derive::gen_stub_pyclass(module = "axeyum._native.smt")
)]
#[pyclass(frozen, module = "axeyum", name = "Outcome")]
pub struct Outcome {
    status: &'static str,
    logic: Option<String>,
    expected_status: Option<String>,
    detail: String,
    reason: Option<UnknownReason>,
    model: Py<PyDict>,
    replay: Option<ReplayState>,
    replay_unavailable: Option<String>,
}

#[cfg_attr(feature = "stub-gen", pyo3_stub_gen::derive::gen_stub_pymethods)]
#[pymethods]
impl Outcome {
    /// `"sat"`, `"unsat"`, or `"unknown"`.
    #[getter]
    fn status(&self) -> &'static str {
        self.status
    }

    /// The script's `(set-logic ...)`, when it declared one.
    #[getter]
    fn logic(&self) -> Option<&str> {
        self.logic.as_deref()
    }

    /// The script's own `(set-info :status ...)`, echoed for cross-checking.
    ///
    /// This is ground truth *about* the benchmark and is never consulted while
    /// solving; the binding cannot pass it to the solver because
    /// `solve_smtlib` does not take it.
    #[getter]
    fn expected_status(&self) -> Option<&str> {
        self.expected_status.as_deref()
    }

    /// The classified `unknown` reason, rendered; empty for a decided query.
    #[getter]
    fn detail(&self) -> &str {
        &self.detail
    }

    /// Stable solver reason kind for an unknown result, otherwise `None`.
    #[getter]
    fn reason_kind(&self) -> Option<&'static str> {
        self.reason.as_ref().map(|reason| reason.kind.wire_name())
    }

    /// Diagnostic text for an unknown result, otherwise `None`.
    #[getter]
    fn reason_detail(&self) -> Option<&str> {
        self.reason.as_ref().map(|reason| reason.detail.as_str())
    }

    /// The satisfying assignment, `{declared name: value}`, in declaration
    /// order. Empty unless `status == "sat"`.
    ///
    /// # Errors
    ///
    /// Propagates any Python error raised while copying the dictionary.
    #[getter]
    fn model<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyDict>> {
        self.model.bind(py).copy()
    }

    /// Re-checks the model against the original assertions, in Rust.
    ///
    /// Checks the original assignment with `check_model` or re-evaluates
    /// the active source assertions on the returned string bindings.
    /// No second solve is used to obtain a different witness.
    ///
    /// Quantified replay can use a source certificate or a concrete
    /// integer witness. An unsupported quantified assertion
    /// or a missing flat witness can leave a SAT outcome without replay.
    /// Check `replay_available` first. Missing replay raises
    /// [`ReplayUnavailable`]. Only a checked mismatch returns `False`.
    ///
    /// # Errors
    ///
    /// Raises `ReplayUnavailable` when no replay state exists, and
    /// `AxeyumError` if the evaluator fails on a term it cannot interpret.
    fn replay(&self, py: Python<'_>) -> PyResult<bool> {
        let Some(state) = self.replay.as_ref() else {
            return Err(crate::error::ReplayUnavailable::new_err(
                self.replay_unavailable.clone().unwrap_or_else(|| {
                    "no replay state; check `replay_available` first".to_owned()
                }),
            ));
        };
        py.detach(|| state.check()).map_err(map_solver_error)
    }

    /// Whether `replay()` has an assignment and its corresponding assertions.
    #[getter]
    fn replay_available(&self) -> bool {
        self.replay.is_some()
    }

    /// Why `replay()` would raise, or `None` when it is available.
    #[getter]
    fn replay_unavailable_reason(&self) -> Option<&str> {
        self.replay_unavailable.as_deref()
    }

    fn __repr__(&self) -> String {
        format!(
            "Outcome(status={:?}, logic={}, expected_status={})",
            self.status,
            optional_repr(self.logic.as_deref()),
            optional_repr(self.expected_status.as_deref()),
        )
    }
}

/// `repr()` of an optional string, the way Python spells it.
fn optional_repr(value: Option<&str>) -> String {
    value.map_or_else(|| "None".to_owned(), |text| format!("{text:?}"))
}

/// Decides an SMT-LIB 2 script.
///
/// Every budget is a **value contract**: exhausting one yields
/// `status == "unknown"` with a `detail`, never an exception. The two `mpsc`
/// progress sinks of the Rust `SolverConfig` are not bound.
///
/// # Errors
///
/// Raises `SmtLibParseError` when the text is malformed or uses a construct
/// outside the supported fragment, and `AxeyumError` for any other solver
/// failure.
#[cfg_attr(
    feature = "stub-gen",
    pyo3_stub_gen::derive::gen_stub_pyfunction(module = "axeyum._native.smt")
)]
#[pyfunction]
#[pyo3(signature = (
    script,
    *,
    timeout_ms = 10_000,
    resource_limit = None,
    memory_limit_mb = None,
    node_budget = None,
    cnf_variable_budget = None,
    cnf_clause_budget = None,
    prove_unsat = false,
    preprocess = true,
    model_preference = "any",
))]
#[allow(clippy::fn_params_excessive_bools, clippy::too_many_arguments)]
fn solve(
    py: Python<'_>,
    script: &str,
    timeout_ms: u64,
    resource_limit: Option<u64>,
    memory_limit_mb: Option<u64>,
    node_budget: Option<u64>,
    cnf_variable_budget: Option<u64>,
    cnf_clause_budget: Option<u64>,
    prove_unsat: bool,
    preprocess: bool,
    model_preference: &str,
) -> PyResult<Outcome> {
    let config = script_config(
        timeout_ms,
        resource_limit,
        memory_limit_mb,
        node_budget,
        cnf_variable_budget,
        cnf_clause_budget,
        prove_unsat,
        preprocess,
    )
    .with_model_preference(parse_model_preference(model_preference)?);
    // ONE front-door call. `solve_smtlib_with_model` IS the front door --
    // `solve_smtlib` is a projection of it -- and it hands back the arena the
    // decided terms live in, the assertion stack that was decided, and that run's
    // own model. So the replay re-checks exactly what was decided, and the second
    // solve this function used to pay on every `sat` is gone.
    let solved = py
        .detach(|| {
            let solved = solve_smtlib_with_model(script, &config)?;
            Ok::<_, SolverError>(finish(solved))
        })
        .map_err(map_solver_error)?;
    let Finished {
        status,
        logic,
        expected_status,
        detail,
        reason,
        replay,
        replay_unavailable,
        named,
    } = solved;

    Ok(Outcome {
        status,
        logic,
        expected_status,
        detail,
        reason,
        model: model_dict(py, &named)?.unbind(),
        replay,
        replay_unavailable,
    })
}

/// A decided script with the smallest-magnitude witness the bounded re-solve
/// ladder found (ADR-2140, item 7 of the 2026-09-16 list).
///
/// `outcome` is an ordinary `Outcome` -- same `status`, and `model` /
/// `replay()` describe the RETURNED witness -- and `bound` is the magnitude
/// bound that witness satisfies (`1`, `16`, `256` or `4096`: every bounded
/// symbol `x` has `-bound <= x <= bound` in two's complement), or `None` when
/// no rung applied or succeeded and the unbounded model was returned.
#[cfg_attr(
    feature = "stub-gen",
    pyo3_stub_gen::derive::gen_stub_pyclass(module = "axeyum._native.smt")
)]
#[pyclass(frozen, module = "axeyum", name = "Witness")]
pub struct Witness {
    outcome: Py<Outcome>,
    bound: Option<u128>,
}

#[cfg_attr(feature = "stub-gen", pyo3_stub_gen::derive::gen_stub_pymethods)]
#[pymethods]
impl Witness {
    /// The verdict and the returned witness.
    #[getter]
    fn outcome(&self, py: Python<'_>) -> Py<Outcome> {
        self.outcome.clone_ref(py)
    }

    /// `"sat"`, `"unsat"`, or `"unknown"` -- `outcome.status`, for convenience.
    #[getter]
    fn status(&self, py: Python<'_>) -> &'static str {
        self.outcome.bind(py).get().status
    }

    /// The magnitude bound the witness satisfies, or `None` (unbounded).
    #[getter]
    fn bound(&self) -> Option<u128> {
        self.bound
    }

    fn __repr__(&self, py: Python<'_>) -> String {
        format!(
            "Witness(status={:?}, bound={:?})",
            self.outcome.bind(py).get().status,
            self.bound
        )
    }
}

/// Decides an SMT-LIB 2 script and, on `sat`, re-solves under growing
/// magnitude bounds (1, 16, 256, 4096) on `symbols` -- every declared
/// bit-vector constant when `symbols` is `None` or empty -- returning the first bounded
/// witness, else the unbounded one, with the bound reported (ADR-2140).
///
/// This is the ladder `python/examples/cindergraph_defects/check.py` used to
/// run by hand with up to five subprocess solves per finding. The verdict is
/// the unbounded one; a rung can only replace the MODEL, and the returned
/// model always replays against the script's own assertions.
///
/// # Errors
///
/// As `solve`: `SmtLibParseError` for malformed text, `AxeyumError` for any
/// other solver failure.
#[cfg_attr(
    feature = "stub-gen",
    pyo3_stub_gen::derive::gen_stub_pyfunction(module = "axeyum._native.smt")
)]
#[pyfunction]
#[pyo3(signature = (
    script,
    symbols = None,
    *,
    timeout_ms = 10_000,
    resource_limit = None,
    memory_limit_mb = None,
    preprocess = true,
))]
fn least_witness(
    py: Python<'_>,
    script: &str,
    symbols: Option<Vec<String>>,
    timeout_ms: u64,
    resource_limit: Option<u64>,
    memory_limit_mb: Option<u64>,
    preprocess: bool,
) -> PyResult<Witness> {
    let config = script_config(
        timeout_ms,
        resource_limit,
        memory_limit_mb,
        None,
        None,
        None,
        false,
        preprocess,
    );
    let symbols = symbols.unwrap_or_default();
    let names: Vec<&str> = symbols.iter().map(String::as_str).collect();
    let (finished, bound) = py
        .detach(|| {
            let witness = solve_smtlib_least_witness(script, &names, &config)?;
            let bound = witness.bound;
            Ok::<_, SolverError>((finish(witness.solved), bound))
        })
        .map_err(map_solver_error)?;
    let Finished {
        status,
        logic,
        expected_status,
        detail,
        reason,
        replay,
        replay_unavailable,
        named,
    } = finished;
    let outcome = Py::new(
        py,
        Outcome {
            status,
            logic,
            expected_status,
            detail,
            reason,
            model: model_dict(py, &named)?.unbind(),
            replay,
            replay_unavailable,
        },
    )?;
    Ok(Witness { outcome, bound })
}

/// Everything `solve` derives from one front-door run without holding the GIL.
///
/// Split out so the whole Rust half -- solving, the quantifier check, the model
/// completion and the packed-string lift -- happens inside a single
/// [`Python::detach`], rather than re-attaching between phases.
struct Finished {
    status: &'static str,
    logic: Option<String>,
    expected_status: Option<String>,
    detail: String,
    reason: Option<UnknownReason>,
    replay: Option<ReplayState>,
    replay_unavailable: Option<String>,
    named: Vec<(String, Value)>,
}

/// Turns one [`SmtLibSolved`] into the parts an [`Outcome`] is built from.
fn finish(mut solved: SmtLibSolved) -> Finished {
    let status = verdict_name(&solved.outcome.result);
    let reason = match &solved.outcome.result {
        CheckResult::Unknown(reason) => Some(reason.clone()),
        _ => None,
    };
    let detail = reason
        .as_ref()
        .map_or_else(String::new, |reason| format!("{reason:?}"));
    let logic = solved.outcome.logic.take();
    let expected_status = solved.outcome.expected_status.take();
    let (replay, replay_unavailable, named) = if status == "sat" {
        let missing_flat = solved.model.is_none();
        let built = match solved.model.take() {
            Some(model) => replay_state(
                &mut solved.script,
                std::mem::take(&mut solved.assertions),
                model,
            ),
            None => word_replay_state(&mut solved)
                .or_else(|reason| length_replay_state(&mut solved).ok_or(reason)),
        };
        match built {
            Ok((state, named)) => (Some(state), None, named),
            Err(_) if missing_flat && solved.replay_word_skeleton().is_some() => {
                let named = skeleton_model(&solved);
                (Some(ReplayState::Skeleton(Box::new(solved))), None, named)
            }
            Err(reason) => (
                None,
                Some(reason),
                source_route_model(&solved.script, &solved.outcome.result),
            ),
        }
    } else {
        (
            None,
            Some(format!("no model to replay for a {status:?} outcome")),
            Vec::new(),
        )
    };
    Finished {
        status,
        logic,
        expected_status,
        detail,
        reason,
        replay,
        replay_unavailable,
        named,
    }
}

/// Builds the front-door configuration from the shared keyword set.
#[allow(clippy::fn_params_excessive_bools, clippy::too_many_arguments)]
fn script_config(
    timeout_ms: u64,
    resource_limit: Option<u64>,
    memory_limit_mb: Option<u64>,
    node_budget: Option<u64>,
    cnf_variable_budget: Option<u64>,
    cnf_clause_budget: Option<u64>,
    prove_unsat: bool,
    preprocess: bool,
) -> SolverConfig {
    let mut config = SolverConfig::new().with_timeout(Duration::from_millis(timeout_ms));
    config.resource_limit = resource_limit;
    config.memory_limit_mb = memory_limit_mb;
    config.node_budget = node_budget;
    config.cnf_variable_budget = cnf_variable_budget;
    config.cnf_clause_budget = cnf_clause_budget;
    config.prove_unsat = prove_unsat;
    config.preprocess = preprocess;
    config.bit_lowering_mode = BitLoweringMode::Eager;
    config
}

/// A missing flat view cannot be recovered by solving an unrelated
/// encoding. Admit source replay only when it can return a definite bool.
/// Keep a checked mismatch visible to the caller through `Outcome.replay()`.
fn word_replay_state(
    solved: &mut SmtLibSolved,
) -> Result<(ReplayState, Vec<(String, Value)>), String> {
    let bindings = solved.source_word_bindings().ok_or_else(|| {
        if solved.script.word_only_fallback.is_some() {
            "word-only parse has no complete source replay assignment".to_owned()
        } else if axeyum_solver::smtlib::smtlib_query_assertions(&solved.script).is_ok_and(
            |terms| {
                terms
                    .into_iter()
                    .any(|t| contains_quantifier(&solved.script.arena, t))
            },
        ) {
            "quantified assertion without a replayable witness".to_owned()
        } else {
            "no flat model or complete source word assignment for this result".to_owned()
        }
    })?;
    let problem = solved
        .script
        .source_string_sat_problem
        .take()
        .ok_or_else(|| "missing source word assertions".to_owned())?;
    if problem.check_word_bindings(&bindings).is_none() {
        solved.script.source_string_sat_problem = Some(problem);
        return Err("source word replay unavailable for this assertion or size".to_owned());
    }
    // Render the same bindings we checked. A separate packed lookup may
    // otherwise display a different value or omit the variable entirely.
    let named = problem
        .string_variables()
        .map(|(name, _)| {
            let value = Value::Seq(
                bindings[name]
                    .iter()
                    .map(|&point| Value::Bv {
                        width: Sort::STRING_ELEM_WIDTH,
                        value: u128::from(point),
                    })
                    .collect(),
            );
            (name.to_owned(), value)
        })
        .collect();
    Ok((ReplayState::Words { problem, bindings }, named))
}

fn length_replay_state(solved: &mut SmtLibSolved) -> Option<(ReplayState, Vec<(String, Value)>)> {
    let witness = solved.source_length_witness()?;
    let problem = solved.script.source_string_sat_problem.as_ref()?;
    problem.check_length_witness(&witness)?;
    let named = source_route_model(&solved.script, &solved.outcome.result);
    let problem = solved.script.source_string_sat_problem.take()?;
    Some((ReplayState::Length { problem, witness }, named))
}

/// Gives each visible unconstrained symbol the solver's own
/// well-founded default, so `check_model` sees a total assignment.
///
/// A symbol with no well-founded default is left unassigned and `check_model`
/// reports it, rather than this code inventing a value.
fn complete_with_defaults(script: &Script, model: &mut Model) {
    let visible = script.model_symbol_filter_at(0);
    let unassigned: Vec<(SymbolId, Sort)> = script
        .arena
        .symbols()
        .filter(|(symbol, _, _)| visible(*symbol) && model.get_ref(*symbol).is_none())
        .map(|(symbol, _, sort)| (symbol, sort))
        .collect();
    for (symbol, sort) in unassigned {
        if let Some(value) = axeyum_ir::well_founded_default(&script.arena, sort) {
            model.set(symbol, value);
        }
    }
}

/// After a definite skeleton check, expose exactly the word assignments
/// validated by the guard. A declined replay never takes this branch.
fn skeleton_model(solved: &SmtLibSolved) -> Vec<(String, Value)> {
    let script = &solved.script;
    if script.word_only_fallback.is_none() {
        return source_route_model(script, &solved.outcome.result);
    }
    let CheckResult::Sat(model) = &solved.outcome.result else {
        return Vec::new();
    };
    script
        .fallback_membership_symbols()
        .iter()
        .map(|(name, id)| {
            (
                name.clone(),
                model.get(*id).expect("checked membership assignment"),
            )
        })
        .collect()
}

/// The user-facing model for a `sat` the source-level string routes decided.
///
/// Those routes reason over the SOURCE expressions, so their witness binds the
/// `!weq!<name>` sequence symbols the parser shares between the word skeleton
/// and the word problem -- not the packed bit-vector the declared `String`
/// lowered to, which stays unbound. Reading the packed symbol alone (what
/// `named_constants` does) therefore reports `{}` for a query that was decided
/// with a witness in hand.
///
/// Keyed on `Script::declared_strings` and on the parser's own `!weq!` naming,
/// never on sort or width: a `Seq` bound to some other internal symbol is not
/// this variable's value, and reporting it would be a wrong model rather than a
/// missing one.
fn source_route_model(script: &Script, result: &CheckResult) -> Vec<(String, Value)> {
    let CheckResult::Sat(model) = result else {
        return Vec::new();
    };
    script
        .model_declarations_at(0)
        .0
        .iter()
        .filter_map(|&symbol| {
            let (name, _sort) = script.arena.symbol(symbol);
            if let Some(value) = model.get(symbol) {
                return Some((
                    name.to_owned(),
                    render_declared_string(script, symbol, value),
                ));
            }
            if !script.declared_strings.iter().any(|&(s, _)| s == symbol) {
                return None;
            }
            // The word route's own binding, already a `Seq` of code points --
            // the same shape `render_declared_string` produces from a packing.
            let word = script.arena.find_internal_symbol(&format!("!weq!{name}"))?;
            let value @ Value::Seq(_) = model.get(word)? else {
                return None;
            };
            Some((name.to_owned(), value))
        })
        .collect()
}

/// Assembles the replay state from ONE front-door run.
///
/// No solving happens here: `assertions` and `model` are what
/// [`solve_smtlib_with_model`] just decided, and both index `script.arena`, so
/// the [`check_model`] this feeds re-checks exactly the run that produced the
/// verdict. The old shape of this function re-solved the script to recover an
/// arena, which cost a second front-door call on every `sat` AND let the replay
/// be built from a different route than the one that answered.
///
/// Returns `Err` with a human reason for the cases that genuinely have nothing
/// to replay rather than inventing one.
fn replay_state(
    script: &mut Script,
    assertions: Vec<TermId>,
    mut model: Model,
) -> Result<(ReplayState, Vec<(String, Value)>), String> {
    if let Some(term) = assertions.iter().copied().find(|&term| {
        model.quantified_uf_model_sat_certificate(term).is_none()
            && contains_quantifier(&script.arena, term)
    }) && !(assertions.len() == 1 && has_int_witness(&script.arena, term, &model))
    {
        return Err(format!(
            "assertion {} is quantified; the ground evaluator cannot decide a quantifier, so a `sat` here is not replayable through `check_model`",
            axeyum_ir::render(&script.arena, term)
        ));
    }
    complete_with_defaults(script, &mut model);
    let named = named_constants(script, &model);
    let arena = std::mem::take(&mut script.arena);
    Ok((
        ReplayState::Flat {
            arena: Box::new(arena),
            assertions,
            model,
        },
        named,
    ))
}

// Availability checks only the presence of a typed witness. The user's
// replay call tests its polarity against the original body.
fn has_int_witness(arena: &TermArena, term: TermId, model: &Model) -> bool {
    use axeyum_ir::{Op, TermNode};
    let (binder, body) = match arena.node(term) {
        TermNode::App {
            op: Op::Exists(binder),
            args,
        } => (*binder, args[0]),
        TermNode::App {
            op: Op::BoolNot,
            args,
        } => {
            let TermNode::App {
                op: Op::Forall(binder),
                args,
            } = arena.node(args[0])
            else {
                return false;
            };
            (*binder, args[0])
        }
        _ => return false,
    };
    arena.symbol(binder).1 == Sort::Int
        && matches!(model.get_ref(binder), Some(Value::Int(_)))
        && !contains_quantifier(arena, body)
}

/// Whether `term`'s DAG contains a `forall`/`exists` node.
fn contains_quantifier(arena: &TermArena, term: TermId) -> bool {
    let mut stack = vec![term];
    let mut seen = std::collections::HashSet::new();
    while let Some(current) = stack.pop() {
        if !seen.insert(current) {
            continue;
        }
        if let axeyum_ir::TermNode::App { op, args } = arena.node(current) {
            if matches!(op, axeyum_ir::Op::Forall(_) | axeyum_ir::Op::Exists(_)) {
                return true;
            }
            stack.extend(args.iter().copied());
        }
    }
    false
}

/// The user-declared constants of `script` with their model values, in
/// declaration order.
///
/// Symbols the model leaves unconstrained are omitted rather than defaulted:
/// the completion the Rust `(get-model)` path performs lives in a private
/// helper, and inventing a value here would be a claim the solver did not make.
fn named_constants(script: &Script, model: &Model) -> Vec<(String, Value)> {
    script
        .model_declarations_at(0)
        .0
        .iter()
        .filter_map(|&symbol| {
            let value = model.get(symbol)?;
            let (name, _sort) = script.arena.symbol(symbol);
            Some((
                name.to_owned(),
                render_declared_string(script, symbol, value),
            ))
        })
        .collect()
}

/// Renders a declared `String`'s packed bit-vector value as a sequence value.
///
/// ADR-0029 gives a declared `String` the IR sort `(_ BitVec string_total(m))`,
/// so without this a `String` variable comes back as a bit-vector. Keyed on
/// `Script::declared_strings`, never on the width: decoding a genuine
/// `(_ BitVec 100)` would be a WRONG model rather than merely an unreadable one.
/// A packing the decoder rejects is left as the raw bit-vector for the same
/// reason.
fn render_declared_string(script: &Script, symbol: SymbolId, value: Value) -> Value {
    if !script.declared_strings.iter().any(|&(s, _)| s == symbol) {
        return value;
    }
    match decode_packed_string_value(&value) {
        Some(bytes) => Value::Seq(
            bytes
                .iter()
                .map(|&b| Value::Bv {
                    width: Sort::STRING_ELEM_WIDTH,
                    value: u128::from(b),
                })
                .collect(),
        ),
        None => value,
    }
}

/// Maps a Rust solver error onto the Python exception hierarchy.
fn map_solver_error(error: SolverError) -> PyErr {
    match error {
        SolverError::Parse(what) => SmtLibParseError::new_err(what),
        other => AxeyumError::new_err(other.to_string()),
    }
}

/// The default single-query budget the `_smtlib` helpers share.
fn default_config(timeout_ms: u64) -> SolverConfig {
    SolverConfig::new().with_timeout(Duration::from_millis(timeout_ms))
}

/// One response to one SMT-LIB output command.
///
/// `Unsupported` and `Error` stay distinct: the first says the command is
/// outside the implemented surface, the second that it was illegal in the
/// state the script had reached. Collapsing them loses the difference between
/// "we do not do that" and "that script is wrong".
#[cfg_attr(
    feature = "stub-gen",
    pyo3_stub_gen::derive::gen_stub_pyclass(module = "axeyum._native.smt")
)]
#[pyclass(frozen, module = "axeyum", name = "Response")]
pub struct Response {
    kind: &'static str,
    text: Option<String>,
    status: Option<&'static str>,
    values: Option<Py<PyList>>,
    command: Option<String>,
    reason: Option<UnknownReason>,
}

#[cfg_attr(feature = "stub-gen", pyo3_stub_gen::derive::gen_stub_pymethods)]
#[pymethods]
impl Response {
    /// `"check-sat"`, `"model"`, `"values"`, `"unsat-core"`, `"proof"`,
    /// `"echo"`, `"assertions"`, `"option"`, `"unsupported"`, `"error"` or `"success"`.
    #[getter]
    fn kind(&self) -> &'static str {
        self.kind
    }

    /// The verdict, for a `"check-sat"` response.
    #[getter]
    fn status(&self) -> Option<&'static str> {
        self.status
    }

    /// Stable solver reason kind for an unknown result, otherwise `None`.
    #[getter]
    fn reason_kind(&self) -> Option<&'static str> {
        self.reason.as_ref().map(|reason| reason.kind.wire_name())
    }

    /// Diagnostic text for an unknown result, otherwise `None`.
    #[getter]
    fn reason_detail(&self) -> Option<&str> {
        self.reason.as_ref().map(|reason| reason.detail.as_str())
    }

    /// The response payload as text, including the value of an option.
    #[getter]
    fn text(&self) -> Option<&str> {
        self.text.as_deref()
    }

    /// The command this response answers, for `"option"`, `"unsupported"` or `"error"`.
    #[getter]
    fn command(&self) -> Option<&str> {
        self.command.as_deref()
    }

    /// The list payload, or the single requested key for an `"option"` response.
    #[getter]
    fn values<'py>(&self, py: Python<'py>) -> Option<Bound<'py, PyList>> {
        self.values.as_ref().map(|values| values.bind(py).clone())
    }

    fn __repr__(&self) -> String {
        format!(
            "Response(kind={:?}, status={:?}, command={:?})",
            self.kind, self.status, self.command
        )
    }
}

/// The verdict text of a `CheckResult`.
fn verdict_name(result: &CheckResult) -> &'static str {
    match result {
        CheckResult::Sat(_) => "sat",
        CheckResult::Unsat => "unsat",
        CheckResult::Unknown(_) => "unknown",
    }
}

/// Runs a multi-`check-sat` script and returns one response per output command.
///
/// This is the only non-doc-hidden front door in the Rust crate, and the one a
/// `axeyum_cli script.smt2` run reaches. An unimplemented command answers
/// `unsupported` -- never silently nothing.
///
/// # Errors
///
/// Raises `SmtLibParseError` for malformed text; an illegal-in-state command
/// is an `error` RESPONSE, not an exception.
#[cfg_attr(
    feature = "stub-gen",
    pyo3_stub_gen::derive::gen_stub_pyfunction(module = "axeyum._native.smt")
)]
#[pyfunction]
#[pyo3(signature = (script, *, timeout_ms = 10_000))]
fn session(py: Python<'_>, script: &str, timeout_ms: u64) -> PyResult<Vec<Response>> {
    let config = default_config(timeout_ms);
    let responses = py
        .detach(|| solve_smtlib_session(script, &config))
        .map_err(map_solver_error)?;
    responses
        .into_iter()
        .map(|response| {
            Ok(match response {
                SmtLibResponse::CheckSat(result) => Response {
                    kind: "check-sat",
                    text: None,
                    status: Some(verdict_name(&result)),
                    values: None,
                    command: None,
                    reason: match result {
                        CheckResult::Unknown(reason) => Some(reason),
                        _ => None,
                    },
                },
                SmtLibResponse::Model(text) => Response {
                    kind: "model",
                    text: Some(text),
                    status: None,
                    values: None,
                    command: None,
                    reason: None,
                },
                SmtLibResponse::Values(pairs) => Response {
                    kind: "values",
                    text: None,
                    status: None,
                    values: Some(PyList::new(py, pairs)?.unbind()),
                    command: None,
                    reason: None,
                },
                SmtLibResponse::UnsatCore(names) => Response {
                    kind: "unsat-core",
                    text: None,
                    status: None,
                    values: Some(PyList::new(py, names)?.unbind()),
                    command: None,
                    reason: None,
                },
                SmtLibResponse::Proof(text) => Response {
                    kind: "proof",
                    text: Some(text),
                    status: None,
                    values: None,
                    command: None,
                    reason: None,
                },
                SmtLibResponse::OptionValue { key, value } => Response {
                    kind: "option",
                    text: Some(value),
                    status: None,
                    values: Some(PyList::new(py, [key])?.unbind()),
                    command: Some("get-option".to_owned()),
                    reason: None,
                },
                SmtLibResponse::Echo(text) => Response {
                    kind: "echo",
                    text: Some(text),
                    status: None,
                    values: None,
                    command: None,
                    reason: None,
                },
                SmtLibResponse::Assertions(texts) => Response {
                    kind: "assertions",
                    text: None,
                    status: None,
                    values: Some(PyList::new(py, texts)?.unbind()),
                    command: None,
                    reason: None,
                },
                SmtLibResponse::Unsupported { command, detail } => Response {
                    kind: "unsupported",
                    text: Some(detail),
                    status: None,
                    values: None,
                    command: Some(command),
                    reason: None,
                },
                SmtLibResponse::Error { command, message } => Response {
                    kind: "error",
                    text: Some(message),
                    status: None,
                    values: None,
                    command: Some(command),
                    reason: None,
                },
                SmtLibResponse::Success => Response {
                    kind: "success",
                    text: None,
                    status: None,
                    values: None,
                    command: None,
                    reason: None,
                },
            })
        })
        .collect()
}

/// Runs a multi-`check-sat` script and returns just the verdicts, in order.
///
/// Delegates to the same session walk, so the two cannot disagree.
#[cfg_attr(
    feature = "stub-gen",
    pyo3_stub_gen::derive::gen_stub_pyfunction(module = "axeyum._native.smt")
)]
#[pyfunction]
#[pyo3(signature = (script, *, timeout_ms = 10_000))]
fn incremental(py: Python<'_>, script: &str, timeout_ms: u64) -> PyResult<Vec<&'static str>> {
    let config = default_config(timeout_ms);
    let results = py
        .detach(|| solve_smtlib_incremental(script, &config))
        .map_err(map_solver_error)?;
    Ok(results.iter().map(verdict_name).collect())
}

/// The values of the script's `(get-value ...)` terms under the model.
///
/// `None` when the script is not `sat`, or asks for no values. The values are
/// read from the **replay-checked** model through the ground evaluator.
#[cfg_attr(
    feature = "stub-gen",
    pyo3_stub_gen::derive::gen_stub_pyfunction(module = "axeyum._native.smt")
)]
#[pyfunction]
#[pyo3(signature = (script, *, timeout_ms = 10_000))]
fn get_value<'py>(
    py: Python<'py>,
    script: &str,
    timeout_ms: u64,
) -> PyResult<Option<Vec<Bound<'py, PyAny>>>> {
    let config = default_config(timeout_ms);
    let values = py
        .detach(|| solve_smtlib_get_value(script, &config))
        .map_err(map_solver_error)?;
    values
        .map(|values| {
            values
                .iter()
                .map(|value| value_to_py(py, value))
                .collect::<PyResult<Vec<_>>>()
        })
        .transpose()
}

/// The truth value of each `:named` Boolean assertion under the model.
///
/// `None` when the script is not `sat`.
#[cfg_attr(
    feature = "stub-gen",
    pyo3_stub_gen::derive::gen_stub_pyfunction(module = "axeyum._native.smt")
)]
#[pyfunction]
#[pyo3(signature = (script, *, timeout_ms = 10_000))]
fn get_assignment(
    py: Python<'_>,
    script: &str,
    timeout_ms: u64,
) -> PyResult<Option<Vec<(String, bool)>>> {
    let config = default_config(timeout_ms);
    py.detach(|| solve_smtlib_get_assignment(script, &config))
        .map_err(map_solver_error)
}

/// A deletion-minimized unsatisfiable core as `:named` labels.
///
/// Every returned name is genuinely needed. `None` when the script is not
/// `unsat`; a bounded-string `unsat` is gate-confirmed before a core is built.
#[cfg_attr(
    feature = "stub-gen",
    pyo3_stub_gen::derive::gen_stub_pyfunction(module = "axeyum._native.smt")
)]
#[pyfunction]
#[pyo3(signature = (script, *, timeout_ms = 10_000))]
fn unsat_core(py: Python<'_>, script: &str, timeout_ms: u64) -> PyResult<Option<Vec<String>>> {
    let config = default_config(timeout_ms);
    py.detach(|| solve_smtlib_unsat_core(script, &config))
        .map_err(map_solver_error)
}

/// The assertion-stack snapshots the script's `(get-assertions)` commands ask
/// for, one list of SMT-LIB texts per command, in script order.
///
/// Tier **R** — pure. The Rust function ignores the config and never solves;
/// the snapshot is taken at the exact command point, after honoring prior
/// `assert`/`push`/`pop`/`reset-assertions`. One-shot `check-sat-assuming`
/// assumptions are deliberately NOT in the stack, so a snapshot is the
/// assertion set and not the last query.
///
/// `None` means the script requested no snapshots — not that it has no
/// assertions.
#[cfg_attr(
    feature = "stub-gen",
    pyo3_stub_gen::derive::gen_stub_pyfunction(module = "axeyum._native.smt")
)]
#[pyfunction]
#[pyo3(signature = (script,))]
fn get_assertions(py: Python<'_>, script: &str) -> PyResult<Option<Vec<Vec<String>>>> {
    // The Rust signature takes a config and ignores it (`_config`), so this
    // binding offers no budget: a timeout that cannot bite is worse than none.
    let config = SolverConfig::new();
    py.detach(|| solve_smtlib_get_assertions(script, &config))
        .map_err(map_solver_error)
}

/// The `(get-info ...)` answers, as `(key, value)` pairs in script order.
///
/// Tier **R/P**. Pure for every key EXCEPT `:reason-unknown`, which solves the
/// single active query — so this one takes a budget. An unrecognized key comes
/// back as `"unsupported"` rather than being dropped: a missing pair and an
/// unsupported one are different answers.
///
/// `:reason-unknown` is the empty SMT-LIB string literal `""` when the query
/// was decided; the classified reason is returned only for an actual
/// `unknown`. `None` when the script asks for no info.
#[cfg_attr(
    feature = "stub-gen",
    pyo3_stub_gen::derive::gen_stub_pyfunction(module = "axeyum._native.smt")
)]
#[pyfunction]
#[pyo3(signature = (script, *, timeout_ms = 10_000))]
fn get_info(
    py: Python<'_>,
    script: &str,
    timeout_ms: u64,
) -> PyResult<Option<Vec<(String, String)>>> {
    let config = default_config(timeout_ms);
    py.detach(|| solve_smtlib_get_info(script, &config))
        .map_err(map_solver_error)
}

/// The `(get-option ...)` answers, as `(key, value)` pairs in script order.
///
/// Tier **R** — pure; nothing is solved. A key the script set is echoed
/// verbatim, an unset standard key gets its SMT-LIB default, and anything else
/// is `"unsupported"`. This is the option state a driver would observe, which
/// is not the same as "the solver honors it".
///
/// `None` when the script asks for no options.
#[cfg_attr(
    feature = "stub-gen",
    pyo3_stub_gen::derive::gen_stub_pyfunction(module = "axeyum._native.smt")
)]
#[pyfunction]
#[pyo3(signature = (script,))]
fn get_option(py: Python<'_>, script: &str) -> PyResult<Option<Vec<(String, String)>>> {
    // `_config` upstream: no budget is offered, because none would apply.
    let config = SolverConfig::new();
    py.detach(|| solve_smtlib_get_option(script, &config))
        .map_err(map_solver_error)
}

/// A textual Alethe proof of an `unsat`, or `None`.
///
/// `None` means **no emitter covers this refutation**, not that the script is
/// satisfiable. Three fragments also pass external Carcara; the `QF_LIA` one
/// is internal-only, so it is tried last.
#[cfg_attr(
    feature = "stub-gen",
    pyo3_stub_gen::derive::gen_stub_pyfunction(module = "axeyum._native.smt")
)]
#[pyfunction]
#[pyo3(signature = (script, *, timeout_ms = 10_000))]
fn get_proof(py: Python<'_>, script: &str, timeout_ms: u64) -> PyResult<Option<String>> {
    let config = default_config(timeout_ms);
    py.detach(|| solve_smtlib_get_proof(script, &config))
        .map_err(map_solver_error)
}

/// A parsed SMT-LIB script, together with the arena it owns.
///
/// `parse_script` creates and gives away a `TermArena`, so a `Script` IS the
/// arena for its terms; the handles it hands out carry its own epoch and are
/// not interchangeable with an [`Arena`](axeyum.ir.Arena)'s.
#[cfg_attr(
    feature = "stub-gen",
    pyo3_stub_gen::derive::gen_stub_pyclass(module = "axeyum._native.smt")
)]
#[pyclass(module = "axeyum", name = "Script")]
pub struct PyScript {
    script: Script,
    epoch: u64,
}

#[cfg_attr(feature = "stub-gen", pyo3_stub_gen::derive::gen_stub_pymethods)]
#[pymethods]
impl PyScript {
    /// The script's `(set-logic ...)`, when it declared one.
    #[getter]
    fn logic(&self) -> Option<&str> {
        self.script.logic.as_deref()
    }

    /// The script's `(set-info :status ...)` — benchmark ground truth, echoed
    /// for cross-checking and never consulted while solving.
    #[getter]
    fn expected_status(&self) -> Option<&str> {
        self.script.status.as_deref()
    }

    /// Number of `check-sat` commands.
    #[getter]
    fn check_sats(&self) -> u32 {
        self.script.check_sats
    }

    /// Whether the script used the bounded string/sequence encoding.
    ///
    /// When `True`, an `unsat` of the LOWERED query is only `unsat` within the
    /// encoding bound until the string gate confirms it.
    #[getter]
    fn uses_bounded_strings(&self) -> bool {
        self.script.uses_bounded_strings
    }

    /// The ordered `assert`/`push`/`pop`/`check-sat` sequence, as tagged dicts.
    #[getter]
    fn commands<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyList>> {
        let list = PyList::empty(py);
        for command in &self.script.commands {
            let entry = PyDict::new(py);
            match command {
                ScriptCommand::Assert(term) => {
                    entry.set_item("kind", "assert")?;
                    entry.set_item("term", ScriptTerm::new(self.epoch, *term))?;
                }
                ScriptCommand::Push(n) => {
                    entry.set_item("kind", "push")?;
                    entry.set_item("levels", n)?;
                }
                ScriptCommand::Pop(n) => {
                    entry.set_item("kind", "pop")?;
                    entry.set_item("levels", n)?;
                }
                ScriptCommand::CheckSat => entry.set_item("kind", "check-sat")?,
                ScriptCommand::CheckSatAssuming(terms) => {
                    entry.set_item("kind", "check-sat-assuming")?;
                    entry.set_item(
                        "terms",
                        terms
                            .iter()
                            .map(|&term| ScriptTerm::new(self.epoch, term))
                            .collect::<Vec<_>>(),
                    )?;
                }
                ScriptCommand::ResetAssertions => entry.set_item("kind", "reset-assertions")?,
                ScriptCommand::GetAssertions => entry.set_item("kind", "get-assertions")?,
                ScriptCommand::SetLogic(logic) => {
                    entry.set_item("kind", "set-logic")?;
                    entry.set_item("logic", logic)?;
                }
                ScriptCommand::SetOption { key, value } => {
                    entry.set_item("kind", "set-option")?;
                    entry.set_item("key", key)?;
                    entry.set_item("value", value)?;
                }
                ScriptCommand::GetModel => entry.set_item("kind", "get-model")?,
                ScriptCommand::GetValue(pairs) => {
                    entry.set_item("kind", "get-value")?;
                    entry.set_item(
                        "terms",
                        pairs
                            .iter()
                            .map(|(text, term)| (text.as_str(), ScriptTerm::new(self.epoch, *term)))
                            .collect::<Vec<_>>(),
                    )?;
                }
                ScriptCommand::GetUnsatCore => entry.set_item("kind", "get-unsat-core")?,
                ScriptCommand::GetProof => entry.set_item("kind", "get-proof")?,
                ScriptCommand::Echo(text) => {
                    entry.set_item("kind", "echo")?;
                    entry.set_item("text", text)?;
                }
                ScriptCommand::GetOption(key) => {
                    entry.set_item("kind", "get-option")?;
                    entry.set_item("key", key)?;
                }
                ScriptCommand::UnansweredOutput(text) => {
                    entry.set_item("kind", "unanswered-output")?;
                    entry.set_item("text", text)?;
                }
            }
            list.append(entry)?;
        }
        Ok(list)
    }

    /// The flat assertion list a solver may soundly decide, or `None`.
    ///
    /// This binds `solvable_flat_view`, **not** `checked_flat_view`. `None` is
    /// returned for a word-first-fallback parse, whose `assertions` are empty
    /// because only the source-level side channels were populated: solving that
    /// empty view would be a vacuous `sat`, which is a shipped P0. The
    /// `checked_` sibling `debug_assert!`s instead of answering `None`, so it
    /// panics in debug and is silently wrong in release; it is deliberately
    /// not bound.
    fn flat_view(&self) -> Option<Vec<ScriptTerm>> {
        self.script.solvable_flat_view().map(|terms| {
            terms
                .iter()
                .map(|&t| ScriptTerm::new(self.epoch, t))
                .collect()
        })
    }

    /// The original bounded-parse error, when the script came through the
    /// word-first fallback (which is exactly when `flat_view()` is `None`).
    #[getter]
    fn word_only_fallback(&self) -> Option<&str> {
        self.script.word_only_fallback.as_deref()
    }

    /// Renders one of this script's terms as SMT-LIB-flavoured text.
    fn render(&self, term: ScriptTerm) -> PyResult<String> {
        let id = term.resolve(self.epoch)?;
        Ok(axeyum_ir::render(&self.script.arena, id))
    }

    /// The declared model constants, in declaration order.
    #[getter]
    fn model_symbols(&self) -> Vec<String> {
        self.script
            .model_symbols
            .iter()
            .map(|&symbol| self.script.arena.symbol(symbol).0.to_owned())
            .collect()
    }

    fn __repr__(&self) -> String {
        format!(
            "Script(logic={}, commands={}, check_sats={})",
            optional_repr(self.script.logic.as_deref()),
            self.script.commands.len(),
            self.script.check_sats
        )
    }
}

/// Parses an SMT-LIB 2 script without solving it.
///
/// `timeout_ms` bounds INGEST. A deadline or resource miss is an `unknown`
/// about the budget, not a statement about the script, so it raises
/// `BudgetExceeded` rather than `SmtLibParseError`.
///
/// # Errors
///
/// Raises `SmtLibParseError` for malformed or out-of-fragment text, and
/// `BudgetExceeded` when ingest ran out of budget.
#[cfg_attr(
    feature = "stub-gen",
    pyo3_stub_gen::derive::gen_stub_pyfunction(module = "axeyum._native.smt")
)]
#[pyfunction]
#[pyo3(signature = (script, *, timeout_ms = None))]
fn parse(py: Python<'_>, script: &str, timeout_ms: Option<u64>) -> PyResult<PyScript> {
    let deadline =
        timeout_ms.and_then(|ms| std::time::Instant::now().checked_add(Duration::from_millis(ms)));
    let parsed = py
        .detach(|| parse_script_within(script, deadline))
        .map_err(|error| match error {
            SmtError::DeadlineExceeded(what) | SmtError::ResourceLimit(what) => {
                BudgetExceeded::new_err(format!(
                    "ingest budget exhausted ({what}); this says nothing about the script"
                ))
            }
            other => SmtLibParseError::new_err(other.to_string()),
        })?;
    Ok(PyScript {
        script: parsed,
        epoch: next_script_epoch(),
    })
}

/// Writes `assertions` from an [`Arena`](axeyum.ir.Arena) as an SMT-LIB script.
///
/// Sharing-preserving: nodes with fan-in above one are hoisted to 0-ary
/// `define-fun`s, so the output is linear in the DAG rather than in the tree.
///
/// # Errors
///
/// Raises `EpochError` when an assertion belongs to another arena. The Rust
/// writer PANICS on a foreign term, which is why this is checked here. Raises
/// `BudgetExceeded` for a term too deep for the writer's per-node recursion,
/// which would ABORT the process rather than raise.
#[cfg_attr(
    feature = "stub-gen",
    pyo3_stub_gen::derive::gen_stub_pyfunction(module = "axeyum._native.smt")
)]
#[pyfunction]
fn write_script(
    arena: PyRef<'_, crate::ir::arena::Arena>,
    assertions: Vec<crate::ir::types::Term>,
) -> PyResult<String> {
    let ids = arena.resolve_terms(&assertions)?;
    crate::ir::arena::check_recursion_depth(&arena.arena, &ids, "write_script")?;
    Ok(axeyum_smtlib::write_script(&arena.arena, &ids))
}

/// Builds the `smt` submodule.
///
/// # Errors
///
/// Propagates any Python error raised while creating or populating the module.
pub(crate) fn register<'py>(parent: &Bound<'py, PyModule>) -> PyResult<Bound<'py, PyModule>> {
    let py = parent.py();
    // The FULL dotted name, so `repr(axeyum.smt)` and every traceback name the
    // module the way an import statement spells it. The parent attribute is set
    // explicitly for the same reason -- `add_submodule` would use the full name
    // as the attribute name.
    let module = PyModule::new(py, "axeyum._native.smt")?;
    module.add(
        "__doc__",
        "tier P + C -- decide an SMT-LIB 2 script through the text front door, and \
         replay the model yourself.",
    )?;
    module.add_class::<Outcome>()?;
    module.add_class::<Response>()?;
    module.add_class::<PyScript>()?;
    module.add_class::<ScriptTerm>()?;
    module.add_class::<Witness>()?;
    module.add_function(wrap_pyfunction!(solve, &module)?)?;
    module.add_function(wrap_pyfunction!(least_witness, &module)?)?;
    module.add_function(wrap_pyfunction!(session, &module)?)?;
    module.add_function(wrap_pyfunction!(incremental, &module)?)?;
    module.add_function(wrap_pyfunction!(get_value, &module)?)?;
    module.add_function(wrap_pyfunction!(get_assignment, &module)?)?;
    module.add_function(wrap_pyfunction!(unsat_core, &module)?)?;
    module.add_function(wrap_pyfunction!(get_proof, &module)?)?;
    module.add_function(wrap_pyfunction!(get_assertions, &module)?)?;
    module.add_function(wrap_pyfunction!(get_info, &module)?)?;
    module.add_function(wrap_pyfunction!(get_option, &module)?)?;
    module.add_function(wrap_pyfunction!(parse, &module)?)?;
    module.add_function(wrap_pyfunction!(write_script, &module)?)?;
    parent.add("smt", &module)?;
    Ok(module)
}

#[cfg(test)]
mod tests {
    use super::{
        contains_quantifier, finish, next_script_epoch, script_config, solve_smtlib_with_model,
    };
    use axeyum_ir::{Sort, TermArena, Value};
    use axeyum_smtlib::parse_script;
    use axeyum_solver::CheckResult;

    /// A quantified assertion is detected; an equally deep ground one is not.
    #[test]
    fn contains_quantifier_finds_a_binder_and_only_a_binder() {
        let mut arena = TermArena::new();
        let symbol = arena.declare("p", Sort::Bool).expect("declare p");
        let p = arena.var(symbol);
        let ground = arena.and(p, p).expect("and");
        assert!(!contains_quantifier(&arena, ground));

        let quantified = arena.forall(symbol, ground).expect("forall");
        assert!(contains_quantifier(&arena, quantified));

        // Nested below another node, so the walk -- not just the root check --
        // is what is under test.
        let nested = arena.and(ground, quantified).expect("and");
        assert!(contains_quantifier(&arena, nested));
    }

    #[test]
    fn checked_mismatch_stays_visible_without_replacing_the_witness() {
        let query = r#"(set-logic QF_S)(declare-const x String)(assert (= x "J"))(check-sat)"#;
        let config = script_config(10_000, None, None, None, None, None, false, true);
        let mut solved = solve_smtlib_with_model(query, &config).unwrap();
        assert!(solved.model.is_none());
        let word = solved.script.arena.find_internal_symbol("!weq!x").unwrap();
        let CheckResult::Sat(model) = &mut solved.outcome.result else {
            panic!("expected sat")
        };
        model.set(word, Value::Seq(Vec::new()));
        let finished = finish(solved);
        assert_eq!(
            finished.named,
            vec![("x".to_owned(), Value::Seq(Vec::new()))]
        );
        assert!(!finished.replay.unwrap().check().unwrap());
    }

    /// Script epochs strictly increase, so two scripts never share one.
    ///
    /// A repeated epoch would make one script's `ScriptTerm` resolve against
    /// another script's arena -- an index into the wrong table, which is a
    /// wrong term rather than an error.
    #[test]
    fn script_epochs_are_monotone() {
        let first = next_script_epoch();
        let second = next_script_epoch();
        let third = next_script_epoch();
        assert!(first < second && second < third, "{first} {second} {third}");
        // Disjoint from the `ir::Arena` range, which starts at 1.
        assert!(
            first >= 1 << 32,
            "script epochs must not collide with arenas"
        );
    }

    /// A word-only fallback parse yields NO replay state.
    ///
    /// The fallback builds no flat assertions, so `check_model` over its
    /// assertion stack returns `true` having checked nothing. Before the guard
    /// against empty flat assertion lists, this script came back `sat` with an empty model
    /// and `replay() == True` -- a certification of nothing.
    #[test]
    fn a_word_only_fallback_parse_has_no_replay_state() {
        let script =
            "(set-logic QF_S)(declare-fun s () String)(assert (= s \"\\u{100}\"))(check-sat)";
        let parsed = parse_script(script).expect("the fallback parse succeeds");
        assert!(
            parsed.word_only_fallback.is_some(),
            "this fixture no longer exercises the fallback"
        );
        assert!(
            parsed.assertions.is_empty(),
            "the fallback parse must have no flat assertions -- that is the hazard"
        );

        let config = script_config(10_000, None, None, None, None, None, false, true);
        let finished = finish(solve_smtlib_with_model(script, &config).unwrap());
        assert!(finished.replay.is_none());
        let error = finished.replay_unavailable.unwrap();
        assert!(error.contains("word-only"), "unexpected reason: {error}");
    }
}
