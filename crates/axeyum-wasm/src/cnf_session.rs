//! Warm native SAT sessions with lifted models and source-bound cold DRAT receipts.
use crate::cnf::checked_unsat;
use crate::cnf_budget::ProofBuffer;
#[cfg(test)]
use axeyum_cnf::DratSink;
use axeyum_cnf::{
    CnfAssignment, CnfClause, CnfFormula, CnfLit, CnfVar, DerivedClauseLimit, DerivedClauseLimits,
    IncrementalSolveOutcome, NativeIncrementalCdcl, StreamingProofOutcome,
    clause_storage_addressable, solve_with_drat_proof_counted, variable_storage_addressable,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::BTreeSet;
use wasm_bindgen::prelude::*;

#[derive(Debug, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
struct Limits {
    max_request_bytes: u32,
    max_response_bytes: u32,
    max_operations: u32,
    max_user_variables: u32,
    max_native_variables: u32,
    max_clauses: u32,
    max_literals: u32,
    max_clause_literals: u32,
    max_assumptions: u32,
    max_scopes: u32,
    max_conflicts: u32,
    max_total_conflicts: u32,
    max_derived_clauses: u32,
    max_derived_literals: u32,
    max_proof_steps: u32,
    max_proof_literals: u32,
    max_proof_bytes: u32,
    max_formula_bytes: u32,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            max_request_bytes: 16 * 1024 * 1024,
            max_response_bytes: 16 * 1024 * 1024,
            max_operations: 1024,
            max_user_variables: 100000,
            max_native_variables: 101024,
            max_clauses: 200000,
            max_literals: 2000000,
            max_clause_literals: 100000,
            max_assumptions: 100000,
            max_scopes: 1024,
            max_conflicts: 100000,
            max_total_conflicts: 200000,
            max_derived_clauses: 100000,
            max_derived_literals: 2000000,
            max_proof_steps: 1000000,
            max_proof_literals: 2000000,
            max_proof_bytes: 4 * 1024 * 1024,
            max_formula_bytes: 2 * 1024 * 1024,
        }
    }
}
#[derive(Debug, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
enum Operation {
    Reserve {
        variables: u32,
    },
    AddClause {
        literals: Vec<i64>,
    },
    Push {},
    Pop {
        #[serde(default = "one")]
        count: u32,
    },
    Solve {
        #[serde(default)]
        assumptions: Vec<i64>,
        max_conflicts: Option<u32>,
    },
    SetPhase {
        polarity: Option<bool>,
    },
    SetKeepTrail {
        enabled: bool,
    },
    Inspect {},
}
fn one() -> u32 {
    1
}
#[derive(Debug, Clone, Copy)]
enum Role {
    User(usize),
    Scope(usize),
}
struct Clause {
    scope: Option<usize>,
    user: Vec<CnfLit>,
    native: Vec<CnfLit>,
}
#[derive(Debug)]
struct Fault {
    unknown: bool,
    reason: &'static str,
}
type Reply<T> = Result<T, Fault>;
fn unknown(reason: &'static str) -> Fault {
    Fault {
        unknown: true,
        reason,
    }
}
fn invalid(reason: &'static str) -> Fault {
    Fault {
        unknown: false,
        reason,
    }
}
fn checked_add(a: usize, b: usize) -> Reply<usize> {
    a.checked_add(b)
        .ok_or_else(|| unknown("address_space_limit"))
}
fn error(e: impl ToString) -> Fault {
    let _ = e;
    invalid("native_session_error")
}
fn literal(n: i64) -> Reply<CnfLit> {
    let index = n.unsigned_abs();
    if index == 0 || index > u64::from(u32::MAX) {
        return Err(invalid("invalid_literal"));
    }
    let var = CnfVar::new((index - 1) as usize).map_err(error)?;
    let lit = CnfLit::positive(var);
    Ok(if n < 0 { lit.negated() } else { lit })
}
fn literals(ns: Vec<i64>) -> Reply<Vec<CnfLit>> {
    ns.into_iter().map(literal).collect()
}
fn signed(ls: &[CnfLit]) -> Vec<i64> {
    ls.iter().map(|l| l.dimacs()).collect()
}
fn formula(variables: usize, clauses: impl IntoIterator<Item = Vec<CnfLit>>) -> Reply<CnfFormula> {
    let mut f = CnfFormula::new(variables);
    for lits in clauses {
        f.add_clause(CnfClause::new(lits)).map_err(error)?;
    }
    Ok(f)
}
fn bounded(used: usize, cap: u32, reason: &'static str) -> Reply<()> {
    if used > cap as usize {
        Err(unknown(reason))
    } else {
        Ok(())
    }
}
fn derivation_reason(limit: DerivedClauseLimit) -> &'static str {
    match limit {
        DerivedClauseLimit::Clauses => "derived_clause_limit",
        DerivedClauseLimit::Literals => "derived_literal_limit",
        DerivedClauseLimit::AddressSpace => "clause_storage_address_space_limit",
    }
}
fn record_addressable(count: usize) -> Reply<()> {
    if count > isize::MAX as usize / (2 * std::mem::size_of::<Clause>()) {
        return Err(unknown("clause_record_address_space_limit"));
    }
    Ok(())
}
/// One owned warm solver. JSON requests and replies keep its native state private.
#[wasm_bindgen]
pub struct CnfSession {
    solver: NativeIncrementalCdcl,
    limits: Limits,
    users: Vec<CnfVar>,
    roles: Vec<Role>,
    scopes: Vec<CnfVar>,
    active: Vec<usize>,
    clauses: Vec<Clause>,
    literal_count: usize,
    operations: usize,
    conflicts: u64,
}
#[wasm_bindgen]
impl CnfSession {
    #[wasm_bindgen(constructor)]
    pub fn new(profile: &str) -> Result<CnfSession, String> {
        if profile.len() > 16 * 1024 * 1024 {
            return Err("profile_byte_limit".into());
        }
        let limits: Limits = serde_json::from_str(profile).map_err(|e| e.to_string())?;
        if u64::from(limits.max_total_conflicts) > (usize::MAX as u64) / 2 {
            return Err("conflict counter limit exceeds target capacity".into());
        }
        Ok(Self {
            solver: NativeIncrementalCdcl::with_derivation_limits(DerivedClauseLimits {
                max_clauses: u64::from(limits.max_derived_clauses),
                max_literals: u64::from(limits.max_derived_literals),
            }),
            limits,
            users: Vec::new(),
            roles: Vec::new(),
            scopes: Vec::new(),
            active: Vec::new(),
            clauses: Vec::new(),
            literal_count: 0,
            operations: 0,
            conflicts: 0,
        })
    }
    pub fn execute_json(&mut self, request: &str) -> String {
        let result = if request.len() > 16 * 1024 * 1024
            || request.len() > self.limits.max_request_bytes as usize
        {
            Err(unknown("request_byte_limit"))
        } else {
            serde_json::from_str::<Operation>(request)
                .map_err(|_| invalid("invalid_operation"))
                .and_then(|op| self.execute(op))
        };
        let mut value = result.unwrap_or_else(
            |f| json!({"status":if f.unknown{"unknown"}else{"error"},"reason":f.reason}),
        );
        value["schema"] = json!("axeyum.cnf-session.v1");
        value["effective_limits"] = json!(self.limits);
        value["session"] = self.stats();
        let text = value.to_string();
        if text.len() > self.limits.max_response_bytes as usize {
            json!({"status":"unknown","reason":"response_byte_limit","schema":"axeyum.cnf-session.v1"}).to_string()
        } else {
            text
        }
    }
}
impl CnfSession {
    fn stats(&self) -> Value {
        let usage=self.solver.derived_clause_usage().map(|u| json!({"clauses":u.clauses.to_string(),"literals":u.literals.to_string(),"last_limit":u.last_limit.map(derivation_reason)}));
        let (stored_clauses, stored_literals) = self.solver.clause_storage_counts();
        json!({"derivation":usage,"stored_clauses":stored_clauses,"stored_literals":stored_literals,"user_variables":self.users.len(),"native_variables":self.roles.len(),"clauses":self.clauses.len(),"literals":self.literal_count,"operations":self.operations,"scopes_created":self.scopes.len(),"active_scopes":self.active.iter().map(|n|n+1).collect::<Vec<_>>(),"learned_clauses":self.solver.learned_clause_count(),"warm_total_conflicts":self.solver.total_conflicts().to_string(),"total_search_conflicts":self.conflicts.to_string(),"solve_count":self.solver.solve_count(),"keep_trail":self.solver.keep_trail(),"retained_trail":self.solver.retained_trail_len(),"reused_trail":self.solver.last_solve_reused_trail_len()})
    }
    fn native_capacity(&self, count: usize) -> Reply<()> {
        bounded(
            count,
            self.limits.max_native_variables,
            "native_variable_limit",
        )?;
        if !variable_storage_addressable(count as u64) {
            return Err(unknown("address_space_limit"));
        }
        Ok(())
    }
    fn admit_users(&self, count: usize) -> Reply<()> {
        bounded(count, self.limits.max_user_variables, "user_variable_limit")?;
        self.native_capacity(checked_add(
            self.roles.len(),
            count.saturating_sub(self.users.len()),
        )?)
    }
    fn grow_users(&mut self, count: usize) -> Reply<()> {
        self.admit_users(count)?;
        while self.users.len() < count {
            let v = CnfVar::new(self.roles.len()).map_err(error)?;
            self.roles.push(Role::User(self.users.len()));
            self.users.push(v);
        }
        self.solver.reserve(self.roles.len());
        Ok(())
    }
    fn map(&self, lit: CnfLit) -> CnfLit {
        let p = CnfLit::positive(self.users[lit.var().index()]);
        if lit.is_negated() { p.negated() } else { p }
    }
    fn user_need(&self, lits: &[CnfLit]) -> usize {
        lits.iter()
            .map(|l| l.var().index() + 1)
            .max()
            .unwrap_or(0)
            .max(self.users.len())
    }
    fn active_formula(&self, assumptions: &[CnfLit]) -> Reply<CnfFormula> {
        let active: BTreeSet<usize> = self.active.iter().copied().collect();
        formula(
            self.users.len(),
            self.clauses
                .iter()
                .filter(|c| c.scope.is_none_or(|s| active.contains(&s)))
                .map(|c| c.user.clone())
                .chain(assumptions.iter().map(|l| vec![*l])),
        )
    }
    fn native_assumptions(&self, user: &[CnfLit]) -> Vec<CnfLit> {
        let active: BTreeSet<usize> = self.active.iter().copied().collect();
        self.scopes
            .iter()
            .enumerate()
            .map(|(i, v)| {
                let l = CnfLit::positive(*v);
                if active.contains(&i) { l } else { l.negated() }
            })
            .chain(user.iter().map(|l| self.map(*l)))
            .collect()
    }
    fn source(&self, f: &CnfFormula) -> Reply<String> {
        // Admit the exact text length before allocating the exported source.
        fn digits(n: u64) -> usize {
            if n == 0 { 1 } else { n.ilog10() as usize + 1 }
        }
        let mut size = 8usize;
        size = checked_add(size, digits(f.variable_count() as u64))?;
        size = checked_add(size, digits(f.clauses().len() as u64))?;
        for c in f.clauses() {
            size = checked_add(size, 2)?;
            for l in c.lits() {
                size = checked_add(
                    size,
                    digits(u64::from(l.var().dimacs())) + 1 + usize::from(l.is_negated()),
                )?;
            }
        }
        bounded(size, self.limits.max_formula_bytes, "formula_byte_limit")?;
        if size > isize::MAX as usize {
            return Err(unknown("address_space_limit"));
        }
        use std::fmt::Write;
        let mut text = String::with_capacity(size);
        writeln!(text, "p cnf {} {}", f.variable_count(), f.clauses().len()).unwrap();
        for c in f.clauses() {
            for l in c.lits() {
                write!(text, "{} ", l.dimacs()).unwrap();
            }
            text.push_str("0\n");
        }
        debug_assert_eq!(text.len(), size);
        Ok(text)
    }
    fn model(
        &self,
        a: &CnfAssignment,
        native_assumptions: &[CnfLit],
        query: &CnfFormula,
    ) -> Reply<Vec<bool>> {
        if a.len() != self.roles.len() {
            return Err(invalid("native_model_length"));
        }
        let native = formula(
            self.roles.len(),
            self.clauses
                .iter()
                .map(|c| c.native.clone())
                .chain(native_assumptions.iter().map(|l| vec![*l])),
        )?;
        if !a.satisfies(&native).map_err(error)? {
            return Err(invalid("native_model_rejected"));
        }
        let lifted: Vec<bool> = self.users.iter().map(|v| a.values()[v.index()]).collect();
        if !query.evaluate(&lifted).map_err(error)? {
            return Err(invalid("lifted_model_rejected"));
        }
        Ok(lifted)
    }
    fn certify(
        &mut self,
        core: &[CnfLit],
        all: &[CnfLit],
        native_all: &[CnfLit],
        max_conflicts: u32,
        query_text: String,
    ) -> Reply<Value> {
        let passed: BTreeSet<CnfLit> = native_all.iter().copied().collect();
        if !core.iter().all(|l| passed.contains(l)) {
            return Err(invalid("failed_core_outside_assumptions"));
        }
        let mut user_core = Vec::new();
        let mut search_core = Vec::new();
        for l in core {
            match self.roles[l.var().index()] {
                Role::User(index) => {
                    let p = CnfLit::positive(CnfVar::new(index).map_err(error)?);
                    let p = if l.is_negated() { p.negated() } else { p };
                    user_core.push(p);
                    search_core.push(json!({"kind":"user","literal":p.dimacs()}));
                }
                Role::Scope(index) => search_core
                    .push(json!({"kind":"scope","scope":index+1,"active":!l.is_negated()})),
            }
        }
        let requested: BTreeSet<CnfLit> = all.iter().copied().collect();
        if !user_core.iter().all(|l| requested.contains(l)) {
            return Err(invalid("user_core_outside_assumptions"));
        }
        let f = self.active_formula(&user_core)?;
        let source = self.source(&f)?;
        let remaining = u64::from(self.limits.max_total_conflicts).saturating_sub(self.conflicts);
        let budget = u64::from(max_conflicts).min(remaining) as usize;
        let mut sink = ProofBuffer::new(
            &f,
            self.limits.max_proof_steps,
            self.limits.max_proof_literals,
            self.limits.max_proof_bytes,
        )
        .map_err(unknown)?;
        let (outcome, counters) = solve_with_drat_proof_counted(&f, None, budget, &mut sink);
        self.conflicts = self
            .conflicts
            .checked_add(counters.conflicts)
            .ok_or_else(|| unknown("total_conflict_limit"))?;
        let mut result = match outcome {
            StreamingProofOutcome::Unsat => {
                checked_unsat(&f, sink.steps(), self.limits.max_proof_steps).map_err(error)?
            }
            StreamingProofOutcome::Sat(_) => {
                return Err(invalid("warm_unsat_core_disagrees_with_source"));
            }
            StreamingProofOutcome::ResourceOut => return Err(unknown("proof_conflict_limit")),
            StreamingProofOutcome::Interrupted => return Err(unknown("proof_interrupted")),
            StreamingProofOutcome::SinkFailed(_) => return Err(unknown("proof_recording_limit")),
        };
        result["formula_sha256"] = json!(crate::byte_digest(source.as_bytes()));
        result["formula"] = json!(source);
        result["query_formula_sha256"] = json!(crate::byte_digest(query_text.as_bytes()));
        result["query_formula"] = json!(query_text);
        result["failed_assumptions"] = json!(signed(&user_core));
        result["assumptions"] = json!(signed(all));
        result["search_core"] = json!(search_core);
        result["proof_search_conflicts"] = json!(counters.conflicts.to_string());
        result["claim_scope"] =
            json!("active user clauses plus checked failed-assumption subset; no minimality claim");
        Ok(result)
    }
    fn solve(&mut self, raw: Vec<i64>, override_conflicts: Option<u32>) -> Reply<Value> {
        bounded(raw.len(), self.limits.max_assumptions, "assumption_limit")?;
        let user = literals(raw)?;
        let needed = self.user_need(&user);
        self.grow_users(needed)?;
        let query = self.active_formula(&user)?;
        let source = self.source(&query)?;
        let assumptions = self.native_assumptions(&user);
        let remaining = u64::from(self.limits.max_total_conflicts).saturating_sub(self.conflicts);
        if remaining == 0 {
            return Err(unknown("total_conflict_limit"));
        }
        let max = override_conflicts
            .unwrap_or(self.limits.max_conflicts)
            .min(self.limits.max_conflicts);
        let budget = u64::from(max).min(remaining) as usize;
        let outcome = self.solver.solve(&assumptions, None, budget);
        self.conflicts = self
            .conflicts
            .checked_add(self.solver.last_solve_conflicts() as u64)
            .ok_or_else(|| unknown("total_conflict_limit"))?;
        match outcome {
            IncrementalSolveOutcome::Sat(a) => {
                let values = self.model(&a, &assumptions, &query)?;
                Ok(
                    json!({"status":"sat","assurance":"lifted_model_rechecked","assignment":values,"formula":source,"formula_sha256":crate::byte_digest(source.as_bytes()),"assumptions":signed(&user)}),
                )
            }
            IncrementalSolveOutcome::Unsat => self.certify(&[], &user, &assumptions, max, source),
            IncrementalSolveOutcome::UnsatUnderAssumptions(core) => {
                self.certify(&core, &user, &assumptions, max, source)
            }
            IncrementalSolveOutcome::ResourceOut => Err(unknown("conflict_limit")),
            IncrementalSolveOutcome::Interrupted => Err(unknown("interrupted")),
            IncrementalSolveOutcome::SinkFailed(_) => Err(unknown(
                self.solver
                    .derived_clause_usage()
                    .and_then(|u| u.last_limit)
                    .map_or("warm_sink_failed", derivation_reason),
            )),
        }
    }
    fn execute(&mut self, op: Operation) -> Reply<Value> {
        if let Operation::Inspect {} = op {
            return Ok(
                json!({"status":"ok","user_to_native":self.users.iter().map(|v|v.dimacs()).collect::<Vec<_>>(),"scope_selectors":self.scopes.iter().map(|v|v.dimacs()).collect::<Vec<_>>()}),
            );
        }
        if self.operations >= self.limits.max_operations as usize {
            return Err(unknown("operation_limit"));
        }
        self.operations += 1;
        match op {
            Operation::Reserve { variables } => {
                self.grow_users(variables as usize)?;
                Ok(json!({"status":"ok"}))
            }
            Operation::AddClause { literals: raw } => {
                bounded(
                    raw.len(),
                    self.limits.max_clause_literals,
                    "clause_literal_limit",
                )?;
                bounded(
                    checked_add(self.clauses.len(), 1)?,
                    self.limits.max_clauses,
                    "clause_limit",
                )?;
                let total = checked_add(self.literal_count, raw.len())?;
                bounded(total, self.limits.max_literals, "literal_limit")?;
                let user = literals(raw)?;
                let scope = self.active.last().copied();
                record_addressable(checked_add(self.clauses.len(), 1)?)?;
                let (stored_clauses, stored_literals) = self.solver.clause_storage_counts();
                let next_clauses = (stored_clauses as u64).checked_add(1);
                let next_literals = (stored_literals as u64)
                    .checked_add(user.len() as u64)
                    .and_then(|n| n.checked_add(u64::from(scope.is_some())));
                if !next_clauses
                    .zip(next_literals)
                    .is_some_and(|(c, l)| clause_storage_addressable(c, l))
                {
                    return Err(unknown("clause_storage_address_space_limit"));
                }
                self.grow_users(self.user_need(&user))?;
                let mut native: Vec<CnfLit> = user.iter().map(|l| self.map(*l)).collect();
                if let Some(index) = scope {
                    native.push(CnfLit::positive(self.scopes[index]).negated());
                }
                self.solver.add_clause(&native);
                self.clauses.push(Clause {
                    scope,
                    user,
                    native,
                });
                self.literal_count = total;
                Ok(json!({"status":"ok"}))
            }
            Operation::Push {} => {
                bounded(
                    checked_add(self.scopes.len(), 1)?,
                    self.limits.max_scopes,
                    "scope_limit",
                )?;
                self.native_capacity(checked_add(self.roles.len(), 1)?)?;
                let var = CnfVar::new(self.roles.len()).map_err(error)?;
                let index = self.scopes.len();
                self.roles.push(Role::Scope(index));
                self.scopes.push(var);
                self.active.push(index);
                self.solver.reserve(self.roles.len());
                Ok(json!({"status":"ok","scope":index+1}))
            }
            Operation::Pop { count } => {
                if count as usize > self.active.len() {
                    return Err(invalid("scope_underflow"));
                }
                self.active.truncate(self.active.len() - count as usize);
                Ok(json!({"status":"ok"}))
            }
            Operation::Solve {
                assumptions,
                max_conflicts,
            } => self.solve(assumptions, max_conflicts),
            Operation::SetPhase { polarity } => {
                self.solver.set_forced_phase(polarity);
                Ok(json!({"status":"ok"}))
            }
            Operation::SetKeepTrail { enabled } => {
                self.solver.set_keep_trail(enabled);
                Ok(json!({"status":"ok"}))
            }
            Operation::Inspect {} => unreachable!(),
        }
    }
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Batch {
    #[serde(default)]
    limits: Limits,
    operations: Vec<Value>,
}
/// Execute a JSON operation batch against one warm native CDCL instance.
#[wasm_bindgen]
pub fn cnf_session_json(request: &str) -> String {
    let result = (|| -> Result<Value, String> {
        if request.len() > 16 * 1024 * 1024 {
            return Ok(json!({"status":"unknown","reason":"request_byte_limit"}));
        }
        let batch: Batch = serde_json::from_str(request).map_err(|e| e.to_string())?;
        if request.len() > batch.limits.max_request_bytes as usize {
            return Ok(json!({"status":"unknown","reason":"request_byte_limit"}));
        }
        if batch.operations.len() > batch.limits.max_operations as usize {
            return Ok(json!({"status":"unknown","reason":"operation_limit"}));
        }
        let profile = serde_json::to_string(&batch.limits).map_err(|e| e.to_string())?;
        let mut s = CnfSession::new(&profile)?;
        let mut results = Vec::new();
        let mut bytes = json!({"status":"ok","schema":"axeyum.cnf-session-batch.v1","results":[]})
            .to_string()
            .len();
        for op in batch.operations {
            let text = s.execute_json(&op.to_string());
            bytes = bytes
                .checked_add(text.len() + usize::from(!results.is_empty()))
                .ok_or_else(|| "response size overflow".to_string())?;
            if bytes > s.limits.max_response_bytes as usize {
                return Ok(json!({"status":"unknown","reason":"response_byte_limit"}));
            }
            results.push(serde_json::from_str::<Value>(&text).map_err(|e| e.to_string())?);
        }
        Ok(json!({"status":"ok","schema":"axeyum.cnf-session-batch.v1","results":results}))
    })();
    result
        .unwrap_or_else(|e| json!({"status":"error","detail":e}))
        .to_string()
}

#[cfg(test)]
mod tests {
    use super::*;
    fn call(s: &mut CnfSession, op: Value) -> Value {
        serde_json::from_str(&s.execute_json(&op.to_string())).unwrap()
    }
    fn session(limits: Value) -> CnfSession {
        CnfSession::new(&limits.to_string()).unwrap()
    }
    fn replay(v: &Value) {
        let request = if v["status"] == "sat" {
            json!({"op":"model","formula":v["formula"],"assignment":v["assignment"]})
        } else {
            assert_eq!(v["status"], "unsat", "{v}");
            json!({"op":"drat","formula":v["formula"],"proof":v["proof"],"max_steps":10000})
        };
        let checked: Value =
            serde_json::from_str(&crate::check_cnf_evidence_json(&request.to_string())).unwrap();
        assert_eq!(checked["status"], "verified", "{checked}");
    }
    #[test]
    fn session_scopes_preserve_user_mapping_and_replay() {
        let mut s = session(json!({}));
        call(&mut s, json!({"op":"add_clause","literals":[1]}));
        call(&mut s, json!({"op":"push"}));
        call(&mut s, json!({"op":"add_clause","literals":[-1,2]}));
        let v = call(&mut s, json!({"op":"solve","assumptions":[-2]}));
        replay(&v);
        assert_eq!(v["failed_assumptions"], json!([-2]));
        assert_eq!(
            call(&mut s, json!({"op":"inspect"}))["user_to_native"],
            json!([1, 3])
        );
        call(&mut s, json!({"op":"push"}));
        call(&mut s, json!({"op":"add_clause","literals":[]}));
        replay(&call(&mut s, json!({"op":"solve"})));
        call(&mut s, json!({"op":"pop","count":2}));
        let v = call(&mut s, json!({"op":"solve","assumptions":[-2]}));
        assert_eq!(v["status"], "sat");
        replay(&v);
        assert_eq!(
            call(&mut s, json!({"op":"pop"}))["reason"],
            "scope_underflow"
        );
        replay(&call(&mut s, json!({"op":"solve"})));
    }

    fn add_group(s: &mut CnfSession, offset: i64) {
        for c in [[1, 2], [-1, 2], [1, -2]] {
            let lits: Vec<_> = c
                .into_iter()
                .map(|n| if n < 0 { n - offset } else { n + offset })
                .collect();
            assert_eq!(
                call(s, json!({"op":"add_clause","literals":lits}))["status"],
                "ok"
            );
        }
    }
    #[test]
    fn warm_derivation_quotas_decline_without_growth_and_allow_safe_recovery() {
        for (profile, reason) in [
            (json!({"max_derived_clauses":0}), "derived_clause_limit"),
            (json!({"max_derived_literals":0}), "derived_literal_limit"),
        ] {
            let mut s = session(profile);
            call(&mut s, json!({"op":"set_phase","polarity":false}));
            call(&mut s, json!({"op":"set_keep_trail","enabled":true}));
            add_group(&mut s, 0);
            let low = call(&mut s, json!({"op":"solve"}));
            assert_eq!(low["status"], "unknown");
            assert_eq!(low["reason"], reason);
            assert_eq!(low["session"]["stored_clauses"], 3);
            assert_eq!(low["session"]["stored_literals"], 6);
            assert_eq!(low["session"]["derivation"]["clauses"], "0");
            assert_eq!(low["session"]["retained_trail"], 0);
            call(&mut s, json!({"op":"set_phase","polarity":true}));
            let high = call(&mut s, json!({"op":"solve"}));
            assert_eq!(high["status"], "sat");
            replay(&high);
        }
        let mut s = session(json!({"max_derived_clauses":1}));
        call(&mut s, json!({"op":"set_phase","polarity":false}));
        add_group(&mut s, 0);
        let first = call(&mut s, json!({"op":"solve"}));
        replay(&first);
        assert_eq!(first["session"]["derivation"]["clauses"], "1");
        call(&mut s, json!({"op":"push"}));
        add_group(&mut s, 2);
        let low = call(&mut s, json!({"op":"solve"}));
        assert_eq!(low["reason"], "derived_clause_limit");
        assert_eq!(low["session"]["derivation"]["clauses"], "1");
        call(&mut s, json!({"op":"pop"}));
        let after = call(&mut s, json!({"op":"solve"}));
        assert_eq!(after["status"], "sat");
        replay(&after);
        assert_eq!(after["session"]["derivation"]["clauses"], "1");
    }
    #[test]
    fn root_quota_refusal_retries_without_an_incomplete_trail() {
        let mut s = session(json!({"max_derived_clauses":0}));
        call(&mut s, json!({"op":"set_keep_trail","enabled":true}));
        for literals in [vec![1], vec![-1, 2], vec![-1, -2]] {
            call(&mut s, json!({"op":"add_clause","literals":literals}));
        }
        for _ in 0..2 {
            let low = call(&mut s, json!({"op":"solve"}));
            assert_eq!(low["status"], "unknown");
            assert_eq!(low["reason"], "derived_clause_limit");
            assert_eq!(low["session"]["retained_trail"], 0);
        }
        let mut high = session(json!({"max_derived_clauses":1,"max_derived_literals":0}));
        for literals in [vec![1], vec![-1, 2], vec![-1, -2]] {
            call(&mut high, json!({"op":"add_clause","literals":literals}));
        }
        replay(&call(&mut high, json!({"op":"solve"})));
    }
    #[test]
    fn record_addressing_is_checked_without_allocating_a_large_population() {
        assert!(record_addressable(usize::MAX).is_err());
        assert!(record_addressable(0).is_ok());
    }

    #[test]
    fn conflict_admission_and_final_observation_have_explicit_boundaries() {
        let mut s = session(json!({"max_total_conflicts":1}));
        call(&mut s, json!({"op":"set_phase","polarity":false}));
        for mask in 0..8 {
            let c: Vec<i64> = (0..3)
                .map(|i| {
                    if mask & (1 << i) == 0 {
                        i + 1
                    } else {
                        -(i + 1)
                    }
                })
                .collect();
            call(&mut s, json!({"op":"add_clause","literals":c}));
        }
        let low = call(&mut s, json!({"op":"solve"}));
        assert_eq!(low["reason"], "conflict_limit");
        assert_eq!(low["session"]["total_search_conflicts"], "2");
        assert_eq!(
            call(&mut s, json!({"op":"solve"}))["reason"],
            "total_conflict_limit"
        );
        for (limit, expected) in [(1, "unknown"), (2, "unsat")] {
            let mut s = session(json!({"max_total_conflicts":limit}));
            for literals in [vec![1, 2], vec![-1, 2], vec![1, -2], vec![-1, -2]] {
                call(&mut s, json!({"op":"add_clause","literals":literals}));
            }
            let result = call(&mut s, json!({"op":"solve"}));
            assert_eq!(result["status"], expected);
            if limit == 1 {
                assert_eq!(result["reason"], "proof_conflict_limit");
            } else {
                replay(&result);
            }
        }
    }
    fn truth(clauses: &[Vec<i64>], assumptions: &[i64]) -> bool {
        (0..4).any(|mask| {
            clauses.iter().all(|c| {
                c.iter()
                    .any(|l| ((mask >> (l.unsigned_abs() - 1)) & 1 == 1) == (*l > 0))
            }) && assumptions
                .iter()
                .all(|l| ((mask >> (l.unsigned_abs() - 1)) & 1 == 1) == (*l > 0))
        })
    }
    #[test]
    fn session_small_formulas_match_independent_truth_tables() {
        let candidates = [
            vec![1],
            vec![-1],
            vec![2],
            vec![-2],
            vec![1, 2],
            vec![-1, 2],
            vec![1, -2],
            vec![-1, -2],
        ];
        for bits in 0..256 {
            let mut s = session(json!({}));
            call(&mut s, json!({"op":"reserve","variables":2}));
            call(&mut s, json!({"op":"set_keep_trail","enabled":bits%2==0}));
            call(&mut s, json!({"op":"set_phase","polarity":bits%3==0}));
            let clauses: Vec<_> = candidates
                .iter()
                .enumerate()
                .filter(|(i, _)| bits & (1 << i) != 0)
                .map(|(_, c)| c.clone())
                .collect();
            for c in &clauses {
                call(&mut s, json!({"op":"add_clause","literals":c}));
            }
            for assumptions in [
                vec![],
                vec![1],
                vec![-1],
                vec![2],
                vec![-2],
                vec![1, -2],
                vec![1, -1],
                vec![2, 2],
            ] {
                let v = call(&mut s, json!({"op":"solve","assumptions":assumptions}));
                assert_eq!(
                    v["status"],
                    if truth(&clauses, &assumptions) {
                        "sat"
                    } else {
                        "unsat"
                    },
                    "bits={bits}, assumptions={assumptions:?}, {v}"
                );
                replay(&v);
                if let Some(core) = v["failed_assumptions"].as_array() {
                    assert!(
                        core.iter()
                            .all(|l| assumptions.contains(&l.as_i64().unwrap()))
                    );
                }
            }
        }
    }
    #[test]
    fn session_resource_admission_and_recovery() {
        let mut s = session(
            json!({"max_user_variables":2,"max_scopes":1,"max_clauses":1,"max_clause_literals":1}),
        );
        assert_eq!(
            call(&mut s, json!({"op":"reserve","variables":3}))["reason"],
            "user_variable_limit"
        );
        assert_eq!(
            call(&mut s, json!({"op":"add_clause","literals":[0]}))["reason"],
            "invalid_literal"
        );
        assert_eq!(
            call(&mut s, json!({"op":"add_clause","literals":[1,2]}))["reason"],
            "clause_literal_limit"
        );
        assert_eq!(call(&mut s, json!({"op":"push"}))["status"], "ok");
        assert_eq!(call(&mut s, json!({"op":"push"}))["reason"], "scope_limit");
        call(&mut s, json!({"op":"add_clause","literals":[1]}));
        assert_eq!(
            call(&mut s, json!({"op":"add_clause","literals":[2]}))["reason"],
            "clause_limit"
        );
        replay(&call(&mut s, json!({"op":"solve"})));
    }
    #[test]
    fn session_bounded_proof_and_formula_positive_controls() {
        for limits in [json!({"max_proof_steps":0}), json!({"max_proof_bytes":0})] {
            let mut s = session(limits);
            call(&mut s, json!({"op":"add_clause","literals":[]}));
            assert_eq!(
                call(&mut s, json!({"op":"solve"}))["reason"],
                "proof_recording_limit"
            );
        }
        let mut s = session(json!({"max_formula_bytes":9}));
        assert_eq!(
            call(&mut s, json!({"op":"solve"}))["reason"],
            "formula_byte_limit"
        );
        let mut s = session(json!({"max_formula_bytes":10}));
        replay(&call(&mut s, json!({"op":"solve"})));
        call(&mut s, json!({"op":"add_clause","literals":[]}));
        assert_eq!(
            call(&mut s, json!({"op":"solve"}))["reason"],
            "formula_byte_limit"
        );
        let mut s = session(json!({}));
        call(&mut s, json!({"op":"add_clause","literals":[]}));
        replay(&call(&mut s, json!({"op":"solve"})));
    }
}

#[cfg(test)]
mod admission_tests {
    use super::*;
    fn call(s: &mut CnfSession, op: Value) -> Value {
        serde_json::from_str(&s.execute_json(&op.to_string())).unwrap()
    }
    #[test]
    fn session_operation_limit() {
        let mut s = CnfSession::new(r#"{"max_operations":1}"#).unwrap();
        assert_eq!(call(&mut s, json!({"op":"push"}))["status"], "ok");
        assert_eq!(
            call(&mut s, json!({"op":"pop"}))["reason"],
            "operation_limit"
        );
        assert_eq!(call(&mut s, json!({"op":"inspect"}))["status"], "ok");
    }
    #[test]
    fn session_assumption_limit() {
        let mut s = CnfSession::new(r#"{"max_assumptions":0}"#).unwrap();
        assert_eq!(
            call(&mut s, json!({"op":"solve","assumptions":[1]}))["reason"],
            "assumption_limit"
        );
        assert_eq!(call(&mut s, json!({"op":"solve"}))["status"], "sat");
    }
    #[test]
    fn session_native_variable_limit() {
        let mut s = CnfSession::new(r#"{"max_native_variables":1}"#).unwrap();
        assert_eq!(call(&mut s, json!({"op":"push"}))["status"], "ok");
        assert_eq!(
            call(&mut s, json!({"op":"reserve","variables":1}))["reason"],
            "native_variable_limit"
        );
        assert_eq!(
            call(&mut s, json!({"op":"inspect"}))["user_to_native"],
            json!([])
        );
    }
    #[test]
    fn session_literal_limit() {
        let mut s = CnfSession::new(r#"{"max_literals":1}"#).unwrap();
        assert_eq!(
            call(&mut s, json!({"op":"add_clause","literals":[1]}))["status"],
            "ok"
        );
        assert_eq!(
            call(&mut s, json!({"op":"add_clause","literals":[2]}))["reason"],
            "literal_limit"
        );
        assert_eq!(call(&mut s, json!({"op":"solve"}))["status"], "sat");
    }
    #[test]
    fn session_proof_literal_buffer_admission() {
        let mut limits = Limits {
            max_proof_literals: 0,
            ..Limits::default()
        };
        let ls = [literal(1).unwrap()];
        let f = formula(1, [ls.to_vec()]).unwrap();
        assert!(
            ProofBuffer::new(
                &f,
                limits.max_proof_steps,
                limits.max_proof_literals,
                limits.max_proof_bytes
            )
            .unwrap()
            .add_clause(&ls)
            .is_err()
        );
        limits.max_proof_literals = 1;
        assert!(
            ProofBuffer::new(
                &f,
                limits.max_proof_steps,
                limits.max_proof_literals,
                limits.max_proof_bytes
            )
            .unwrap()
            .add_clause(&ls)
            .is_ok()
        );
    }
    #[test]
    fn session_batch_envelope_bytes_are_counted() {
        let operations = json!([{"op":"inspect"}]);
        let first: Value = serde_json::from_str(&cnf_session_json(
            &json!({"operations":operations}).to_string(),
        ))
        .unwrap();
        let cap = first["results"][0].to_string().len() + 8;
        let low: Value = serde_json::from_str(&cnf_session_json(
            &json!({"limits":{"max_response_bytes":cap},"operations":operations}).to_string(),
        ))
        .unwrap();
        assert_eq!(low["reason"], "response_byte_limit");
        assert_eq!(first["status"], "ok");
    }
}
