//! Typed configuration projection; all solving and replay stays native.

use std::time::Duration;

use axeyum_solver::{BitLoweringMode, ModelPreference, RangeDemandPolicy, SolverConfig};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use wasm_bindgen::prelude::*;

#[derive(Clone, Deserialize, Serialize)]
#[serde(try_from = "String", into = "String")]
struct Limit(u64);
impl TryFrom<String> for Limit {
    type Error = String;
    fn try_from(text: String) -> Result<Self, Self::Error> {
        if text.is_empty() || !text.bytes().all(|b| b.is_ascii_digit()) {
            return Err("limits must be unsigned decimal strings".to_owned());
        }
        text.parse()
            .map(Self)
            .map_err(|_| "limit exceeds u64".to_owned())
    }
}
impl From<Limit> for String {
    fn from(value: Limit) -> Self {
        value.0.to_string()
    }
}

macro_rules! config_fields {
    (limits: $($limit:ident),*; switches: $($switch:ident),*) => {
        #[derive(Default, Deserialize)]
        #[serde(default, deny_unknown_fields)]
        struct Options {
            timeout_ms: Option<u32>,
            $( $limit: Option<Limit>, )*
            $( $switch: Option<bool>, )*
            model_preference: Option<Preference>,
            bit_lowering: Option<Lowering>,
        }
        impl Options {
            fn native(self) -> Result<SolverConfig, String> {
                let mut result = SolverConfig::new();
                result.timeout = self.timeout_ms.map(|ms| Duration::from_millis(u64::from(ms)));
                $( if let Some(value) = self.$limit { result.$limit = Some(value.0); } )*
                $( if let Some(value) = self.$switch { result.$switch = value; } )*
                if let Some(value) = self.model_preference { result.model_preference = value.native(); }
                if let Some(value) = self.bit_lowering { result.bit_lowering_mode = value.native()?; }
                Ok(result)
            }
        }
        fn effective(config: &SolverConfig) -> Value {
            // A native field addition must be reviewed for this projection.
            let SolverConfig { timeout: _, $( $limit: _, )* $( $switch: _, )*
                model_preference: _, bit_lowering_mode: _, native_cdcl: _,
                proof_progress: _, check_progress: _ } = config;
            let preference = match config.model_preference {
                ModelPreference::Any => "any", ModelPreference::PreferZero => "zero",
                ModelPreference::LeastUnsigned => "least-unsigned",
            };
            json!({"timeout_ms":config.timeout.map(|d| d.as_millis()),
                $( stringify!($limit):config.$limit.map(|v| v.to_string()), )*
                $( stringify!($switch):config.$switch, )*
                "model_preference":preference,
                "bit_lowering":lowering_json(config.bit_lowering_mode)})
        }
        const LIMITS: &[&str] = &[$(stringify!($limit)),*];
        const SWITCHES: &[&str] = &[$(stringify!($switch)),*];
    }
}
config_fields! {
    limits: resource_limit, memory_limit_mb, node_budget, cnf_variable_budget, cnf_clause_budget;
    switches: prove_unsat, cnf_inprocessing, cnf_vivify, preprocess, profile_bit_demand,
        profile_cnf_construction, incremental_positive_and_flattening, xor_cdcl_fallback,
        lazy_bv, lazy_bv_abstract_ite, canonical_constraint_cache, warm_keep_trail
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum Preference {
    Any,
    #[serde(rename = "zero")]
    PreferZero,
    #[serde(rename = "least-unsigned")]
    LeastUnsigned,
}
impl Preference {
    fn native(self) -> ModelPreference {
        match self {
            Self::Any => ModelPreference::Any,
            Self::PreferZero => ModelPreference::PreferZero,
            Self::LeastUnsigned => ModelPreference::LeastUnsigned,
        }
    }
}

#[derive(Default, Deserialize)]
#[serde(default, deny_unknown_fields)]
struct Policy {
    min_term_bits_available: Option<Limit>,
    min_estimated_bits_avoided: Option<Limit>,
    min_estimated_avoided_percent: Option<u8>,
    min_exact_bits_avoided: Option<Limit>,
    min_exact_avoided_percent: Option<u8>,
    analysis_work_budget: Option<Limit>,
}
impl Policy {
    fn native(self) -> Result<RangeDemandPolicy, String> {
        let mut result = RangeDemandPolicy::default();
        if let Some(v) = self.min_term_bits_available {
            result.min_term_bits_available = v.0;
        }
        if let Some(v) = self.min_estimated_bits_avoided {
            result.min_estimated_bits_avoided = v.0;
        }
        if let Some(v) = self.min_exact_bits_avoided {
            result.min_exact_bits_avoided = v.0;
        }
        if let Some(v) = self.analysis_work_budget {
            result.analysis_work_budget = v.0;
        }
        if let Some(v) = self.min_estimated_avoided_percent {
            result.min_estimated_avoided_percent = v;
        }
        if let Some(v) = self.min_exact_avoided_percent {
            result.min_exact_avoided_percent = v;
        }
        if result.min_estimated_avoided_percent > 100 || result.min_exact_avoided_percent > 100 {
            return Err("range-demand percentages must be at most 100".to_owned());
        }
        Ok(result)
    }
}
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum Lowering {
    Eager,
    DemandSliced,
    RangeSliced {
        #[serde(default)]
        policy: Policy,
    },
}
impl Lowering {
    fn native(self) -> Result<BitLoweringMode, String> {
        Ok(match self {
            Self::Eager => BitLoweringMode::Eager,
            Self::DemandSliced => BitLoweringMode::DemandSliced,
            Self::RangeSliced { policy } => BitLoweringMode::RangeSliced(policy.native()?),
        })
    }
}
fn lowering_json(mode: BitLoweringMode) -> Value {
    match mode {
        BitLoweringMode::Eager => json!({"kind":"eager"}),
        BitLoweringMode::DemandSliced => json!({"kind":"demand_sliced"}),
        BitLoweringMode::RangeSliced(p) => json!({"kind":"range_sliced", "policy":{
            "min_term_bits_available":p.min_term_bits_available.to_string(),
            "min_estimated_bits_avoided":p.min_estimated_bits_avoided.to_string(),
            "min_exact_bits_avoided":p.min_exact_bits_avoided.to_string(),
            "analysis_work_budget":p.analysis_work_budget.to_string(),
            "min_estimated_avoided_percent":p.min_estimated_avoided_percent,
            "min_exact_avoided_percent":p.min_exact_avoided_percent}}),
    }
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum Mode {
    Solve,
    Session,
    Box,
    Lex,
}
#[derive(Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
enum Request {
    Capabilities,
    Run {
        input: String,
        mode: Mode,
        #[serde(default)]
        config: Box<Options>,
    },
}

/// Run verdict/session/box/lex SMT-LIB with typed native solver controls.
/// Request `op: capabilities` describes fields. Large limits are u64 decimal
/// strings. Omitted timeout means no clock budget; use a worker to cancel.
#[wasm_bindgen]
#[must_use]
pub fn solver_json(request: &str) -> String {
    let result = serde_json::from_str::<Request>(request).map_err(|e| e.to_string()).and_then(|request| {
        Ok(match request {
            Request::Capabilities => json!({"status":"ok", "modes":["solve","session","box","lex"],
                "limit_fields":LIMITS, "boolean_fields":SWITCHES,
                "model_preferences":["any","zero","least-unsigned"],
                "bit_lowering":["eager","demand_sliced","range_sliced"],
                "limit_encoding":"u64 decimal strings; timeout_ms is u32",
                "memory_semantics":"portable encoding estimate; no WASM RSS probe or hard heap cap",
                "excluded_native_fields":["native_cdcl (retired no-op)","proof_progress/check_progress (native channel hooks)"]}),
            Request::Run { input, mode, config } => {
                let config = (*config).native()?;
                let mut value = match mode {
                    Mode::Solve => super::solve_response(&input, &config),
                    Mode::Session => super::session_result(&input, &config),
                    Mode::Box => super::optimization_result(&input, &config, false),
                    Mode::Lex => super::optimization_result(&input, &config, true),
                };
                value["effective_config"] = effective(&config);
                value
            }
        })
    });
    let mut value =
        result.unwrap_or_else(|detail: String| json!({"status":"error", "detail":detail}));
    value["schema"] = json!("axeyum.solver.v1");
    value.to_string()
}

#[cfg(test)]
mod tests {
    use super::*;
    fn run(config: Value) -> Value {
        serde_json::from_str(&solver_json(&json!({"op":"run", "mode":"solve",
            "input":"(set-logic QF_BV) (declare-const x (_ BitVec 8)) (assert (= x #x2a)) (check-sat)",
            "config":config}).to_string())).unwrap()
    }
    #[test]
    fn node_budget_reaches_native_solver() {
        let limited = run(json!({"node_budget":"0", "preprocess":false}));
        assert_eq!(limited["status"], "unknown");
        assert!(limited["detail"].as_str().unwrap().contains("NodeBudget"));
        assert_eq!(
            run(json!({"node_budget":"18446744073709551615"}))["status"],
            "sat"
        );
    }
    #[test]
    fn policies_and_exact_limits_are_validated() {
        assert_eq!(run(json!({"node_budget":1}))["status"], "error");
        assert_eq!(
            run(json!({"node_budget":"18446744073709551616"}))["status"],
            "error"
        );
        assert_eq!(
            run(
                json!({"bit_lowering":{"kind":"range_sliced", "policy":{"min_exact_avoided_percent":101}}})
            )["status"],
            "error"
        );
        assert_eq!(run(json!({"invented":true}))["status"], "error");
        for kind in ["eager", "demand_sliced", "range_sliced"] {
            let result = run(json!({"bit_lowering":{"kind":kind}}));
            assert_eq!(result["status"], "sat");
            assert_eq!(result["effective_config"]["bit_lowering"]["kind"], kind);
        }
    }
}
