//! Named Boolean algebra with explicit exhaustive-enumeration admission.

use std::collections::{BTreeMap, BTreeSet};

use axeyum_cas::BoolExpr;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

#[derive(Debug, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum Expr {
    Const { value: bool },
    Var { name: String },
    Not { arg: Box<Self> },
    And { args: Vec<Self> },
    Or { args: Vec<Self> },
    Xor { args: Vec<Self> },
    Implies { left: Box<Self>, right: Box<Self> },
    Iff { left: Box<Self>, right: Box<Self> },
}
impl Expr {
    fn native(self) -> BoolExpr {
        match self {
            Self::Const { value } => BoolExpr::Const(value),
            Self::Var { name } => BoolExpr::Var(name),
            Self::Not { arg } => BoolExpr::Not(Box::new(arg.native())),
            Self::And { args } => BoolExpr::And(args.into_iter().map(Self::native).collect()),
            Self::Or { args } => BoolExpr::Or(args.into_iter().map(Self::native).collect()),
            Self::Xor { args } => BoolExpr::Xor(args.into_iter().map(Self::native).collect()),
            Self::Implies { left, right } => {
                BoolExpr::Implies(Box::new(left.native()), Box::new(right.native()))
            }
            Self::Iff { left, right } => {
                BoolExpr::Iff(Box::new(left.native()), Box::new(right.native()))
            }
        }
    }
}
impl From<&BoolExpr> for Expr {
    fn from(value: &BoolExpr) -> Self {
        match value {
            BoolExpr::Const(value) => Self::Const { value: *value },
            BoolExpr::Var(name) => Self::Var { name: name.clone() },
            BoolExpr::Not(arg) => Self::Not {
                arg: Box::new(Self::from(arg.as_ref())),
            },
            BoolExpr::And(args) => Self::And {
                args: args.iter().map(Self::from).collect(),
            },
            BoolExpr::Or(args) => Self::Or {
                args: args.iter().map(Self::from).collect(),
            },
            BoolExpr::Xor(args) => Self::Xor {
                args: args.iter().map(Self::from).collect(),
            },
            BoolExpr::Implies(left, right) => Self::Implies {
                left: Box::new(Self::from(left.as_ref())),
                right: Box::new(Self::from(right.as_ref())),
            },
            BoolExpr::Iff(left, right) => Self::Iff {
                left: Box::new(Self::from(left.as_ref())),
                right: Box::new(Self::from(right.as_ref())),
            },
        }
    }
}
fn default_rows() -> u32 {
    4096
}
fn default_expression_nodes() -> u32 {
    100_000
}
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Request {
    #[serde(default = "default_rows")]
    max_rows: u32,
    #[serde(default = "default_expression_nodes")]
    max_expression_nodes: u32,
    operation: Operation,
}
macro_rules! operations {
    ($( $name:ident => $wire:literal { $( $field:ident : $ty:ty ),* } ),* $(,)?) => {
        #[derive(Debug, Deserialize)]
        #[serde(tag = "op", deny_unknown_fields)]
        enum Operation { $( #[serde(rename=$wire)] $name { $( $field: $ty ),* } ),* }
        const OPERATIONS: &[&str] = &[ $( $wire ),* ];
    };
}
operations! {
    Capabilities => "capabilities" {},
    Inspect => "inspect" { expr: Expr },
    Evaluate => "evaluate" { expr: Expr, assignment: BTreeMap<String, bool> },
    TruthTable => "truth_table" { expr: Expr },
    Properties => "properties" { expr: Expr },
    Equivalent => "equivalent" { left: Expr, right: Expr },
    ToDnf => "to_dnf" { expr: Expr },
    ToCnf => "to_cnf" { expr: Expr },
    Simplify => "simplify_qmc" { expr: Expr },
}
fn rows(variables: usize, max_rows: u32) -> Result<u32, Value> {
    if variables > axeyum_cas::boolean::MAX_VARS {
        return Err(json!({"status":"unknown", "reason":"boolean_variable_limit"}));
    }
    let count = 1_u32 << variables;
    if count > max_rows {
        return Err(
            json!({"status":"unknown", "reason":"boolean_row_budget", "required_rows":count}),
        );
    }
    Ok(count)
}
fn output_budget() -> Value {
    json!({"status":"unknown", "reason":"boolean_expression_node_budget"})
}
// Exact size of the native full normal form before constructing its AST.
fn normal_form_nodes(table: &[(Vec<bool>, bool)], cnf: bool) -> usize {
    let mut terms = 0;
    let mut nodes = 0;
    for (values, value) in table {
        if *value == cnf {
            continue;
        }
        terms += 1;
        nodes += usize::from(values.len() > 1);
        for bit in values {
            nodes += 1 + usize::from(*bit == cnf);
        }
    }
    if terms == 0 || table.first().is_some_and(|(values, _)| values.is_empty()) {
        1
    } else {
        nodes + usize::from(terms > 1)
    }
}
fn recheck(input: &BoolExpr, output: &BoolExpr) -> Result<(), String> {
    if input.equivalent(output) != Some(true) {
        return Err(
            "native Boolean transformation failed exhaustive equivalence replay".to_owned(),
        );
    }
    Ok(())
}

#[allow(clippy::too_many_lines)] // Exhaustive dispatch over the advertised native operations.
pub(super) fn run(request: Request) -> Result<Value, String> {
    let Request {
        max_rows,
        max_expression_nodes,
        operation,
    } = request;
    let expression_limit =
        usize::try_from(max_expression_nodes).expect("u32 fits native and WASM dimensions");
    let (expr, transform) = match operation {
        Operation::Capabilities {} => {
            return Ok(json!({
                "status":"ok", "operations":OPERATIONS, "native_max_variables":axeyum_cas::boolean::MAX_VARS,
                "default_max_rows":default_rows(), "default_max_expression_nodes":default_expression_nodes(),
                "assurance":"computed; transformations rechecked by exhaustive Boolean evaluation",
                "limits":"row admission and output AST nodes; no hard time or native simplifier workspace bound"
            }));
        }
        Operation::Inspect { expr } => {
            let expr = expr.native();
            return Ok(
                json!({"status":"computed", "variables":expr.variables(), "nodes":expr.size()}),
            );
        }
        Operation::Evaluate { expr, assignment } => {
            let expr = expr.native();
            let missing: Vec<_> = expr
                .variables()
                .into_iter()
                .filter(|name| !assignment.contains_key(name))
                .collect();
            if !missing.is_empty() {
                return Err(format!(
                    "missing Boolean assignments: {}",
                    serde_json::to_string(&missing).expect("string list")
                ));
            }
            return Ok(
                json!({"status":"computed", "value":expr.evaluate(&assignment).expect("complete assignment")}),
            );
        }
        Operation::Equivalent { left, right } => {
            let left = left.native();
            let right = right.native();
            let variables: BTreeSet<_> = left
                .variables()
                .into_iter()
                .chain(right.variables())
                .collect();
            let count = match rows(variables.len(), max_rows) {
                Ok(count) => count,
                Err(value) => return Ok(value),
            };
            return Ok(
                json!({"status":"computed", "equivalent":left.equivalent(&right).expect("admitted variables"), "rows_checked":count, "variables":variables}),
            );
        }
        Operation::TruthTable { expr } => (expr.native(), "truth_table"),
        Operation::Properties { expr } => (expr.native(), "properties"),
        Operation::ToDnf { expr } => (expr.native(), "to_dnf"),
        Operation::ToCnf { expr } => (expr.native(), "to_cnf"),
        Operation::Simplify { expr } => (expr.native(), "simplify_qmc"),
    };
    let variables = expr.variables();
    let count = match rows(variables.len(), max_rows) {
        Ok(count) => count,
        Err(value) => return Ok(value),
    };
    if transform == "truth_table" || transform == "properties" {
        let table = expr.truth_table().expect("admitted variables");
        return Ok(if transform == "truth_table" {
            json!({"status":"computed", "variables":variables, "rows":table})
        } else {
            let satisfiable = table.iter().any(|(_, value)| *value);
            json!({"status":"computed", "variables":variables, "rows_checked":count,
                "tautology":table.iter().all(|(_, value)| *value), "satisfiable":satisfiable, "contradiction":!satisfiable})
        });
    }
    let output = if transform == "simplify_qmc" {
        expr.simplify_qmc().expect("admitted variables")
    } else {
        let table = expr.truth_table().expect("admitted variables");
        if normal_form_nodes(&table, transform == "to_cnf") > expression_limit {
            return Ok(output_budget());
        }
        if transform == "to_cnf" {
            expr.to_cnf()
        } else {
            expr.to_dnf()
        }
    };
    if output.size() > expression_limit {
        return Ok(output_budget());
    }
    // Native transformations introduce no names. Fail before replay if that contract breaks.
    if output
        .variables()
        .iter()
        .any(|name| variables.binary_search(name).is_err())
    {
        return Err("native Boolean transformation introduced a new variable".to_owned());
    }
    recheck(&expr, &output)?;
    Ok(
        json!({"status":"computed", "expr":Expr::from(&output), "nodes":output.size(),
        "equivalent_rechecked":true, "rows_checked":count}),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    fn call(operation: Value, limits: Value) -> Value {
        let mut request = json!({"operation":operation});
        for (key, value) in limits.as_object().unwrap() {
            request[key] = value.clone();
        }
        run(serde_json::from_value(request).unwrap()).unwrap()
    }
    fn var(name: &str) -> Value {
        json!({"kind":"var", "name":name})
    }
    #[test]
    fn every_boolean_head_round_trips_and_evaluates_strictly() {
        let p = BoolExpr::var("π\"\\\n");
        for expr in [
            BoolExpr::Const(true),
            p.clone(),
            BoolExpr::negate(p.clone()),
            BoolExpr::and(vec![]),
            BoolExpr::or(vec![]),
            BoolExpr::xor(vec![]),
            BoolExpr::implies(p.clone(), p.clone()),
            BoolExpr::iff(p.clone(), p.clone()),
        ] {
            let wire = serde_json::to_value(Expr::from(&expr)).unwrap();
            assert_eq!(serde_json::from_value::<Expr>(wire).unwrap().native(), expr);
        }
        let operation = json!({"op":"evaluate", "expr":{"kind":"or", "args":[{"kind":"const","value":true},var("p")]}, "assignment":{}});
        assert!(run(serde_json::from_value(json!({"operation":operation})).unwrap()).is_err());
    }
    #[test]
    fn table_order_union_and_budget_boundaries_are_explicit() {
        let formula = json!({"kind":"implies", "left":var("a"), "right":var("b")});
        let result = call(
            json!({"op":"truth_table", "expr":formula}),
            json!({"max_rows":4}),
        );
        assert_eq!(result["variables"], json!(["a", "b"]));
        assert_eq!(
            result["rows"],
            json!([
                [[false, false], true],
                [[false, true], true],
                [[true, false], false],
                [[true, true], true]
            ])
        );
        assert_eq!(
            call(
                json!({"op":"truth_table","expr":formula}),
                json!({"max_rows":3})
            )["status"],
            "unknown"
        );
        assert_eq!(
            call(
                json!({"op":"equivalent","left":var("a"),"right":var("b")}),
                json!({"max_rows":2})
            )["status"],
            "unknown"
        );
        assert_eq!(
            call(
                json!({"op":"properties","expr":{"kind":"and","args":[]}}),
                json!({"max_rows":0})
            )["status"],
            "unknown"
        );
        let many = json!({"kind":"and", "args":(0..21).map(|i| var(&format!("x{i}"))).collect::<Vec<_>>()});
        assert_eq!(
            call(
                json!({"op":"properties","expr":many}),
                json!({"max_rows":u32::MAX})
            )["reason"],
            "boolean_variable_limit"
        );
    }
    #[test]
    fn transformations_replay_and_output_admission_is_exact() {
        let formula = json!({"kind":"xor", "args":[var("a"),var("b")]});
        for op in ["to_dnf", "to_cnf", "simplify_qmc"] {
            let result = call(json!({"op":op,"expr":formula}), json!({}));
            assert_eq!(result["equivalent_rechecked"], true);
            let nodes = result["nodes"].as_u64().unwrap();
            assert_eq!(
                call(
                    json!({"op":op,"expr":formula}),
                    json!({"max_expression_nodes":nodes})
                )["status"],
                "computed"
            );
            assert_eq!(
                call(
                    json!({"op":op,"expr":formula}),
                    json!({"max_expression_nodes":nodes-1})
                )["status"],
                "unknown"
            );
        }
        for op in ["to_dnf", "to_cnf", "simplify_qmc"] {
            assert_eq!(
                call(
                    json!({"op":op,"expr":{"kind":"const","value":true}}),
                    json!({"max_expression_nodes":0})
                )["status"],
                "unknown"
            );
        }
    }
    #[test]
    fn normal_form_preflight_matches_all_three_variable_truth_functions() {
        for outputs in 0_u32..256 {
            let terms = (0_u32..8)
                .filter(|row| outputs & (1 << row) != 0)
                .map(|row| {
                    BoolExpr::and(
                        (0..3)
                            .map(|bit| {
                                let variable = BoolExpr::var(&format!("p{bit}"));
                                if row & (1 << bit) == 0 {
                                    BoolExpr::negate(variable)
                                } else {
                                    variable
                                }
                            })
                            .collect(),
                    )
                })
                .collect();
            let expr = BoolExpr::or(terms);
            let table = expr.truth_table().unwrap();
            for cnf in [false, true] {
                let output = if cnf { expr.to_cnf() } else { expr.to_dnf() };
                assert_eq!(
                    normal_form_nodes(&table, cnf),
                    output.size(),
                    "function {outputs}, cnf {cnf}"
                );
            }
        }
    }

    #[test]
    fn forged_boolean_transform_is_rejected() {
        assert!(recheck(&BoolExpr::var("p"), &BoolExpr::Const(true)).is_err());
    }
}
