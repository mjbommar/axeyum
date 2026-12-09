//! Shape-preserving, bounded materialization of native symbolic matrices.

use axeyum_cas::{self as cas, Matrix};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use super::{Expr, computed, unknown};

#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct WireMatrix {
    rows: u32,
    cols: u32,
    data: Vec<Expr>,
}

#[derive(Debug)]
enum Fault {
    Invalid(String),
    Native(super::Failure),
    Cells,
}
impl From<String> for Fault {
    fn from(value: String) -> Self {
        Self::Invalid(value)
    }
}

impl From<super::Failure> for Fault {
    fn from(failure: super::Failure) -> Self {
        Self::Native(failure)
    }
}
fn failure(fault: Fault) -> Value {
    match fault {
        Fault::Cells => {
            json!({"status":"unknown", "reason":"matrix_cell_budget_or_target_dimension", "detail":"matrix dimensions or materialization exceed max_cells or u32 target dimensions"})
        }
        Fault::Invalid(detail) => json!({"status":"error", "detail":detail}),
        Fault::Native(failure) => failure.response(),
    }
}

fn shape(rows: usize, cols: usize, limit: usize) -> Result<(), Fault> {
    if rows > limit
        || cols > limit
        || u32::try_from(rows).is_err()
        || u32::try_from(cols).is_err()
        || rows.checked_mul(cols).is_none_or(|n| n > limit)
    {
        return Err(Fault::Cells);
    }
    Ok(())
}
impl WireMatrix {
    fn native(self, limit: usize, limits: &super::resources::Limits) -> Result<Matrix, Fault> {
        self.native_with(limit, |e| e.native_limited(limits))
    }
    fn native_wide(self, limit: usize, limits: &super::resources::Limits) -> Result<Matrix, Fault> {
        self.native_with(limit, |e| e.native_wide_limited(limits))
    }
    fn native_numeric(
        self,
        limit: usize,
        limits: &super::resources::Limits,
        evaluation: &mut super::resources::Evaluation<'_>,
    ) -> Result<Matrix, Fault> {
        self.native_with(limit, |expr| {
            let expr = expr.native_wide_limited(limits)?;
            if super::closed_rational(&expr) {
                evaluation
                    .evaluate(&expr, &std::collections::BTreeMap::new())?
                    .map(cas::CasExpr::Const)
                    .ok_or(super::Failure::WideRoute)
            } else if super::contains_wide(&expr) {
                Err(super::Failure::WideRoute)
            } else {
                Ok(expr)
            }
        })
    }
    fn native_with(
        self,
        limit: usize,
        convert: impl FnMut(Expr) -> Result<cas::CasExpr, super::Failure>,
    ) -> Result<Matrix, Fault> {
        let rows = usize::try_from(self.rows).map_err(|_| Fault::Cells)?;
        let cols = usize::try_from(self.cols).map_err(|_| Fault::Cells)?;
        let cells = u64::from(self.rows) * u64::from(self.cols);
        if u64::try_from(self.data.len()).ok() != Some(cells) {
            return Err(Fault::Invalid(
                "matrix data must contain rows * cols entries".to_owned(),
            ));
        }
        shape(rows, cols, limit)?;
        let data = self
            .data
            .into_iter()
            .map(convert)
            .collect::<Result<Vec<_>, _>>()?;
        Matrix::new(rows, cols, data)
            .ok_or_else(|| Fault::Invalid("invalid matrix shape".to_owned()))
    }
}
fn wire(matrix: &Matrix) -> Value {
    let data: Vec<_> = (0..matrix.rows())
        .flat_map(|r| {
            (0..matrix.cols())
                .map(move |c| Expr::from(matrix.get(r, c).expect("matrix indices in bounds")))
        })
        .collect();
    json!({"rows":matrix.rows(), "cols":matrix.cols(), "data":data})
}
fn matrix(result: Option<Matrix>) -> Value {
    result.map_or_else(unknown, |m| json!({"status":"computed", "matrix":wire(&m)}))
}
fn has_wide(matrix: &Matrix) -> bool {
    (0..matrix.rows()).any(|row| {
        (0..matrix.cols())
            .any(|col| super::contains_wide(matrix.get(row, col).expect("matrix indices")))
    })
}
fn default_cells() -> u32 {
    1_000_000
}
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Request {
    #[serde(default = "default_cells")]
    max_cells: u32,
    operation: Operation,
}
macro_rules! operations {
    ($( $name:ident => $label:literal { $( $field:ident : $ty:ty ),* $(,)? } ),* $(,)?) => {
        #[derive(Debug, Deserialize)]
        #[serde(tag="op", deny_unknown_fields)]
        enum Operation { $( #[serde(rename=$label)] $name { $( $field: $ty ),* } ),* }
        const OPERATIONS: &[&str] = &[ $( $label ),* ];
    }
}
operations! {
    Capabilities => "capabilities" {},
    Identity => "identity" { size: u32 },
    Zeros => "zeros" { rows: u32, cols: u32 },
    Transpose => "transpose" { input: WireMatrix },
    Add => "add" { left: WireMatrix, right: WireMatrix },
    Sub => "sub" { left: WireMatrix, right: WireMatrix },
    Mul => "mul" { left: WireMatrix, right: WireMatrix },
    Hadamard => "hadamard" { left: WireMatrix, right: WireMatrix },
    Kronecker => "kronecker" { left: WireMatrix, right: WireMatrix },
    Pow => "pow" { input: WireMatrix, exponent: u32 },
    Determinant => "determinant" { input: WireMatrix },
    BareissDeterminant => "bareiss_determinant" { input: WireMatrix },
    Cofactor => "cofactor" { input: WireMatrix, row: u32, col: u32 },
    Adjugate => "adjugate" { input: WireMatrix },
    Trace => "trace" { input: WireMatrix },
    Rref => "rref" { input: WireMatrix },
    Rank => "rank" { input: WireMatrix },
    Solve => "solve" { left: WireMatrix, right: WireMatrix },
    Inverse => "inverse" { input: WireMatrix },
    NullSpace => "null_space" { input: WireMatrix },
    Lu => "lu" { input: WireMatrix },
    Properties => "properties" { input: WireMatrix },
    Qr => "qr" { input: WireMatrix },
    Cholesky => "cholesky" { input: WireMatrix },
}

pub(super) fn run(request: Request, limits: &super::resources::Limits) -> Value {
    match execute(request, limits) {
        Ok(value) => value,
        Err(fault) => failure(fault),
    }
}
#[allow(clippy::too_many_lines)]
fn execute(request: Request, limits: &super::resources::Limits) -> Result<Value, Fault> {
    let limit = usize::try_from(request.max_cells).map_err(|_| Fault::Cells)?;
    let mut evaluation = super::resources::Evaluation::new(limits)?;
    Ok(match request.operation {
        Operation::Capabilities {} => json!({"status":"ok", "operations":OPERATIONS,
            "default_max_cells":default_cells(), "matrix_encoding":"rows/cols u32 plus row-major structured CAS data",
            "assurance":"computed native results; no kernel theorem claim"}),
        Operation::Identity { size } => {
            let size = usize::try_from(size).map_err(|_| Fault::Cells)?;
            shape(size,size,limit)?;
            matrix(Some(Matrix::identity(size)))
        }
        Operation::Zeros { rows, cols } => {
            let rows = usize::try_from(rows).map_err(|_| Fault::Cells)?;
            let cols = usize::try_from(cols).map_err(|_| Fault::Cells)?;
            shape(rows,cols,limit)?;
            matrix(Some(Matrix::zeros(rows,cols)))
        }
        Operation::Transpose { input } => matrix(Some(input.native_wide(limit,limits)?.transpose())),
        Operation::Add { left, right } => matrix(left.native(limit,limits)?.add(&right.native(limit,limits)?)),
        Operation::Sub { left, right } => matrix(left.native(limit,limits)?.sub(&right.native(limit,limits)?)),
        Operation::Hadamard { left, right } => matrix(left.native(limit,limits)?.hadamard(&right.native(limit,limits)?)),
        Operation::Mul { left, right } => {
            let (a,b) = (left.native_numeric(limit,limits,&mut evaluation)?,right.native_numeric(limit,limits,&mut evaluation)?);
            shape(a.rows(),b.cols(),limit)?;
            evaluation.matrix_product(&a, &b)?;
            if has_wide(&a) || has_wide(&b) { matrix(a.mul_wide(&b)) }
            else { matrix(a.mul(&b)) }
        }
        Operation::Kronecker { left, right } => {
            let (a,b) = (left.native(limit,limits)?,right.native(limit,limits)?);
            let rows = a.rows().checked_mul(b.rows()).ok_or(Fault::Cells)?;
            let cols = a.cols().checked_mul(b.cols()).ok_or(Fault::Cells)?;
            shape(rows,cols,limit)?;
            matrix(Some(a.kronecker(&b)))
        }
        Operation::Pow { input, exponent } => {
            let a = input.native(limit,limits)?;
            if a.rows() == a.cols() { evaluation.matrix_power(a.rows(), exponent)?; }
            matrix(a.pow(exponent))
        }
        Operation::Determinant { input } => {
            let a = input.native(limit,limits)?;
            if a.rows() == a.cols() { evaluation.cofactor_expansion(a.rows(), 1)?; }
            computed(a.determinant())
        },
        Operation::BareissDeterminant { input } => computed(input.native(limit,limits)?.bareiss_determinant()),
        Operation::Cofactor { input, row, col } => {
            let a = input.native(limit,limits)?;
            let row = usize::try_from(row).map_err(|_| Fault::Cells)?;
            let col = usize::try_from(col).map_err(|_| Fault::Cells)?;
            if a.rows() == a.cols() && row < a.rows() && col < a.cols() {
                evaluation.cofactor_expansion(a.rows() - 1, 1)?;
            }
            computed(a.cofactor(row,col))
        }
        Operation::Adjugate { input } => {
            let a = input.native(limit,limits)?;
            if a.rows() == a.cols() {
                evaluation.cofactor_expansion(a.rows().saturating_sub(1), a.rows().checked_mul(a.cols()).ok_or(Fault::Cells)?)?;
            }
            matrix(a.adjugate())
        },
        Operation::Trace { input } => computed(cas::trace(&input.native(limit,limits)?)),
        Operation::Rref { input } => matrix(input.native(limit,limits)?.rref()),
        Operation::Rank { input } => cas::matrix_rank(&input.native(limit,limits)?).map_or_else(unknown, |rank| json!({"status":"computed", "rank":rank})),
        Operation::Solve { left, right } => {
            let (a,b) = (left.native_numeric(limit,limits,&mut evaluation)?,right.native_numeric(limit,limits,&mut evaluation)?);
            shape(a.rows(),a.cols().checked_add(b.cols()).ok_or(Fault::Cells)?,limit)?;
            matrix(a.solve_wide(&b))
        }
        Operation::Inverse { input } => {
            let a = input.native_numeric(limit,limits,&mut evaluation)?;
            if a.rows()!=a.cols() { return Ok(unknown()); }
            shape(a.rows(),a.cols().checked_mul(2).ok_or(Fault::Cells)?,limit)?;
            matrix(a.solve_wide(&Matrix::identity(a.rows())))
        }
        Operation::NullSpace { input } => {
            let a = input.native(limit,limits)?;
            shape(a.cols(),a.cols(),limit)?;
            a.null_space().map_or_else(unknown, |basis| json!({"status":"computed", "basis":basis.iter().map(wire).collect::<Vec<_>>()}))
        }
        Operation::Lu { input } => input.native(limit,limits)?.lu().map_or_else(unknown, |(p,l,u)| json!({"status":"computed", "lower":wire(&l), "upper":wire(&u), "permutation":wire(&p)})),
        Operation::Properties { input } => {
            let m = input.native(limit,limits)?;
            json!({"status":"computed", "diagonal_recognized":m.is_diagonal(), "upper_triangular_recognized":m.is_upper_triangular(),
                "lower_triangular_recognized":m.is_lower_triangular(), "identity_recognized":m.is_identity(), "symmetric_recognized":m.is_symmetric()})
        }
        Operation::Qr { input } => {
            let input = input.native(limit,limits)?;
            shape(input.cols(), input.cols(), limit)?;
            cas::qr_decomposition(&input).map_or_else(unknown,
                |(q,r)| json!({"status":"computed", "orthogonal":wire(&q), "upper":wire(&r)}))
        }
        Operation::Cholesky { input } => matrix(cas::cholesky_decomposition(&input.native(limit,limits)?)),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    fn invoke(op: Value, limit: u32) -> Value {
        run(
            serde_json::from_value(json!({"operation":op,"max_cells":limit})).unwrap(),
            &super::super::resources::Limits::default(),
        )
    }
    fn entry(n: i32) -> Value {
        json!({"kind":"rational","numerator":n.to_string(),"denominator":"1"})
    }
    fn m() -> Value {
        json!({"rows":2,"cols":2,"data":[entry(1),entry(2),entry(3),entry(5)]})
    }
    fn limited_operation(operation: Value, nodes: u32) -> Value {
        serde_json::from_str(&crate::cas_json_with_limits(
            &json!({"op":"matrix","request":{"operation":operation}}).to_string(),
            &json!({"max_evaluation_nodes":nodes}).to_string(),
        ))
        .unwrap()
    }
    #[test]
    fn cofactor_work_has_configurable_admission_and_native_edge_semantics() {
        let a = json!({"rows":3,"cols":3,"data":([1,2,3,0,4,5,1,0,6].map(entry))});
        for (operation, cost, expected) in [
            (json!({"op":"determinant","input":a}), 10, json!(22)),
            (
                json!({"op":"cofactor","input":a,"row":1,"col":0}),
                3,
                json!(-12),
            ),
            (json!({"op":"adjugate","input":a}), 27, Value::Null),
        ] {
            assert_eq!(
                limited_operation(operation.clone(), cost - 1)["reason"],
                "cas_evaluation_node_budget"
            );
            let r = limited_operation(operation, cost);
            assert_eq!(r["status"], "computed");
            if expected.is_null() {
                assert_eq!(
                    r["matrix"]["data"],
                    json!([24, -12, -2, 5, 3, -5, -4, 2, 4].map(entry))
                );
            } else {
                assert_eq!(
                    r["expr"]["numerator"],
                    expected.as_i64().unwrap().to_string()
                );
            }
        }
        let empty = json!({"rows":0,"cols":0,"data":[]});
        assert_eq!(
            limited_operation(json!({"op":"determinant","input":empty}), 1)["expr"],
            entry(1)
        );
        assert_eq!(
            limited_operation(json!({"op":"adjugate","input":empty}), 0)["matrix"],
            empty
        );
        let one = json!({"rows":1,"cols":1,"data":[entry(7)]});
        assert_eq!(
            limited_operation(json!({"op":"cofactor","input":one,"row":0,"col":0}), 1)["expr"],
            entry(1)
        );
        assert_eq!(
            limited_operation(json!({"op":"cofactor","input":one,"row":1,"col":0}), 0)["reason"],
            Value::Null
        );
        let rectangle = json!({"rows":1,"cols":2,"data":[entry(1),entry(2)]});
        for op in ["determinant", "adjugate"] {
            let r = limited_operation(json!({"op":op,"input":rectangle}), 0);
            assert_eq!(r["status"], "unknown");
            assert_eq!(r["reason"], Value::Null);
        }
    }
    #[test]
    fn linear_power_work_has_configurable_admission() {
        let unit = json!({"rows":1,"cols":1,"data":[entry(-1)]});
        let op = json!({"op":"pow","input":unit,"exponent":4});
        assert_eq!(
            limited_operation(op.clone(), 15)["reason"],
            "cas_evaluation_node_budget"
        );
        assert_eq!(
            limited_operation(op, 16)["matrix"]["data"],
            json!([entry(1)])
        );
        assert_eq!(
            limited_operation(json!({"op":"pow","input":unit,"exponent":0}), 0)["matrix"]["data"],
            json!([entry(1)])
        );
        let empty = json!({"rows":0,"cols":0,"data":[]});
        assert_eq!(
            limited_operation(json!({"op":"pow","input":empty,"exponent":4}), 3)["reason"],
            "cas_evaluation_node_budget"
        );
        assert_eq!(
            limited_operation(json!({"op":"pow","input":empty,"exponent":4}), 4)["matrix"],
            empty
        );
        // Check the catastrophic exponent only in the arithmetic-free estimator.
        let limits = super::super::resources::Limits::default();
        assert!(
            super::super::resources::Evaluation::new(&limits)
                .unwrap()
                .matrix_power(0, u32::MAX)
                .is_err()
        );
        assert!(
            super::super::resources::Evaluation::new(&limits)
                .unwrap()
                .cofactor_expansion(1000, 1)
                .is_err()
        );
    }

    #[test]
    fn numeric_product_admits_intermediates_before_native_work() {
        use axeyum_arith::big::BigInt;
        let big = (BigInt::from(1) << 256_u32).to_string();
        let value = json!({"kind":"rational","numerator":big,"denominator":"1"});
        let operation = json!({"op":"mul", "left":{"rows":2,"cols":1,"data":[value,value]},
            "right":{"rows":1,"cols":2,"data":[value,value]}});
        let call = |operation: Value, limits: Value| -> Value {
            serde_json::from_str(&crate::cas_json_with_limits(
                &json!({"op":"matrix","request":{"operation":operation}}).to_string(),
                &limits.to_string(),
            ))
            .unwrap()
        };
        assert_eq!(
            call(operation.clone(), json!({"max_estimated_bits":300}))["reason"],
            "cas_evaluation_growth_budget"
        );
        assert_eq!(
            call(operation.clone(), json!({"max_estimated_work_bits":"2000"}))["reason"],
            "cas_evaluation_work_budget"
        );
        assert_eq!(
            call(operation.clone(), json!({"max_evaluation_nodes":4}))["reason"],
            "cas_evaluation_node_budget"
        );
        let admitted = call(
            operation,
            json!({"max_estimated_bits":600,
            "max_estimated_work_bits":"10000","max_evaluation_nodes":16}),
        );
        assert_eq!(admitted["status"], "computed");
        let expected = (BigInt::from(1) << 512_u32).to_string();
        for result in admitted["matrix"]["data"].as_array().unwrap() {
            assert_eq!(result["numerator"], expected);
        }
        let zero_product = json!({"op":"mul","left":{"rows":2,"cols":0,"data":[]},
            "right":{"rows":0,"cols":2,"data":[]}});
        assert_eq!(
            call(zero_product.clone(), json!({"max_evaluation_nodes":3}))["reason"],
            "cas_evaluation_node_budget"
        );
        assert_eq!(
            call(zero_product, json!({"max_evaluation_nodes":4}))["matrix"]["data"],
            json!([entry(0), entry(0), entry(0), entry(0)])
        );
    }

    #[test]
    fn wide_rational_inverse_output_can_be_reused() {
        let n = (axeyum_arith::big::BigInt::from(1) << 200_u32).to_string();
        let input =
            json!({"rows":1,"cols":1,"data":[{"kind":"rational","numerator":n,"denominator":"3"}]});
        let inverse = invoke(json!({"op":"inverse", "input":input}), 100);
        assert_eq!(inverse["status"], "computed");
        let product = invoke(
            json!({"op":"mul", "left":input, "right":inverse["matrix"]}),
            100,
        );
        assert_eq!(product["matrix"]["data"], json!([entry(1)]));
    }

    #[test]
    fn scalar_promotion_decline_survives_matrix_error_conversion() {
        let scalar = super::super::Fraction {
            numerator: (axeyum_arith::big::BigInt::from(1) << 256_u32).to_string(),
            denominator: "1".to_owned(),
        }
        .native_with(|_| None)
        .unwrap_err();
        let response = failure(Fault::from(scalar));
        assert_eq!(response["status"], "unknown");
        assert_eq!(response["reason"], "rational_literal_pool_capacity");
    }

    #[test]
    fn exact_inverse_and_elimination() {
        let result = invoke(json!({"op":"inverse","input":m()}), 100);
        assert_eq!(
            result["matrix"]["data"],
            json!([entry(-5), entry(2), entry(3), entry(-1)])
        );
        assert_eq!(
            invoke(json!({"op":"determinant","input":m()}), 100)["expr"],
            entry(-1)
        );
        assert_eq!(invoke(json!({"op":"rank","input":m()}), 100)["rank"], 2);
        let lu = invoke(json!({"op":"lu","input":m()}), 100);
        assert_eq!(
            lu["permutation"]["data"],
            json!([entry(1), entry(0), entry(0), entry(1)])
        );
        assert_eq!(
            lu["lower"]["data"],
            json!([entry(1), entry(0), entry(3), entry(1)])
        );
        assert_eq!(
            lu["upper"]["data"],
            json!([entry(1), entry(2), entry(0), entry(-1)])
        );
    }
    #[test]
    fn malformed_shapes_and_oversized_materialization_decline() {
        assert_eq!(
            invoke(json!({"op":"zeros","rows":11,"cols":0}), 10)["status"],
            "unknown"
        );
        assert_eq!(
            invoke(json!({"op":"identity","size":2}), 3)["status"],
            "unknown"
        );
        assert_eq!(
            invoke(
                json!({"op":"transpose","input":{"rows":2,"cols":2,"data":[]}}),
                100
            )["status"],
            "error"
        );
        assert_eq!(
            invoke(
                json!({"op":"kronecker","left":{"rows":4294967295u32,"cols":0,"data":[]},"right":{"rows":2,"cols":0,"data":[]}}),
                100
            )["status"],
            "unknown"
        );
        assert_eq!(
            invoke(json!({"op":"zeros","rows":0,"cols":3}), 3)["matrix"],
            json!({"rows":0,"cols":3,"data":[]})
        );
    }
}
