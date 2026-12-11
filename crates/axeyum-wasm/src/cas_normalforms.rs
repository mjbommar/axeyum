//! Source-bound integer normal-form receipts with cumulative native/wire admission.
use super::{CasExpr, resources};
use axeyum_cas::{Matrix, normalforms_admitted as native};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

const SCHEMA: &str = "axeyum.integer_normal_forms.v1";
const ENVELOPE: u64 = 4096;
type Reply<T> = Result<T, Value>;
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct WireMatrix {
    pub(super) rows: u32,
    pub(super) cols: u32,
    pub(super) data: Vec<String>,
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum Claim {
    Smith {
        source: WireMatrix,
        left: WireMatrix,
        diagonal: WireMatrix,
        right: WireMatrix,
    },
    Hermite {
        source: WireMatrix,
        left: WireMatrix,
        hermite: WireMatrix,
    },
}
impl Claim {
    fn matrices(&self) -> Vec<&WireMatrix> {
        match self {
            Self::Smith {
                source,
                left,
                diagonal,
                right,
            } => vec![source, left, diagonal, right],
            Self::Hermite {
                source,
                left,
                hermite,
            } => vec![source, left, hermite],
        }
    }
    fn source(&self) -> &WireMatrix {
        match self {
            Self::Smith { source, .. } | Self::Hermite { source, .. } => source,
        }
    }
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Receipt {
    schema: String,
    claim: Claim,
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub(super) struct Limits {
    pub(super) work: String,
    pub(super) coefficients: String,
    pub(super) storage_bytes: String,
    pub(super) iterations: String,
    pub(super) output_bytes: u32,
}
impl Default for Limits {
    fn default() -> Self {
        let limits = native::NormalformLimits::default();
        Self {
            work: limits.work.to_string(),
            coefficients: limits.coefficients.to_string(),
            storage_bytes: limits.storage_bytes.to_string(),
            iterations: limits.iterations.to_string(),
            output_bytes: 4 * 1024 * 1024,
        }
    }
}
impl Limits {
    pub(super) fn native(&self) -> Reply<native::NormalformLimits> {
        let parse = |text: &str| {
            if text.is_empty() || text.len() > 20 || !text.bytes().all(|b| b.is_ascii_digit()) {
                return Err(invalid("normal-form limits require u64 decimal strings"));
            }
            text.parse::<u64>()
                .map_err(|_| invalid("normal-form limit exceeds u64"))
        };
        Ok(native::NormalformLimits {
            work: parse(&self.work)?,
            coefficients: parse(&self.coefficients)?,
            storage_bytes: parse(&self.storage_bytes)?,
            iterations: parse(&self.iterations)?,
        })
    }
}
macro_rules! operations {
    ($( $name:ident => $wire:literal { $( $field:ident : $ty:ty ),* $(,)? } ),* $(,)?) => {
        #[derive(Debug, Deserialize)]
        #[serde(tag = "op", deny_unknown_fields)]
        enum Operation { $( #[serde(rename = $wire)] $name { $( $field: $ty ),* } ),* }
        const OPERATIONS: &[&str] = &[ $( $wire ),* ];
    };
}
operations! {
    Capabilities => "capabilities" {},
    SmithNormalForm => "smith_normal_form" { source: WireMatrix },
    HermiteNormalForm => "hermite_normal_form" { source: WireMatrix },
    Check => "check" { certificate: Box<Receipt>, expected: WireMatrix },
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Request {
    #[serde(default)]
    limits: Limits,
    operation: Operation,
}
pub(super) fn limited(reason: &'static str) -> Value {
    json!({"status":"unknown","reason":reason})
}
pub(super) fn invalid(detail: &str) -> Value {
    json!({"status":"error","detail":detail})
}
pub(super) fn native_error(error: native::NormalformError) -> Value {
    use native::{NormalformError as E, NormalformLimit as L};
    match error {
        E::Limit(limit) => limited(match limit {
            L::Work => "normalform_work_budget",
            L::Coefficients => "normalform_coefficient_budget",
            L::Storage => "normalform_storage_budget",
            L::Iterations => "normalform_iteration_budget",
            L::AddressSpace => "normalform_address_space",
        }),
        E::WideInput => limited("normalform_machine_input_domain"),
        E::Arithmetic => limited("normalform_machine_arithmetic_declined"),
        E::SourceMismatch | E::InvalidCertificate => {
            json!({"status":"error","reason":"normalform_certificate_rejected","detail":format!("{error:?}")})
        }
        E::NonInteger => invalid("normal forms require integer entries"),
        E::InvalidShape => invalid("normal-form matrix shape is invalid"),
    }
}
pub(super) fn address_slots<T>(count: usize) -> Reply<usize> {
    count
        .checked_mul(size_of::<T>())
        .filter(|&bytes| bytes <= isize::MAX as usize)
        .ok_or_else(|| limited("normalform_address_space"))
}

pub(super) fn count(value: usize) -> Reply<u64> {
    u64::try_from(value).map_err(|_| limited("normalform_address_space"))
}
pub(super) fn charge(budget: &mut native::NormalformBudget, work: u64, bytes: u64) -> Reply<()> {
    budget.admit_conversion(work, bytes).map_err(native_error)
}
pub(super) fn scalar(
    text: &str,
    outer: &resources::Limits,
    budget: &mut native::NormalformBudget,
) -> Reply<i128> {
    let bytes = count(text.len())?;
    let work = bytes
        .checked_mul(8)
        .and_then(|n| n.checked_add(8))
        .ok_or_else(|| limited("normalform_work_budget"))?;
    charge(
        budget,
        work,
        bytes
            .checked_add(64)
            .ok_or_else(|| limited("normalform_storage_budget"))?,
    )?;
    if text.len() > 40 {
        return Err(limited("normalform_integer_range"));
    }
    let digits = text
        .strip_prefix('-')
        .or_else(|| text.strip_prefix('+'))
        .unwrap_or(text);
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return Err(invalid(
            "normal-form entries require signed decimal integer strings",
        ));
    }
    resources::literal(text, outer).map_err(|e| e.response())?;
    text.parse::<i128>()
        .map_err(|_| limited("normalform_integer_range"))
}
fn input(
    matrix: &WireMatrix,
    outer: &resources::Limits,
    budget: &mut native::NormalformBudget,
) -> Reply<Matrix> {
    let cells = u64::from(matrix.rows) * u64::from(matrix.cols);
    if count(matrix.data.len())? != cells {
        return Err(invalid(
            "matrix data must contain rows * cols integer strings",
        ));
    }
    let rows = usize::try_from(matrix.rows).map_err(|_| limited("normalform_address_space"))?;
    let cols = usize::try_from(matrix.cols).map_err(|_| limited("normalform_address_space"))?;
    budget.admit_matrix(rows, cols).map_err(native_error)?;
    address_slots::<CasExpr>(matrix.data.len())?;
    let bytes = cells
        .checked_mul(count(size_of::<CasExpr>())?)
        .and_then(|n| n.checked_add(count(size_of::<Matrix>()).ok()?))
        .ok_or_else(|| limited("normalform_storage_budget"))?;
    charge(budget, cells, bytes)?;
    let mut data = Vec::with_capacity(matrix.data.len());
    for text in &matrix.data {
        data.push(CasExpr::int(scalar(text, outer, budget)?));
    }
    Matrix::new(rows, cols, data).ok_or_else(|| invalid("invalid integer matrix shape"))
}
pub(super) fn integer_input(
    matrix: &WireMatrix,
    outer: &resources::Limits,
    budget: &mut native::NormalformBudget,
) -> Reply<native::IntegerMatrix> {
    let matrix = input(matrix, outer, budget)?;
    budget.read_matrix(&matrix).map_err(native_error)
}
fn bound_source(
    matrix: &WireMatrix,
    expected: &Matrix,
    outer: &resources::Limits,
    budget: &mut native::NormalformBudget,
) -> Reply<native::IntegerMatrix> {
    let source = integer_input(matrix, outer, budget)?;
    native::bind_source(expected, &source, budget).map_err(native_error)?;
    Ok(source)
}

pub(super) fn check_output(bytes: u64, limits: &Limits) -> Reply<()> {
    let length = usize::try_from(bytes).map_err(|_| limited("normalform_address_space"))?;
    address_slots::<u8>(length)?;
    if bytes > u64::from(limits.output_bytes) {
        return Err(limited("normalform_output_budget"));
    }
    Ok(())
}
pub(super) fn native_output_admission(
    matrices: &[&native::IntegerMatrix],
    limits: &Limits,
    budget: &mut native::NormalformBudget,
) -> Reply<()> {
    let mut bytes = ENVELOPE;
    for matrix in matrices {
        let cells = count(matrix.rows())?
            .checked_mul(count(matrix.cols())?)
            .ok_or_else(|| limited("normalform_address_space"))?;
        charge(
            budget,
            cells
                .checked_mul(8)
                .ok_or_else(|| limited("normalform_work_budget"))?,
            0,
        )?;
        bytes = bytes
            .checked_add(128)
            .ok_or_else(|| limited("normalform_output_budget"))?;
        for row in matrix.data() {
            for &value in row {
                let magnitude = value.unsigned_abs();
                let digits = if magnitude == 0 {
                    1
                } else {
                    u64::from(magnitude.ilog10()) + 1
                };
                bytes = bytes
                    .checked_add(digits + u64::from(value < 0) + 3)
                    .ok_or_else(|| limited("normalform_output_budget"))?;
            }
        }
    }
    check_output(bytes, limits)?;
    charge(budget, 1, ENVELOPE)
}
pub(super) fn output(
    matrix: &native::IntegerMatrix,
    budget: &mut native::NormalformBudget,
) -> Reply<WireMatrix> {
    let rows = u32::try_from(matrix.rows()).map_err(|_| limited("normalform_address_space"))?;
    let cols = u32::try_from(matrix.cols()).map_err(|_| limited("normalform_address_space"))?;
    budget
        .admit_matrix(matrix.rows(), matrix.cols())
        .map_err(native_error)?;
    let cells = u64::from(rows) * u64::from(cols);
    let bytes = cells
        .checked_mul(104)
        .and_then(|n| n.checked_add(128))
        .ok_or_else(|| limited("normalform_storage_budget"))?;
    charge(budget, cells, bytes)?;
    let size = usize::try_from(cells).map_err(|_| limited("normalform_address_space"))?;
    address_slots::<String>(size)?;
    let mut data = Vec::with_capacity(size);
    for row in matrix.data() {
        for value in row {
            data.push(value.to_string());
        }
    }
    Ok(WireMatrix { rows, cols, data })
}
fn produce(
    source: &Matrix,
    smith: bool,
    limits: &Limits,
    budget: &mut native::NormalformBudget,
) -> Reply<Receipt> {
    let claim = if smith {
        let native = native::smith_normal_form(source, budget).map_err(native_error)?;
        native_output_admission(
            &[
                &native.source,
                &native.left,
                &native.diagonal,
                &native.right,
            ],
            limits,
            budget,
        )?;
        Claim::Smith {
            source: output(&native.source, budget)?,
            left: output(&native.left, budget)?,
            diagonal: output(&native.diagonal, budget)?,
            right: output(&native.right, budget)?,
        }
    } else {
        let native = native::hermite_normal_form(source, budget).map_err(native_error)?;
        native_output_admission(
            &[&native.source, &native.left, &native.hermite],
            limits,
            budget,
        )?;
        Claim::Hermite {
            source: output(&native.source, budget)?,
            left: output(&native.left, budget)?,
            hermite: output(&native.hermite, budget)?,
        }
    };
    Ok(Receipt {
        schema: SCHEMA.into(),
        claim,
    })
}
fn verify_receipt(
    receipt: &Receipt,
    expected: &Matrix,
    outer: &resources::Limits,
    budget: &mut native::NormalformBudget,
) -> Reply<()> {
    if receipt.schema != SCHEMA {
        return Err(invalid("unsupported integer normal-form receipt schema"));
    }
    match &receipt.claim {
        Claim::Smith {
            source,
            left,
            diagonal,
            right,
        } => {
            let certificate = native::SmithCertificate {
                source: bound_source(source, expected, outer, budget)?,
                left: integer_input(left, outer, budget)?,
                diagonal: integer_input(diagonal, outer, budget)?,
                right: integer_input(right, outer, budget)?,
            };
            certificate.verify(expected, budget).map_err(native_error)
        }
        Claim::Hermite {
            source,
            left,
            hermite,
        } => {
            let certificate = native::HermiteCertificate {
                source: bound_source(source, expected, outer, budget)?,
                left: integer_input(left, outer, budget)?,
                hermite: integer_input(hermite, outer, budget)?,
            };
            certificate.verify(expected, budget).map_err(native_error)
        }
    }
}
fn finish(
    receipt: &Receipt,
    produced: bool,
    limits: &Limits,
    budget: &mut native::NormalformBudget,
) -> Reply<Value> {
    let mut bound = ENVELOPE;
    let mut allocation = ENVELOPE;
    if produced {
        // Four borrowed handles at most; the reservation precedes their list allocation.
        charge(budget, 4, 128)?;
        for matrix in receipt.claim.matrices() {
            address_slots::<Value>(matrix.data.len())?;
            charge(budget, count(matrix.data.len())?, 0)?;
            bound = bound
                .checked_add(128)
                .ok_or_else(|| limited("normalform_output_budget"))?;
            for text in &matrix.data {
                bound = bound
                    .checked_add(count(text.len())? + 3)
                    .ok_or_else(|| limited("normalform_output_budget"))?;
            }
            allocation = count(matrix.data.len())?
                .checked_mul(192)
                .and_then(|n| n.checked_add(2048))
                .and_then(|n| allocation.checked_add(n))
                .ok_or_else(|| limited("normalform_storage_budget"))?;
        }
    }
    check_output(bound, limits)?;
    charge(budget, 1, allocation)?;
    let used = budget.usage();
    let scope = match &receipt.claim {
        Claim::Smith { .. } => "integer_matrix_smith_normal_form",
        Claim::Hermite { .. } => "integer_matrix_row_hermite_normal_form",
    };
    let source = receipt.claim.source();
    let mut result = json!({"status":if produced {"certified"}else{"verified"},"assurance":"native_integer_normal_form_receipt_rechecked","claim_scope":scope,"kernel_admitted":false,"rows":source.rows,"cols":source.cols,"usage":{"work":used.work.to_string(),"coefficients":used.coefficients.to_string(),"storage_bytes":used.storage_bytes.to_string(),"iterations":used.iterations.to_string()}});
    if produced {
        result["certificate"] = serde_json::to_value(receipt)
            .map_err(|_| invalid("integer receipt projection failed"))?;
    }
    Ok(result)
}
fn finish_verified(
    receipt: &Receipt,
    expected: &Matrix,
    produced: bool,
    limits: &Limits,
    outer: &resources::Limits,
    budget: &mut native::NormalformBudget,
) -> Reply<Value> {
    verify_receipt(receipt, expected, outer, budget)?;
    finish(receipt, produced, limits, budget)
}
fn operation(
    request: &Request,
    outer: &resources::Limits,
    budget: &mut native::NormalformBudget,
) -> Reply<Value> {
    if matches!(&request.operation, Operation::Capabilities {}) {
        return Ok(
            json!({"status":"ok","operations":OPERATIONS,"certificate_schema":SCHEMA,"default_limits":Limits::default(),"effective_limits":request.limits,"integer_encoding":"signed i128 decimal strings, at most 40 raw bytes; canonical outputs","assurance":"native integer replay; not kernel admission","resource_scope":"one allowance spans typed wire conversion, production, imported/publication replay and projection; outer CAS input-byte limits bound raw JSON parsing","output_scope":"conservative mathematical-result JSON-size admission; diagnostics follow the outer response contract"}),
        );
    }
    check_output(ENVELOPE, &request.limits)?;
    match &request.operation {
        Operation::Capabilities {} => Err(invalid("capability dispatch did not return")),
        Operation::SmithNormalForm { source } | Operation::HermiteNormalForm { source } => {
            let source = input(source, outer, budget)?;
            let smith = matches!(&request.operation, Operation::SmithNormalForm { .. });
            let receipt = produce(&source, smith, &request.limits, budget)?;
            finish_verified(&receipt, &source, true, &request.limits, outer, budget)
        }
        Operation::Check {
            certificate,
            expected,
        } => {
            let expected = input(expected, outer, budget)?;
            finish_verified(
                certificate,
                &expected,
                false,
                &request.limits,
                outer,
                budget,
            )
        }
    }
}
pub(super) fn run(request: Request, outer: &resources::Limits) -> Value {
    let limits = match request.limits.native() {
        Ok(limits) => limits,
        Err(error) => return error,
    };
    let mut budget = native::NormalformBudget::new(limits);
    match operation(&request, outer, &mut budget) {
        Ok(value) | Err(value) => value,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn wire() -> Value {
        json!({"rows":2,"cols":2,"data":["4","6","2","8"]})
    }
    fn source() -> Matrix {
        Matrix::new(2, 2, [4, 6, 2, 8].into_iter().map(CasExpr::int).collect()).unwrap()
    }
    fn budget() -> native::NormalformBudget {
        native::NormalformBudget::new(native::NormalformLimits::default())
    }
    fn call(operation: Value, limits: Value) -> Value {
        serde_json::from_str(&super::super::cas_json(
            &json!({"op":"integer_normal_forms","request":{"operation":operation,"limits":limits}})
                .to_string(),
        ))
        .unwrap()
    }
    fn produced(operation: &str) -> Value {
        let result = call(json!({"op":operation,"source":wire()}), json!({}));
        assert_eq!(result["status"], "certified", "{result}");
        result
    }
    #[test]
    fn discovery_exposes_both_producers_checker_and_exact_limits() {
        let result = call(
            json!({"op":"capabilities"}),
            json!({"work":"18446744073709551615"}),
        );
        assert_eq!(result["status"], "ok");
        assert_eq!(
            result["operations"],
            json!([
                "capabilities",
                "smith_normal_form",
                "hermite_normal_form",
                "check"
            ])
        );
        assert_eq!(result["effective_limits"]["work"], "18446744073709551615");
        for limits in [
            json!({"typo":1}),
            json!({"work":1}),
            json!({"work":"18446744073709551616"}),
        ] {
            assert_eq!(
                call(json!({"op":"capabilities"}), limits)["status"],
                "error"
            );
        }
    }
    #[test]
    fn both_produced_receipts_round_trip_through_imported_replay() {
        for operation in ["smith_normal_form", "hermite_normal_form"] {
            let result = produced(operation);
            assert_eq!(result["kernel_admitted"], false);
            let checked = call(
                json!({"op":"check","certificate":result["certificate"],"expected":wire()}),
                json!({}),
            );
            assert_eq!(checked["status"], "verified", "{checked}");
            assert_eq!(checked["kernel_admitted"], false);
            assert!(checked.get("certificate").is_none());
            let field = if operation == "smith_normal_form" {
                "diagonal"
            } else {
                "hermite"
            };
            let expected = if field == "diagonal" {
                json!(["2", "0", "0", "10"])
            } else {
                json!(["2", "8", "0", "10"])
            };
            assert_eq!(result["certificate"]["claim"][field]["data"], expected);
        }
    }
    #[test]
    fn unchanged_genuine_receipts_reject_an_independent_expected_source() {
        for operation in ["smith_normal_form", "hermite_normal_form"] {
            let result = produced(operation);
            let other = json!({"rows":2,"cols":2,"data":["4","6","2","9"]});
            let checked = call(
                json!({"op":"check","certificate":result["certificate"],"expected":other}),
                json!({}),
            );
            assert_eq!(checked["status"], "error");
            assert_eq!(checked["reason"], "normalform_certificate_rejected");
            assert_eq!(checked["detail"], "SourceMismatch");
        }
    }
    #[test]
    fn zero_axes_preserve_shape_through_both_wire_receipts() {
        for (rows, cols) in [(0, 0), (0, 3), (3, 0)] {
            for operation in ["smith_normal_form", "hermite_normal_form"] {
                let source = json!({"rows":rows,"cols":cols,"data":[]});
                let result = call(json!({"op":operation,"source":source}), json!({}));
                assert_eq!(result["status"], "certified", "{result}");
                assert_eq!(
                    (result["rows"].as_u64(), result["cols"].as_u64()),
                    (Some(rows), Some(cols))
                );
                assert_eq!(
                    call(
                        json!({"op":"check","certificate":result["certificate"],"expected":source}),
                        json!({})
                    )["status"],
                    "verified"
                );
            }
        }
    }
    #[test]
    fn resource_refusals_carry_no_partial_certificate() {
        for limits in [
            json!({"work":"0"}),
            json!({"coefficients":"0"}),
            json!({"storage_bytes":"0"}),
            json!({"iterations":"0"}),
            json!({"output_bytes":0}),
        ] {
            let result = call(json!({"op":"smith_normal_form","source":wire()}), limits);
            assert_eq!(result["status"], "unknown", "{result}");
            assert!(result.get("certificate").is_none());
        }
        produced("smith_normal_form");
    }
    #[test]
    fn scalar_admission_precedes_scanning_and_parsing() {
        let mut starved = native::NormalformBudget::new(native::NormalformLimits {
            work: 0,
            ..native::NormalformLimits::default()
        });
        let error = scalar("3", &resources::Limits::default(), &mut starved).unwrap_err();
        assert_eq!(error["reason"], "normalform_work_budget");
        assert_eq!(
            scalar("3", &resources::Limits::default(), &mut budget()).unwrap(),
            3
        );
    }
    #[test]
    fn publication_and_import_need_replay_before_projection() {
        let limits = Limits::default();
        let outer = resources::Limits::default();
        let source = source();
        let receipt = produce(&source, true, &limits, &mut budget()).unwrap();
        let mut output_only = budget();
        finish(&receipt, true, &limits, &mut output_only).unwrap();
        let mut insufficient = native::NormalformBudget::new(native::NormalformLimits {
            work: output_only.usage().work,
            ..native::NormalformLimits::default()
        });
        let error = finish_verified(&receipt, &source, true, &limits, &outer, &mut insufficient)
            .unwrap_err();
        assert_eq!(error["reason"], "normalform_work_budget");
        assert_eq!(
            finish_verified(&receipt, &source, true, &limits, &outer, &mut budget()).unwrap()["status"],
            "certified"
        );
        assert_eq!(
            finish_verified(&receipt, &source, false, &limits, &outer, &mut budget()).unwrap()["status"],
            "verified"
        );
    }
    #[test]
    fn output_admission_precedes_receipt_and_json_growth() {
        let limits = Limits {
            output_bytes: 0,
            ..Limits::default()
        };
        for smith in [true, false] {
            let error = produce(&source(), smith, &limits, &mut budget()).unwrap_err();
            assert_eq!(error["reason"], "normalform_output_budget");
        }
        let receipt = produce(&source(), true, &Limits::default(), &mut budget()).unwrap();
        assert_eq!(
            finish(&receipt, true, &limits, &mut budget()).unwrap_err()["reason"],
            "normalform_output_budget"
        );
        finish(&receipt, true, &Limits::default(), &mut budget()).unwrap();
    }
    #[test]
    fn typed_vector_addressability_precedes_allocation() {
        for result in [
            address_slots::<CasExpr>(usize::MAX),
            address_slots::<String>(usize::MAX),
            address_slots::<Value>(usize::MAX),
        ] {
            assert_eq!(result.unwrap_err()["reason"], "normalform_address_space");
        }
        let over = (isize::MAX as usize) / size_of::<CasExpr>() + 1;
        assert_eq!(
            address_slots::<CasExpr>(over).unwrap_err()["reason"],
            "normalform_address_space"
        );
        assert_eq!(address_slots::<CasExpr>(1).unwrap(), size_of::<CasExpr>());
    }

    #[test]
    fn wire_matrix_projection_admits_cells_before_copying() {
        let integer = budget().read_matrix(&source()).unwrap();
        let mut starved = native::NormalformBudget::new(native::NormalformLimits {
            coefficients: 0,
            ..native::NormalformLimits::default()
        });
        assert_eq!(
            output(&integer, &mut starved).unwrap_err()["reason"],
            "normalform_coefficient_budget"
        );
        assert_eq!(
            output(&integer, &mut budget()).unwrap().data,
            ["4", "6", "2", "8"]
        );
    }
}
