//! Complete integral homology with source-bound imported/publication replay.
use super::{normalforms as wire, resources};
use axeyum_cas::{
    homology::{SimplicialComplex, admitted},
    normalforms_admitted as native,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use wire::{
    Limits, WireMatrix, address_slots, charge, check_output, count, invalid, limited, native_error,
};
type Reply<T> = Result<T, Value>;
const SCHEMA: &str = "axeyum.integral_homology.v1";
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Source {
    maximal_simplices: Vec<Vec<u32>>,
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Smith {
    source: WireMatrix,
    left: WireMatrix,
    diagonal: WireMatrix,
    right: WireMatrix,
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Report {
    simplex_counts: Vec<String>,
    betti: Vec<String>,
    torsion: Vec<Vec<String>>,
    euler_characteristic: String,
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Receipt {
    schema: String,
    source: Source,
    max_dimension: u32,
    smith: Vec<Smith>,
    report: Report,
}
macro_rules! operations {
    ($( $name:ident => $text:literal { $( $field:ident : $ty:ty ),* } ),* $(,)?) => {
        #[derive(Debug, Deserialize)]
        #[serde(tag="op", deny_unknown_fields)]
        enum Operation { $( #[serde(rename=$text)] $name { $( $field: $ty ),* } ),* }
        const OPERATIONS: &[&str] = &[ $( $text ),* ];
    };
}
operations! {
    Capabilities => "capabilities" {},
    Homology => "homology" { source: Source },
    Check => "check" { certificate: Box<Receipt>, expected: Source },
}
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Request {
    #[serde(default)]
    limits: Limits,
    operation: Operation,
}
fn add(a: u64, b: u64) -> Reply<u64> {
    a.checked_add(b)
        .ok_or_else(|| limited("homology_size_overflow"))
}
fn mul(a: u64, b: u64) -> Reply<u64> {
    a.checked_mul(b)
        .ok_or_else(|| limited("homology_size_overflow"))
}
fn list<T>(n: usize, budget: &mut native::NormalformBudget) -> Reply<()> {
    let bytes = address_slots::<T>(n)?;
    charge(budget, add(count(n)?, 1)?, add(count(bytes)?, 32)?)
}
fn source_input(
    source: &Source,
    budget: &mut native::NormalformBudget,
) -> Reply<SimplicialComplex> {
    list::<Vec<usize>>(source.maximal_simplices.len(), budget)?;
    let mut maximal = Vec::with_capacity(source.maximal_simplices.len());
    for face in &source.maximal_simplices {
        list::<usize>(face.len(), budget)?;
        let mut vertices = Vec::with_capacity(face.len());
        for &vertex in face {
            vertices.push(usize::try_from(vertex).map_err(|_| limited("homology_address_space"))?);
        }
        maximal.push(vertices);
    }
    admitted::from_maximal_simplices(&maximal, budget).map_err(native_error)
}
fn source_copy(source: &Source, budget: &mut native::NormalformBudget) -> Reply<Source> {
    list::<Vec<u32>>(source.maximal_simplices.len(), budget)?;
    let mut maximal_simplices = Vec::with_capacity(source.maximal_simplices.len());
    for face in &source.maximal_simplices {
        list::<u32>(face.len(), budget)?;
        maximal_simplices.push(face.clone());
    }
    Ok(Source { maximal_simplices })
}
fn source_binding(
    expected: &SimplicialComplex,
    carried: &SimplicialComplex,
    budget: &mut native::NormalformBudget,
) -> Reply<()> {
    // Public count queries avoid allocating copies of the canonical face sets.
    // Fixed tree-query allowance covers every addressable BTree height.
    for complex in [expected, carried] {
        charge(budget, 128, 0)?;
        let dimension = complex.max_dimension();
        for degree in 0..=dimension {
            charge(budget, 128, 0)?;
            let faces = count(complex.count(degree))?;
            charge(budget, mul(faces, add(count(degree)?, 4)?)?, 0)?;
        }
    }
    if expected != carried {
        return Err(native_error(native::NormalformError::SourceMismatch));
    }
    Ok(())
}
fn natural(
    text: &str,
    outer: &resources::Limits,
    budget: &mut native::NormalformBudget,
) -> Reply<usize> {
    usize::try_from(wire::scalar(text, outer, budget)?)
        .map_err(|_| invalid("homology counts require target-sized nonnegative integers"))
}
fn report_input(
    report: &Report,
    outer: &resources::Limits,
    budget: &mut native::NormalformBudget,
) -> Reply<admitted::engine::HomologyReport> {
    list::<usize>(report.simplex_counts.len(), budget)?;
    let mut simplex_counts = Vec::with_capacity(report.simplex_counts.len());
    for n in &report.simplex_counts {
        simplex_counts.push(natural(n, outer, budget)?);
    }
    list::<usize>(report.betti.len(), budget)?;
    let mut betti = Vec::with_capacity(report.betti.len());
    for n in &report.betti {
        betti.push(natural(n, outer, budget)?);
    }
    list::<Vec<i128>>(report.torsion.len(), budget)?;
    let mut torsion = Vec::with_capacity(report.torsion.len());
    for factors in &report.torsion {
        list::<i128>(factors.len(), budget)?;
        let mut row = Vec::with_capacity(factors.len());
        for n in factors {
            row.push(wire::scalar(n, outer, budget)?);
        }
        torsion.push(row);
    }
    Ok(admitted::engine::HomologyReport {
        simplex_counts,
        betti,
        torsion,
        euler_characteristic: wire::scalar(&report.euler_characteristic, outer, budget)?,
    })
}
fn import_receipt(
    receipt: &Receipt,
    expected: &SimplicialComplex,
    outer: &resources::Limits,
    budget: &mut native::NormalformBudget,
) -> Reply<admitted::engine::HomologyCertificate> {
    if receipt.schema != SCHEMA {
        return Err(invalid("unsupported integral homology schema"));
    }
    charge(budget, 128, 0)?;
    let dimension = expected.max_dimension();
    population(
        dimension,
        usize::try_from(receipt.max_dimension).ok(),
        receipt.smith.len(),
        receipt.report.simplex_counts.len(),
        receipt.report.betti.len(),
        receipt.report.torsion.len(),
    )?;
    let complex = source_input(&receipt.source, budget)?;
    source_binding(expected, &complex, budget)?;
    list::<native::SmithCertificate>(receipt.smith.len(), budget)?;
    let mut smith = Vec::with_capacity(receipt.smith.len());
    for matrix in &receipt.smith {
        smith.push(native::SmithCertificate {
            source: wire::integer_input(&matrix.source, outer, budget)?,
            left: wire::integer_input(&matrix.left, outer, budget)?,
            diagonal: wire::integer_input(&matrix.diagonal, outer, budget)?,
            right: wire::integer_input(&matrix.right, outer, budget)?,
        });
    }
    let certificate = admitted::engine::HomologyCertificate {
        complex,
        max_dimension: dimension,
        smith,
        report: report_input(&receipt.report, outer, budget)?,
    };
    Ok(certificate)
}
fn population(
    dimension: usize,
    claimed: Option<usize>,
    smith: usize,
    counts: usize,
    betti: usize,
    torsion: usize,
) -> Reply<()> {
    let degrees = dimension
        .checked_add(1)
        .ok_or_else(|| limited("homology_address_space"))?;
    if claimed != Some(dimension)
        || Some(smith) != degrees.checked_add(1)
        || counts != degrees
        || betti != degrees
        || torsion != degrees
    {
        return Err(invalid(
            "homology receipt must carry the complete expected degree population",
        ));
    }
    Ok(())
}
fn verify(
    receipt: &Receipt,
    expected: &SimplicialComplex,
    outer: &resources::Limits,
    budget: &mut native::NormalformBudget,
) -> Reply<admitted::engine::HomologyReport> {
    let certificate = import_receipt(receipt, expected, outer, budget)?;
    certificate.verify(expected, budget).map_err(native_error)
}
fn report_output(
    report: &admitted::engine::HomologyReport,
    budget: &mut native::NormalformBudget,
) -> Reply<Report> {
    fn numbers<T: ToString>(
        values: &[T],
        budget: &mut native::NormalformBudget,
    ) -> Reply<Vec<String>> {
        list::<String>(values.len(), budget)?;
        charge(
            budget,
            mul(count(values.len())?, 40)?,
            mul(count(values.len())?, 64)?,
        )?;
        Ok(values.iter().map(ToString::to_string).collect())
    }
    let simplex_counts = numbers(&report.simplex_counts, budget)?;
    let betti = numbers(&report.betti, budget)?;
    list::<Vec<String>>(report.torsion.len(), budget)?;
    let mut torsion = Vec::with_capacity(report.torsion.len());
    for factors in &report.torsion {
        torsion.push(numbers(factors, budget)?);
    }
    charge(budget, 40, 64)?;
    Ok(Report {
        simplex_counts,
        betti,
        torsion,
        euler_characteristic: report.euler_characteristic.to_string(),
    })
}
fn native_projection_admission(
    certificate: &admitted::engine::HomologyCertificate,
    source: &Source,
    limits: &Limits,
    budget: &mut native::NormalformBudget,
) -> Reply<()> {
    // Conservative complete wire bound, admitted before receipt-string allocation.
    let mut bound = 8192u64;
    charge(budget, add(count(source.maximal_simplices.len())?, 1)?, 0)?;
    for face in &source.maximal_simplices {
        bound = add(bound, add(mul(count(face.len())?, 16)?, 64)?)?;
    }
    charge(budget, add(count(certificate.smith.len())?, 1)?, 0)?;
    for receipt in &certificate.smith {
        for matrix in [
            &receipt.source,
            &receipt.left,
            &receipt.diagonal,
            &receipt.right,
        ] {
            let cells = mul(count(matrix.rows())?, count(matrix.cols())?)?;
            bound = add(bound, add(mul(cells, 64)?, 512)?)?;
        }
    }
    bound = add(
        bound,
        mul(count(certificate.report.simplex_counts.len())?, 256)?,
    )?;
    for factors in &certificate.report.torsion {
        bound = add(bound, add(mul(count(factors.len())?, 64)?, 64)?)?;
    }
    check_output(bound, limits)?;
    charge(budget, 1, 8192)
}
fn produce(
    source: &Source,
    expected: &SimplicialComplex,
    limits: &Limits,
    budget: &mut native::NormalformBudget,
) -> Reply<Receipt> {
    let certificate = admitted::engine::homology(expected, budget).map_err(native_error)?;
    native_projection_admission(&certificate, source, limits, budget)?;
    let source = source_copy(source, budget)?;
    list::<Smith>(certificate.smith.len(), budget)?;
    let mut smith = Vec::with_capacity(certificate.smith.len());
    for receipt in &certificate.smith {
        smith.push(Smith {
            source: wire::output(&receipt.source, budget)?,
            left: wire::output(&receipt.left, budget)?,
            diagonal: wire::output(&receipt.diagonal, budget)?,
            right: wire::output(&receipt.right, budget)?,
        });
    }
    Ok(Receipt {
        schema: SCHEMA.into(),
        source,
        max_dimension: u32::try_from(certificate.max_dimension)
            .map_err(|_| limited("homology_address_space"))?,
        smith,
        report: report_output(&certificate.report, budget)?,
    })
}
fn projection_slots(receipt: &Receipt, budget: &mut native::NormalformBudget) -> Reply<u64> {
    // Bound JSON Value slots and escaped-free decimal payload before serde conversion.
    address_slots::<Value>(receipt.source.maximal_simplices.len())?;
    address_slots::<Value>(receipt.smith.len())?;
    address_slots::<Value>(receipt.report.simplex_counts.len())?;
    address_slots::<Value>(receipt.report.betti.len())?;
    address_slots::<Value>(receipt.report.torsion.len())?;
    let mut units = 128u64;
    charge(
        budget,
        add(count(receipt.source.maximal_simplices.len())?, 1)?,
        0,
    )?;
    for face in &receipt.source.maximal_simplices {
        address_slots::<Value>(face.len())?;
        units = add(units, add(count(face.len())?, 4)?)?;
    }
    charge(budget, add(count(receipt.smith.len())?, 1)?, 0)?;
    for smith in &receipt.smith {
        for matrix in [&smith.source, &smith.left, &smith.diagonal, &smith.right] {
            address_slots::<Value>(matrix.data.len())?;
            units = add(units, add(count(matrix.data.len())?, 16)?)?;
        }
    }
    units = add(units, mul(count(receipt.report.simplex_counts.len())?, 4)?)?;
    for factors in &receipt.report.torsion {
        address_slots::<Value>(factors.len())?;
        units = add(units, add(count(factors.len())?, 4)?)?;
    }
    let bytes = add(mul(units, 256)?, 8192)?;
    charge(budget, units, bytes)?;
    Ok(bytes)
}
fn operation(
    request: &Request,
    outer: &resources::Limits,
    budget: &mut native::NormalformBudget,
) -> Reply<Value> {
    if matches!(request.operation, Operation::Capabilities {}) {
        return Ok(
            json!({"status":"ok","operations":OPERATIONS,"certificate_schema":SCHEMA,"ring":"Z","homology":"unreduced","default_limits":Limits::default(),"effective_limits":request.limits,"assurance":"native full integral homology replay; not kernel admission","resource_scope":"one cumulative allowance spans source expansion, integer transforms, native checking, wire import/publication replay and projection; outer input-byte cap bounds raw JSON"}),
        );
    }
    check_output(8192, &request.limits)?;
    let (receipt, produced, expected) = match &request.operation {
        Operation::Capabilities {} => return Err(invalid("capability dispatch did not return")),
        Operation::Homology { source } => {
            let expected = source_input(source, budget)?;
            (
                Some(produce(source, &expected, &request.limits, budget)?),
                true,
                expected,
            )
        }
        Operation::Check { expected, .. } => (None, false, source_input(expected, budget)?),
    };
    let receipt = match (&receipt, &request.operation) {
        (Some(receipt), _) => receipt,
        (None, Operation::Check { certificate, .. }) => certificate,
        _ => return Err(invalid("missing homology receipt")),
    };
    let report = verify(receipt, &expected, outer, budget)?;
    let report = report_output(&report, budget)?;
    let bound = projection_slots(receipt, budget)?;
    check_output(bound, &request.limits)?;
    let usage = budget.usage();
    let mut result = json!({"status":if produced {"certified"} else {"verified"},"assurance":"native_integral_homology_receipt_rechecked","claim_scope":"complete_unreduced_integral_simplicial_homology","kernel_admitted":false,"ring":"Z","report":report,"usage":{"work":usage.work.to_string(),"coefficients":usage.coefficients.to_string(),"storage_bytes":usage.storage_bytes.to_string(),"iterations":usage.iterations.to_string()}});
    if produced {
        result["certificate"] =
            serde_json::to_value(receipt).map_err(|_| invalid("homology projection failed"))?;
    }
    Ok(result)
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
    fn call(operation: Value, limits: Value) -> Value {
        serde_json::from_str(&super::super::cas_json(
            &json!({"op":"integral_homology","request":{"operation":operation,"limits":limits}})
                .to_string(),
        ))
        .unwrap()
    }
    fn point(label: u32) -> Value {
        json!({"maximal_simplices":[[label]]})
    }
    #[test]
    fn ordinary_sources_have_known_reports_and_genuine_replay() {
        for (source, betti, euler) in [
            (json!({"maximal_simplices":[]}), json!(["0"]), "0"),
            (point(7), json!(["1"]), "1"),
            (
                json!({"maximal_simplices":[[0,1],[1,2],[0,2]]}),
                json!(["1", "1"]),
                "0",
            ),
        ] {
            let result = call(json!({"op":"homology","source":source}), json!({}));
            assert_eq!(result["status"], "certified", "{result}");
            assert_eq!(result["report"]["betti"], betti);
            assert_eq!(result["report"]["euler_characteristic"], euler);
            assert_eq!(result["kernel_admitted"], false);
            let checked = call(
                json!({"op":"check","certificate":result["certificate"],"expected":source}),
                json!({}),
            );
            assert_eq!(checked["status"], "verified", "{checked}");
        }
    }
    #[test]
    fn unchanged_genuine_receipt_binds_complete_expected_source() {
        let result = call(json!({"op":"homology","source":point(7)}), json!({}));
        assert_eq!(result["status"], "certified", "{result}");
        for expected in [point(8), json!({"maximal_simplices":[[7,8]]})] {
            let checked = call(
                json!({"op":"check","certificate":result["certificate"],"expected":expected}),
                json!({}),
            );
            assert_eq!(checked["status"], "error", "{checked}");
        }
    }
    #[test]
    fn shared_quota_refusal_has_positive_controls() {
        for limits in [
            json!({"work":"0"}),
            json!({"storage_bytes":"0"}),
            json!({"coefficients":"0"}),
            json!({"output_bytes":0}),
        ] {
            let result = call(json!({"op":"homology","source":point(1)}), limits);
            assert_eq!(result["status"], "unknown", "{result}");
            assert!(result.get("certificate").is_none());
        }
        assert_eq!(
            call(json!({"op":"homology","source":point(1)}), json!({}))["status"],
            "certified"
        );
    }
    #[test]
    fn discovery_and_canonical_source_semantics_are_explicit() {
        let result = call(json!({"op":"capabilities"}), json!({}));
        assert_eq!(
            result["operations"],
            json!(["capabilities", "homology", "check"])
        );
        assert_eq!(result["ring"], "Z");
        let result = call(
            json!({"op":"homology","source":{"maximal_simplices":[[2,1,1]]}}),
            json!({}),
        );
        assert_eq!(result["status"], "certified", "{result}");
        let checked = call(
            json!({"op":"check","certificate":result["certificate"],"expected":{"maximal_simplices":[[1,2]]}}),
            json!({}),
        );
        assert_eq!(checked["status"], "verified", "{checked}");
    }
    fn budget() -> native::NormalformBudget {
        native::NormalformBudget::new(native::NormalformLimits::default())
    }
    #[test]
    fn early_source_binding_is_an_ordinary_complex_question() {
        let source = Source {
            maximal_simplices: vec![vec![7]],
        };
        let expected = source_input(&source, &mut budget()).unwrap();
        let other = source_input(
            &Source {
                maximal_simplices: vec![vec![8]],
            },
            &mut budget(),
        )
        .unwrap();
        assert!(source_binding(&expected, &expected, &mut budget()).is_ok());
        assert!(source_binding(&expected, &other, &mut budget()).is_err());
    }
    #[test]
    fn complete_population_is_an_ordinary_shape_question() {
        assert!(population(1, Some(1), 3, 2, 2, 2).is_ok());
        for (claimed, smith, counts, betti, torsion) in [
            (Some(0), 3, 2, 2, 2),
            (Some(1), 2, 2, 2, 2),
            (Some(1), 3, 1, 2, 2),
            (Some(1), 3, 2, 1, 2),
            (Some(1), 3, 2, 2, 1),
        ] {
            assert!(population(1, claimed, smith, counts, betti, torsion).is_err());
        }
    }
    #[test]
    fn source_copy_admits_outer_and_vertex_payloads() {
        let source = Source {
            maximal_simplices: vec![vec![7]],
        };
        let empty = Source {
            maximal_simplices: Vec::new(),
        };
        let mut outer_only = budget();
        assert!(source_copy(&empty, &mut outer_only).is_ok());
        let mut zero = native::NormalformBudget::new(native::NormalformLimits {
            storage_bytes: 0,
            ..native::NormalformLimits::default()
        });
        assert!(source_copy(&empty, &mut zero).is_err());

        // The empty source accounts only for the outer list. Adding one row
        // needs its actual typed header before any vertex payload can fit.
        let outer_with_one_header =
            outer_only.usage().storage_bytes + u64::try_from(size_of::<Vec<u32>>()).unwrap();
        let mut low = native::NormalformBudget::new(native::NormalformLimits {
            storage_bytes: outer_with_one_header,
            ..native::NormalformLimits::default()
        });
        assert!(source_copy(&source, &mut low).is_err());
        assert!(source_copy(&source, &mut budget()).is_ok());
    }
    #[test]
    fn genuine_receipt_projection_spends_its_allowance() {
        let source = Source {
            maximal_simplices: vec![vec![7]],
        };
        let expected = source_input(&source, &mut budget()).unwrap();
        let receipt = produce(&source, &expected, &Limits::default(), &mut budget()).unwrap();
        assert!(projection_slots(&receipt, &mut budget()).is_ok());
        let mut low = native::NormalformBudget::new(native::NormalformLimits {
            storage_bytes: 0,
            ..native::NormalformLimits::default()
        });
        assert!(projection_slots(&receipt, &mut low).is_err());
    }
    #[test]
    fn genuine_import_requires_full_native_replay_after_conversion() {
        let source = Source {
            maximal_simplices: vec![vec![7]],
        };
        let expected = source_input(&source, &mut budget()).unwrap();
        let receipt = produce(&source, &expected, &Limits::default(), &mut budget()).unwrap();
        let outer = resources::Limits::default();
        let mut measured = budget();
        import_receipt(&receipt, &expected, &outer, &mut measured).unwrap();
        let mut low = native::NormalformBudget::new(native::NormalformLimits {
            work: measured.usage().work,
            ..native::NormalformLimits::default()
        });
        assert!(verify(&receipt, &expected, &outer, &mut low).is_err());
        assert!(verify(&receipt, &expected, &outer, &mut budget()).is_ok());
    }
}
