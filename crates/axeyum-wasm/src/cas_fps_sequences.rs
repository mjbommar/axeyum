//! Finite-prefix sequence producers and complete native certificate replay.
use super::{
    Budget, Certificate as CoreCertificate, Fault, Fraction, Limits, Reply, invalid, log,
    magnitude, product, resources, sum, unknown, wire_fraction,
};
use axeyum_arith::big::{BigRational, One};
use axeyum_cas::fps::{
    self, PRecursiveCertificate, PRecursiveDecline, RationalGeneratingFunction,
    RecurrenceCertificate,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Request {
    #[serde(default)]
    limits: Limits,
    operation: Operation,
}
#[derive(Debug, Deserialize, Serialize)]
#[serde(untagged)]
enum Certificate {
    Core(CoreCertificate),
    Extra(ExtraCertificate),
}
#[derive(Debug, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum ExtraCertificate {
    PRecursive {
        coefficients: Vec<Vec<Fraction>>,
        terms: Vec<Fraction>,
        order: u32,
        degree: u32,
        terms_fitted: u32,
    },
    GeneratingFunction {
        numerator: Vec<Fraction>,
        denominator: Vec<Fraction>,
        terms: Vec<Fraction>,
        expansion: CoreCertificate,
    },
}
macro_rules! operations {
    ($( $name:ident => $wire:literal { $( $field:ident : $ty:ty ),* } ),* $(,)?) => {
        #[derive(Debug,Deserialize)]
        #[serde(tag="op",deny_unknown_fields)]
        enum Operation {$(#[serde(rename=$wire)] $name {$( $field:$ty ),*}),*}
        const OPERATIONS:&[&str]=&[$($wire),*];
    };
}
operations! {
    Capabilities => "capabilities" {},
    GuessLinear => "guess_linear_recurrence" { terms:Vec<Fraction> },
    GeneratingFunction => "rational_generating_function" { recurrence:CoreCertificate },
    GuessPolynomial => "guess_p_recursive" { terms:Vec<Fraction>, max_order:u32, max_degree:u32 },
    Check => "check" { certificate:Certificate },
}
fn p_wire(c: &PRecursiveCertificate) -> ExtraCertificate {
    ExtraCertificate::PRecursive {
        coefficients: c
            .coefficients
            .iter()
            .map(|p| p.iter().map(wire_fraction).collect())
            .collect(),
        terms: c.terms.iter().map(wire_fraction).collect(),
        order: c.order as u32,
        degree: c.degree as u32,
        terms_fitted: c.terms_fitted as u32,
    }
}
fn g_wire(g: &RationalGeneratingFunction) -> ExtraCertificate {
    ExtraCertificate::GeneratingFunction {
        numerator: g.numerator.iter().map(wire_fraction).collect(),
        denominator: g.denominator.iter().map(wire_fraction).collect(),
        terms: g.terms.iter().map(wire_fraction).collect(),
        expansion: CoreCertificate::from(&g.expansion),
    }
}
fn bound_terms(actual: &[BigRational], declared: usize, expected: &[BigRational]) -> Reply<()> {
    if actual != expected || declared != expected.len() {
        return Err(Fault(
            json!({"status":"error","detail":"native sequence certificate describes a different term population"}),
        ));
    }
    Ok(())
}
fn verify_polynomial(c: &PRecursiveCertificate, b: &mut Budget<'_>) -> Reply<bool> {
    b.order(c.order)?;
    b.order(c.degree)?;
    let count = c.terms.len() as u64;
    if count > 0 {
        b.order(c.terms.len() - 1)?;
    }
    let mut width = magnitude(&c.terms)?;
    let mut coefficients = 0;
    let mut max_length = 0;
    for poly in &c.coefficients {
        width = sum(width, magnitude(poly)?)?;
        coefficients = sum(coefficients, poly.len() as u64)?;
        max_length = max_length.max(poly.len() as u64);
    }
    let visits = sum(
        c.coefficients.len() as u64,
        product(count, sum(coefficients, 1)?)?,
    )?;
    b.work(
        visits,
        product(4, sum(width, product(max_length, log(count))?)?)?,
    )?;
    Ok(c.verify().is_ok())
}
fn verify_generating(g: &RationalGeneratingFunction, b: &mut Budget<'_>) -> Reply<bool> {
    b.identity_work(&g.expansion)?;
    b.work(
        sum(
            sum(g.numerator.len() as u64, g.denominator.len() as u64)?,
            g.terms.len() as u64,
        )?,
        sum(
            sum(magnitude(&g.numerator)?, magnitude(&g.denominator)?)?,
            magnitude(&g.terms)?,
        )?,
    )?;
    Ok(g.verify().is_ok())
}
fn publish_linear(
    c: &RecurrenceCertificate,
    terms: &[BigRational],
    b: &mut Budget<'_>,
) -> Reply<Value> {
    bound_terms(&c.terms, c.terms_fitted, terms)?;
    if !b.verify_recurrence(c)? {
        return Err(Fault(
            json!({"status":"error","detail":"native recurrence failed independent revalidation"}),
        ));
    }
    Ok(
        json!({"status":"certified","assurance":"sequence_prefix_rechecked","certificate":CoreCertificate::from(c),"terms_checked":c.terms.len(),"equations_checked":c.equations_checked(),"claim_scope":"supplied terms only"}),
    )
}
fn publish_polynomial(
    c: &PRecursiveCertificate,
    terms: &[BigRational],
    b: &mut Budget<'_>,
) -> Reply<Value> {
    bound_terms(&c.terms, c.terms_fitted, terms)?;
    if !verify_polynomial(c, b)? {
        return Err(Fault(
            json!({"status":"error","detail":"native P-recursive certificate failed independent revalidation"}),
        ));
    }
    Ok(
        json!({"status":"certified","assurance":"sequence_prefix_rechecked","certificate":p_wire(c),"terms_checked":c.terms.len(),"equations_checked":c.equations_checked(),"claim_scope":"supplied terms only"}),
    )
}
fn publish_generating(
    g: &RationalGeneratingFunction,
    c: &RecurrenceCertificate,
    b: &mut Budget<'_>,
) -> Reply<Value> {
    bound_terms(&g.terms, g.terms.len(), &c.terms)?;
    b.work(c.coefficients.len() as u64, magnitude(&c.coefficients)?)?;
    let denominator_bound = g.denominator.len() == c.coefficients.len() + 1
        && g.denominator.first().is_some_and(BigRational::is_one)
        && g.denominator[1..]
            .iter()
            .zip(&c.coefficients)
            .all(|(q, a)| q == &-a);
    if !denominator_bound || g.numerator.len() != c.order.max(1) {
        return Err(Fault(
            json!({"status":"error","detail":"native generating function describes a different recurrence"}),
        ));
    }
    if !verify_generating(g, b)? {
        return Err(Fault(
            json!({"status":"error","detail":"native generating function failed independent revalidation"}),
        ));
    }
    Ok(
        json!({"status":"certified","assurance":"sequence_prefix_rechecked","certificate":g_wire(g),"terms_checked":g.terms.len(),"claim_scope":"supplied terms only"}),
    )
}
fn shape_capacity(order: usize, degree: usize, count: usize) -> Reply<()> {
    let effective = order.min(count.saturating_sub(1));
    effective
        .checked_add(1)
        .and_then(|r| degree.checked_add(1).and_then(|d| r.checked_mul(d)))
        .and_then(|c| c.checked_add(1))
        .ok_or_else(|| super::limited("fps_address_space_limit"))?;
    Ok(())
}
fn admit_linear(terms: &[BigRational], b: &mut Budget<'_>) -> Reply<()> {
    if terms.is_empty() {
        return Ok(());
    }
    let n = b.order(terms.len() - 1)?;
    super::addressable(terms.len())?;
    b.operation(
        terms.len() - 1,
        magnitude(terms)?,
        product(n, n)?,
        product(n, n)?,
    )
}
fn admit_polynomial(
    terms: &[BigRational],
    order: usize,
    degree: usize,
    b: &mut Budget<'_>,
) -> Reply<()> {
    if terms.is_empty() {
        return Ok(());
    }
    let n = b.order(terms.len() - 1)?;
    b.order(order)?;
    b.order(degree)?;
    shape_capacity(order, degree, terms.len())?;
    // Charge all shape visits, including the shapes native search skips.
    b.work(
        sum(order as u64, product(order as u64, sum(degree as u64, 1)?)?)?,
        1,
    )?;
    let width = magnitude(terms)?;
    for o in 1..=order.min(terms.len() - 1) {
        let rows = (terms.len() - o) as u64;
        // Ineligible degrees still consume charged native shape visits, but
        // need no matrix estimate and must not make admission itself expensive.
        let viable_degree =
            degree.min(((rows.saturating_sub(1)) / (o as u64 + 1)).saturating_sub(1) as usize);
        for d in 0..=viable_degree {
            let columns = product(sum(o as u64, 1)?, sum(d as u64, 1)?)?;
            if rows <= columns {
                continue;
            }
            let cells = product(rows, columns)?;
            let units = sum(
                product(2, product(cells, columns)?)?,
                sum(product(2, cells)?, product(columns, columns)?)?,
            )?;
            let growth = product(
                4,
                product(
                    rows,
                    sum(
                        sum(width, product(sum(d as u64, 1)?, log(n))?)?,
                        sum(log(columns), 2)?,
                    )?,
                )?,
            )?;
            b.work(units, growth)?;
        }
    }
    Ok(())
}
fn decline(error: PRecursiveDecline) -> Value {
    match error {
        PRecursiveDecline::NoTerms => unknown("sequence_no_terms"),
        PRecursiveDecline::Underdetermined {
            unknowns,
            equations,
        } => {
            json!({"status":"unknown","reason":"sequence_underdetermined","unknowns":unknowns,"equations":equations})
        }
        PRecursiveDecline::NoRecurrenceFound {
            max_order,
            max_degree,
            terms,
        } => {
            json!({"status":"unknown","reason":"sequence_no_recurrence_found","max_order":max_order,"max_degree":max_degree,"terms":terms})
        }
        PRecursiveDecline::CertificateRefused(error) => {
            json!({"status":"error","detail":format!("native producer checker refused its certificate: {error}")})
        }
    }
}
fn check_extra(c: ExtraCertificate, b: &mut Budget<'_>) -> Reply<Value> {
    let (valid, kind, terms, equations) = match c {
        ExtraCertificate::PRecursive {
            coefficients,
            terms,
            order,
            degree,
            terms_fitted,
        } => {
            b.order(order as usize)?;
            b.order(degree as usize)?;
            b.work(coefficients.len() as u64, 1)?;
            let c = PRecursiveCertificate {
                coefficients: coefficients
                    .into_iter()
                    .map(|p| b.raw(p))
                    .collect::<Reply<_>>()?,
                terms: b.raw(terms)?,
                order: order as usize,
                degree: degree as usize,
                terms_fitted: terms_fitted as usize,
            };
            (
                verify_polynomial(&c, b)?,
                "p_recursive",
                c.terms.len(),
                Some(c.equations_checked()),
            )
        }
        ExtraCertificate::GeneratingFunction {
            numerator,
            denominator,
            terms,
            expansion,
        } => {
            let g = RationalGeneratingFunction {
                numerator: b.raw(numerator)?,
                denominator: b.raw(denominator)?,
                terms: b.raw(terms)?,
                expansion: b.decode_identity(expansion)?,
            };
            (
                verify_generating(&g, b)?,
                "generating_function",
                g.terms.len(),
                None,
            )
        }
    };
    if !valid {
        return Ok(json!({"status":"rejected","reason":"sequence_certificate_rejected"}));
    }
    Ok(
        json!({"status":"verified","assurance":"sequence_prefix_rechecked","kind":kind,"terms_checked":terms,"equations_checked":equations,"claim_scope":"supplied terms only"}),
    )
}
fn execute(operation: Operation, b: &mut Budget<'_>) -> Reply<Value> {
    Ok(match operation {
        Operation::Capabilities {} => {
            json!({"status":"ok","operations":OPERATIONS,"default_limits":Limits::default(),"claims":"recurrences and generating functions fit only the supplied finite term population","p_recursive_order_cap":"max(1, requested max_order)","work_scope":"shared FPS coefficient/width/nominal work admission; P-recursive search charges all viable matrix shapes, using actual dimensions"})
        }
        Operation::GuessLinear { terms } => {
            let terms = b.raw(terms)?;
            admit_linear(&terms, b)?;
            match fps::guess_linear_recurrence(&terms) {
                Some(c) => publish_linear(&c, &terms, b)?,
                None => unknown("sequence_linear_guess_declined"),
            }
        }
        Operation::GeneratingFunction { recurrence } => {
            let c = b.decode_recurrence(recurrence)?;
            if !b.verify_recurrence(&c)? {
                return Err(invalid("supplied recurrence certificate is not valid"));
            }
            if c.terms.is_empty() {
                return Ok(unknown("sequence_generating_function_declined"));
            }
            let n = b.order(c.terms.len() - 1)?;
            b.operation(
                c.terms.len() - 1,
                sum(magnitude(&c.coefficients)?, magnitude(&c.terms)?)?,
                product(3, product(n, n)?)?,
                sum(n, 1)?,
            )?;
            match fps::rational_generating_function(&c, &c.terms) {
                Some(g) => publish_generating(&g, &c, b)?,
                None => unknown("sequence_generating_function_declined"),
            }
        }
        Operation::GuessPolynomial {
            terms,
            max_order,
            max_degree,
        } => {
            let terms = b.raw(terms)?;
            let order = (max_order as usize).max(1);
            let degree = max_degree as usize;
            admit_polynomial(&terms, order, degree, b)?;
            let mut result = match fps::guess_p_recursive(&terms, order, degree) {
                Ok(c) => publish_polynomial(&c, &terms, b)?,
                Err(error) => decline(error),
            };
            result["effective_search"] = json!({"max_order":order,"max_degree":degree});
            result
        }
        Operation::Check {
            certificate: Certificate::Core(c),
        } => b.check(c)?,
        Operation::Check {
            certificate: Certificate::Extra(c),
        } => check_extra(c, b)?,
    })
}
pub(crate) fn run(request: Request, global: &resources::Limits) -> Value {
    let Request { limits, operation } = request;
    let mut result = match Budget::new(&limits, global) {
        Err(f) => f.0,
        Ok(mut b) => {
            let result = execute(operation, &mut b);
            let mut result = result.unwrap_or_else(|f| f.0);
            result["work_bits_used"] = json!((b.initial - b.remaining).to_string());
            result
        }
    };
    result["effective_limits"] = json!(limits);
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    fn f(n: impl ToString) -> Value {
        json!({"numerator":n.to_string(),"denominator":"1"})
    }
    fn call(operation: Value, limits: Value) -> Value {
        serde_json::from_str(&crate::cas_json(
            &json!({"op":"sequences","request":{"operation":operation,"limits":limits}})
                .to_string(),
        ))
        .unwrap()
    }
    fn ones() -> Value {
        json!([f(1), f(1), f(1), f(1)])
    }
    fn polynomial_certificate() -> Value {
        json!({"kind":"p_recursive","coefficients":[[f(1),f(1)],[f(-1)]],"terms":[f(1),f(1),f(2),f(6)],"order":1,"degree":1,"terms_fitted":4})
    }
    #[test]
    fn linear_guess_and_generating_function_replay_fitted_population() {
        let result = call(
            json!({"op":"guess_linear_recurrence","terms":ones()}),
            json!({}),
        );
        assert_eq!(result["status"], "certified", "{result}");
        assert_eq!(result["terms_checked"], 4);
        assert_eq!(result["equations_checked"], 3);
        let g = call(
            json!({"op":"rational_generating_function","recurrence":result["certificate"]}),
            json!({}),
        );
        assert_eq!(g["status"], "certified", "{g}");
        assert_eq!(g["certificate"]["numerator"], json!([f(1)]));
        assert_eq!(g["certificate"]["denominator"], json!([f(1), f(-1)]));
        assert_eq!(
            call(
                json!({"op":"check","certificate":g["certificate"]}),
                json!({})
            )["status"],
            "verified"
        );
        let replay:Value=serde_json::from_str(&crate::cas_json(&json!({"op":"fps","request":{"operation":{"op":"check","certificate":result["certificate"]}}}).to_string())).unwrap();
        assert_eq!(replay["status"], "verified");
    }
    #[test]
    fn polynomial_guess_supports_wide_terms_and_distinct_declines() {
        let mut terms = Vec::new();
        let mut factorial = BigRational::one();
        for n in 0..=40 {
            if n > 0 {
                factorial *= BigRational::from_integer(n.into());
            }
            terms.push(wire_fraction(&factorial));
        }
        let result = call(
            json!({"op":"guess_p_recursive","terms":terms,"max_order":1,"max_degree":1}),
            json!({}),
        );
        assert_eq!(result["status"], "certified", "{result}");
        assert_eq!(result["certificate"]["degree"], 1);
        assert_eq!(
            call(
                json!({"op":"check","certificate":result["certificate"]}),
                json!({})
            )["equations_checked"],
            40
        );
        assert_eq!(
            call(
                json!({"op":"guess_p_recursive","terms":[],"max_order":1,"max_degree":1}),
                json!({})
            )["reason"],
            "sequence_no_terms"
        );
        let short = call(
            json!({"op":"guess_p_recursive","terms":[f(1),f(2)],"max_order":1,"max_degree":1}),
            json!({}),
        );
        assert_eq!(short["reason"], "sequence_underdetermined");
        assert_eq!(short["unknowns"], 2);
        assert_eq!(short["equations"], 1);
        assert_eq!(
            call(
                json!({"op":"guess_p_recursive","terms":[f(2),f(3),f(5),f(7),f(11),f(13)],"max_order":1,"max_degree":0}),
                json!({})
            )["reason"],
            "sequence_no_recurrence_found"
        );
    }
    #[test]
    fn stored_extra_evidence_keeps_all_native_distinctions() {
        let c = polynomial_certificate();
        assert_eq!(
            call(json!({"op":"check","certificate":c}), json!({}))["status"],
            "verified"
        );
        for (key, value) in [
            ("degree", json!(2)),
            ("terms_fitted", json!(9)),
            ("order", json!(2)),
            ("terms", json!([f(1), f(1), f(2), f(99)])),
            ("coefficients", json!([[f(1), f(1)], []])),
        ] {
            let mut bad = c.clone();
            bad[key] = value;
            assert_eq!(
                call(json!({"op":"check","certificate":bad}), json!({}))["status"],
                "rejected",
                "{key}"
            );
        }
        let vacuous = json!({"kind":"p_recursive","coefficients":[[f(0),f(-1),f(1)],[f(0),f(-1),f(1)]],"terms":[f(1),f(2),f(3)],"order":1,"degree":2,"terms_fitted":3});
        assert_eq!(
            call(json!({"op":"check","certificate":vacuous}), json!({}))["status"],
            "rejected"
        );
        let r = call(
            json!({"op":"guess_linear_recurrence","terms":ones()}),
            json!({}),
        );
        let g = call(
            json!({"op":"rational_generating_function","recurrence":r["certificate"]}),
            json!({}),
        );
        for (key, value) in [
            ("numerator", json!([f(2)])),
            ("denominator", json!([f(1), f(-2)])),
            ("terms", json!([f(1), f(1), f(1), f(2)])),
        ] {
            let mut bad = g["certificate"].clone();
            bad[key] = value;
            assert_eq!(
                call(json!({"op":"check","certificate":bad}), json!({}))["status"],
                "rejected",
                "{key}"
            );
        }
    }
    #[test]
    fn actual_term_and_recipe_context_is_bound_before_publication() {
        let limits = Limits::default();
        let global = resources::Limits::default();
        let mut b = Budget::new(&limits, &global).unwrap();
        let one = BigRational::one();
        let two = &one + &one;
        let c = RecurrenceCertificate::new(vec![one.clone()], vec![one.clone(); 4]);
        assert!(c.verify().is_ok());
        assert!(publish_linear(&c, &vec![two; 4], &mut b).is_err());
        let zeros = vec![BigRational::from_integer(0.into()); 4];
        let c = RecurrenceCertificate::new(vec![one.clone()], zeros.clone());
        let g = fps::rational_generating_function(&c, &c.terms).unwrap();
        assert!(g.verify().is_ok());
        let other = RecurrenceCertificate::new(vec![&one + &one], zeros);
        assert!(other.verify().is_ok());
        assert!(publish_generating(&g, &other, &mut b).is_err());
    }
    #[test]
    fn shared_admission_and_target_shapes_have_positive_controls() {
        let op = json!({"op":"guess_linear_recurrence","terms":ones()});
        assert_eq!(
            call(op.clone(), json!({"max_order":2}))["reason"],
            "fps_order_budget"
        );
        assert_eq!(
            call(op.clone(), json!({"max_coefficients":2}))["reason"],
            "fps_coefficient_budget"
        );
        assert_eq!(
            call(op.clone(), json!({"max_component_bits":1}))["reason"],
            "fps_component_bit_budget"
        );
        assert_eq!(
            call(op.clone(), json!({"max_estimated_work_bits":"0"}))["reason"],
            "fps_work_budget"
        );
        assert_eq!(call(op, json!({}))["status"], "certified");
        assert!(shape_capacity(2, 2, 10).is_ok());
        assert!(shape_capacity(usize::MAX, usize::MAX, usize::MAX).is_err());
        assert_eq!(
            call(
                json!({"op":"guess_p_recursive","terms":[],"max_order":0,"max_degree":0}),
                json!({"max_estimated_work_bits":"0"})
            )["reason"],
            "sequence_no_terms"
        );
    }
}
