//! Structured projection of the native CAS. No rendered-expression parser or
//! new proof calculus: certificates cross only after native revalidation.

#[path = "cas_boolean.rs"]
mod boolean;
#[path = "cas_finite_field.rs"]
mod finite_field;
#[path = "cas_fps.rs"]
mod fps;
#[path = "cas_gf2.rs"]
mod gf2;
#[path = "cas_group.rs"]
mod group;
#[path = "cas_homology.rs"]
mod homology;
#[path = "cas_matrix.rs"]
mod matrix;
#[path = "cas_normalforms.rs"]
mod normalforms;
#[path = "cas_number_theory.rs"]
mod number_theory;
#[path = "cas_permutation.rs"]
mod permutation;
#[path = "cas_resources.rs"]
mod resources;
#[path = "cas_roots.rs"]
mod roots;
#[path = "cas_statistics.rs"]
mod statistics;

use std::collections::BTreeMap;

use axeyum_arith::big::{BigInt, BigRational};
use axeyum_cas::{self as cas, CasExpr, UnaryFunc, ZeroTest};
use axeyum_ir::Rational;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use wasm_bindgen::prelude::*;

macro_rules! functions {
    ($($unit:ident),*; $($param:ident),*) => {
        #[derive(Clone, Debug, Deserialize, Serialize)]
        #[serde(rename_all = "snake_case")]
        enum Function { $($unit,)* $($param(u32),)* }
        fn function_examples() -> Vec<Value> {
            vec![ $(json!(Function::$unit),)* $(json!(Function::$param(2)),)* ]
        }
        impl From<Function> for UnaryFunc {
            fn from(value: Function) -> Self {
                match value { $(Function::$unit => Self::$unit,)* $(Function::$param(n) => Self::$param(n),)* }
            }
        }
        impl From<UnaryFunc> for Function {
            fn from(value: UnaryFunc) -> Self {
                match value { $(UnaryFunc::$unit => Self::$unit,)* $(UnaryFunc::$param(n) => Self::$param(n),)* }
            }
        }
    };
}
functions! {
    Ln, Exp, Sin, Cos, Tan, Atan, Sqrt, Abs, Sign, Floor, Ceiling, Erf, Si, Ci,
    Ei, Li, Shi, Chi, FresnelS, FresnelC, Asin, Acos, Asinh, Acosh, Gamma, Ai,
    AiPrime, Bi, BiPrime, LambertW;
    BesselJ, BesselI, NthRoot, PolyGamma
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Fraction {
    numerator: String,
    denominator: String,
}

#[derive(Debug)]
enum Failure {
    Error(String),
    RationalPool,
    WideRoute,
    Resource(&'static str),
}
impl From<String> for Failure {
    fn from(detail: String) -> Self {
        Self::Error(detail)
    }
}
impl From<&str> for Failure {
    fn from(detail: &str) -> Self {
        Self::Error(detail.to_owned())
    }
}
impl Failure {
    fn response(self) -> Value {
        match self {
            Self::Resource(reason) => json!({"status":"unknown", "reason":reason}),
            Self::Error(detail) => json!({"status":"error", "detail":detail}),
            Self::WideRoute => {
                json!({"status":"unknown", "reason":"wide_rational_outside_native_route"})
            }
            Self::RationalPool => {
                json!({"status":"unknown", "reason":"rational_literal_pool_capacity", "detail":"native exact-rational promotion pool is at capacity"})
            }
        }
    }
}
impl Fraction {
    fn native_limited(self, limits: &resources::Limits) -> Result<Rational, Failure> {
        resources::literal(&self.numerator, limits)?;
        resources::literal(&self.denominator, limits)?;
        // Retain the allocation-free native fast path for ordinary literals.
        if let (Ok(n), Ok(d)) = (
            self.numerator.parse::<i128>(),
            self.denominator.parse::<i128>(),
        ) {
            if d == 0 {
                return Err("rational denominator must be nonzero".into());
            }
            return Rational::wide_new(n, d).ok_or(Failure::RationalPool);
        }
        self.native_with(Rational::from_big_rational)
    }

    // The promotion boundary can decline; inject it in failure-path tests rather
    // than filling or mutating the process-global append-only pool.
    fn native_with(
        self,
        promote: impl FnOnce(&BigRational) -> Option<Rational>,
    ) -> Result<Rational, Failure> {
        promote(&self.big()?).ok_or(Failure::RationalPool)
    }

    fn big_limited(self, limits: &resources::Limits) -> Result<BigRational, Failure> {
        resources::literal(&self.numerator, limits)?;
        resources::literal(&self.denominator, limits)?;
        self.big()
    }

    fn big(self) -> Result<BigRational, Failure> {
        let n = self
            .numerator
            .parse::<BigInt>()
            .map_err(|_| "rational numerator must be a decimal integer".to_owned())?;
        let d = self
            .denominator
            .parse::<BigInt>()
            .map_err(|_| "rational denominator must be a decimal integer".to_owned())?;
        if d == BigInt::from(0) {
            return Err("rational denominator must be nonzero".into());
        }
        Ok(BigRational::new(n, d))
    }
}

impl From<Rational> for Fraction {
    fn from(value: Rational) -> Self {
        Self {
            numerator: value.numerator_big().to_string(),
            denominator: value.denominator_big().to_string(),
        }
    }
}

// Injective renaming keeps arbitrary JSON variable names out of the CAS's
// reserved constant/atom namespaces and its unescaped canonical atom renderings.
const VARIABLE_PREFIX: &str = "_axeyum_wasm_var_";
fn encode_variable(name: &str) -> String {
    use std::fmt::Write as _;
    let mut encoded = String::from(VARIABLE_PREFIX);
    for byte in name.bytes() {
        write!(encoded, "{byte:02x}").expect("String write");
    }
    encoded
}
fn decode_variable(name: &str) -> Option<String> {
    let hex = name.strip_prefix(VARIABLE_PREFIX)?;
    if hex.len() % 2 != 0 {
        return None;
    }
    let bytes = (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(hex.get(i..i + 2)?, 16).ok())
        .collect::<Option<Vec<_>>>()?;
    String::from_utf8(bytes).ok()
}

#[derive(Debug)]
struct Variable(String);
impl<'de> Deserialize<'de> for Variable {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let name = String::deserialize(deserializer)?;
        Ok(Self(encode_variable(&name)))
    }
}
impl std::ops::Deref for Variable {
    type Target = str;
    fn deref(&self) -> &str {
        &self.0
    }
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
enum Constant {
    Pi,
    ImaginaryUnit,
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum Expr {
    NamedConstant {
        name: Constant,
    },
    CanonicalAtom {
        label: String,
    },
    Rational {
        numerator: String,
        denominator: String,
    },
    Var {
        name: String,
    },
    Add {
        args: Vec<Self>,
    },
    Mul {
        args: Vec<Self>,
    },
    Neg {
        arg: Box<Self>,
    },
    Div {
        numerator: Box<Self>,
        denominator: Box<Self>,
    },
    Pow {
        base: Box<Self>,
        exponent: u32,
    },
    Call {
        function: Function,
        arg: Box<Self>,
    },
}

impl Expr {
    #[cfg(test)]
    fn native(self) -> Result<CasExpr, Failure> {
        self.native_limited(&resources::Limits::default())
    }
    fn native_limited(self, limits: &resources::Limits) -> Result<CasExpr, Failure> {
        let expr = self.native_wide_limited(limits)?;
        if contains_wide(&expr) {
            return Err(Failure::WideRoute);
        }
        Ok(expr)
    }
    fn native_wide_limited(self, limits: &resources::Limits) -> Result<CasExpr, Failure> {
        Ok(match self {
            Self::NamedConstant { name } => match name {
                Constant::Pi => CasExpr::var("pi"),
                Constant::ImaginaryUnit => CasExpr::imaginary_unit(),
            },
            Self::CanonicalAtom { .. } => {
                return Err("canonical atoms are certificate output, not input variables".into());
            }
            Self::Rational {
                numerator,
                denominator,
            } => CasExpr::Const(
                Fraction {
                    numerator,
                    denominator,
                }
                .native_limited(limits)?,
            ),
            Self::Var { name } => CasExpr::Var(encode_variable(&name)),
            Self::Add { args } => CasExpr::Add(
                args.into_iter()
                    .map(|expr| expr.native_wide_limited(limits))
                    .collect::<Result<_, _>>()?,
            ),
            Self::Mul { args } => CasExpr::Mul(
                args.into_iter()
                    .map(|expr| expr.native_wide_limited(limits))
                    .collect::<Result<_, _>>()?,
            ),
            Self::Neg { arg } => CasExpr::Neg(Box::new(arg.native_wide_limited(limits)?)),
            Self::Div {
                numerator,
                denominator,
            } => CasExpr::Div(
                Box::new(numerator.native_wide_limited(limits)?),
                Box::new(denominator.native_wide_limited(limits)?),
            ),
            Self::Pow { base, exponent } => {
                CasExpr::Pow(Box::new(base.native_wide_limited(limits)?), exponent)
            }
            Self::Call { function, arg } => {
                let function = UnaryFunc::from(function);
                match function {
                    UnaryFunc::NthRoot(n) if n < 2 => {
                        return Err("root degree must be at least two".into());
                    }
                    _ => {}
                }
                CasExpr::Unary(function, Box::new(arg.native_wide_limited(limits)?))
            }
        })
    }
}

fn closed_rational(expr: &CasExpr) -> bool {
    match expr {
        CasExpr::Const(_) => true,
        CasExpr::Var(_) | CasExpr::Unary(_, _) => false,
        CasExpr::Add(args) | CasExpr::Mul(args) => args.iter().all(closed_rational),
        CasExpr::Neg(arg) | CasExpr::Pow(arg, _) => closed_rational(arg),
        CasExpr::Div(a, b) => closed_rational(a) && closed_rational(b),
    }
}

fn contains_wide(expr: &CasExpr) -> bool {
    match expr {
        CasExpr::Const(value) => value.is_big(),
        CasExpr::Var(_) => false,
        CasExpr::Add(args) | CasExpr::Mul(args) => args.iter().any(contains_wide),
        CasExpr::Neg(arg) | CasExpr::Pow(arg, _) | CasExpr::Unary(_, arg) => contains_wide(arg),
        CasExpr::Div(a, b) => contains_wide(a) || contains_wide(b),
    }
}

impl From<&CasExpr> for Expr {
    fn from(value: &CasExpr) -> Self {
        match value {
            CasExpr::Const(value) => {
                let f = Fraction::from(*value);
                Self::Rational {
                    numerator: f.numerator,
                    denominator: f.denominator,
                }
            }
            CasExpr::Var(name) if name == "I" => Self::NamedConstant {
                name: Constant::ImaginaryUnit,
            },
            CasExpr::Var(name) if name == "pi" => Self::NamedConstant { name: Constant::Pi },
            CasExpr::Var(name) if name.contains(['\0', '\u{1}']) => Self::CanonicalAtom {
                label: name.clone(),
            },
            CasExpr::Var(name) => Self::Var {
                name: decode_variable(name).unwrap_or_else(|| name.clone()),
            },
            CasExpr::Add(args) => Self::Add {
                args: args.iter().map(Self::from).collect(),
            },
            CasExpr::Mul(args) => Self::Mul {
                args: args.iter().map(Self::from).collect(),
            },
            CasExpr::Neg(arg) => Self::Neg {
                arg: Box::new(Self::from(arg.as_ref())),
            },
            CasExpr::Div(numerator, denominator) => Self::Div {
                numerator: Box::new(Self::from(numerator.as_ref())),
                denominator: Box::new(Self::from(denominator.as_ref())),
            },
            CasExpr::Pow(base, exponent) => Self::Pow {
                base: Box::new(Self::from(base.as_ref())),
                exponent: *exponent,
            },
            CasExpr::Unary(function, arg) => Self::Call {
                function: (*function).into(),
                arg: Box::new(Self::from(arg.as_ref())),
            },
        }
    }
}

macro_rules! requests {
    ($( $name:ident => $wire:literal { $( $field:ident : $ty:ty ),* $(,)? } ),* $(,)?) => {
        #[derive(Debug, Deserialize)]
        #[serde(tag = "op", deny_unknown_fields)]
        enum Request { $( #[serde(rename = $wire)] $name { $( $field: $ty ),* } ),* }
        const OPERATIONS: &[&str] = &[ $( $wire ),* ];
    };
}
requests! {
    Capabilities => "capabilities" {},
    IntegerGcd => "integer_gcd" { left: String, right: String },
    Matrix => "matrix" { request: matrix::Request },
    IntegralHomology => "integral_homology" { request: Box<homology::Request> },
    IntegerNormalForms => "integer_normal_forms" { request: Box<normalforms::Request> },
    Boolean => "boolean" { request: boolean::Request },
    FiniteField => "finite_field" { request: finite_field::Request },
    Gf2 => "gf2" { request: gf2::Request },
    NumberTheory => "number_theory" { request: number_theory::Request },
    Permutation => "permutation" { request: permutation::Request },
    PermutationGroup => "permutation_group" { request: Box<group::Request> },
    MatrixGroup => "matrix_group" { request: Box<group::MatrixRequest> },
    Statistics => "statistics" { request: statistics::Request },
    Fps => "fps" { request: fps::Request },
    Sequences => "sequences" { request: fps::sequences::Request },
    AnalyticSeries => "analytic_series" { request: fps::analytic::Request },
    Normalize => "normalize" {
        expr: Expr,
    },
    Simplify => "simplify" {
        expr: Expr,
    },
    Trigsimp => "trigsimp" {
        expr: Expr,
    },
    SimplifyRadicals => "simplify_radicals" {
        expr: Expr,
    },
    ExpandTrig => "expand_trig" {
        expr: Expr,
    },
    EvaluateTrig => "evaluate_trig" {
        expr: Expr,
    },
    ExpandLog => "expand_log" {
        expr: Expr,
    },
    Logcombine => "logcombine" {
        expr: Expr,
    },
    Conjugate => "conjugate" {
        expr: Expr,
    },
    Expand => "expand" {
        expr: Expr,
    },
    Cancel => "cancel" {
        expr: Expr,
    },
    RealPart => "real_part" {
        expr: Expr,
    },
    ImaginaryPart => "imaginary_part" {
        expr: Expr,
    },
    Modulus => "modulus" {
        expr: Expr,
    },
    Argument => "argument" {
        expr: Expr,
    },
    Factor => "factor" {
        expr: Expr,
        var: Variable,
    },
    Apart => "apart" {
        expr: Expr,
        var: Variable,
    },
    SumPolynomial => "sum_polynomial" {
        expr: Expr,
        var: Variable,
    },
    LeadingCoeff => "leading_coeff" {
        expr: Expr,
        var: Variable,
    },
    Content => "content" {
        expr: Expr,
        var: Variable,
    },
    PrimitivePart => "primitive_part" {
        expr: Expr,
        var: Variable,
    },
    Discriminant => "discriminant" {
        expr: Expr,
        var: Variable,
    },
    Differentiate => "differentiate" {
        expr: Expr,
        var: Variable,
    },
    DifferentiateN => "differentiate_n" {
        expr: Expr,
        var: Variable,
        order: u32,
    },
    ForwardDifference => "forward_difference" {
        expr: Expr,
        var: Variable,
    },
    BackwardDifference => "backward_difference" {
        expr: Expr,
        var: Variable,
    },
    PolyGcd => "poly_gcd" {
        left: Expr,
        right: Expr,
        var: Variable,
    },
    PolyLcm => "poly_lcm" {
        left: Expr,
        right: Expr,
        var: Variable,
    },
    Resultant => "resultant" {
        left: Expr,
        right: Expr,
        var: Variable,
    },
    Equal => "equal" {
        left: Expr,
        right: Expr,
    },
    ProveDerivative => "prove_derivative" {
        expr: Expr,
        var: Variable,
        claimed: Expr,
    },
    Integrate => "integrate" {
        expr: Expr,
        var: Variable,
    },
    PolyDiv => "poly_div" {
        left: Expr,
        right: Expr,
        var: Variable,
    },
    Degree => "degree" {
        expr: Expr,
        var: Variable,
    },
    Coeff => "coeff" {
        expr: Expr,
        var: Variable,
        power: u32,
    },
    Series => "series" {
        expr: Expr,
        var: Variable,
        order: u32,
    },
    Solve => "solve" {
        expr: Expr,
        var: Variable,
    },
    RootAnalysis => "root_analysis" {
        request: roots::Request,
    },
    RealRootIntervals => "real_root_intervals" {
        expr: Expr,
        var: Variable,
    },
    Substitute => "substitute" {
        expr: Expr,
        var: Variable,
        replacement: Expr,
    },
    Eval => "eval" {
        expr: Expr,
        bindings: BTreeMap<String, Fraction>,
    },
}

/// Compute with structured native CAS expressions. The JSON `op` chooses an
/// operation; expression nodes have a `kind` tag. Exact rational components and
/// certificate coefficients are decimal strings. Native declines remain unknown.
/// Calls are synchronous; execute in a worker when cancellation is needed.
#[wasm_bindgen]
#[must_use]
pub fn cas_json(request: &str) -> String {
    respond(request, &resources::Limits::default(), false)
}

/// Run structured CAS with explicit admission limits. Budgets are conservative
/// estimates, not a hard heap/time cap; matrix elimination has separate limits.
#[wasm_bindgen]
pub fn cas_json_with_limits(request: &str, limits: &str) -> String {
    if limits.len() > 8192 {
        return finish(Failure::Resource("cas_limits_byte_budget").response(), None);
    }
    match serde_json::from_str::<resources::Limits>(limits) {
        Ok(limits) => respond(request, &limits, true),
        Err(e) => finish(Failure::Error(e.to_string()).response(), None),
    }
}
fn respond(request: &str, limits: &resources::Limits, report_limits: bool) -> String {
    if let Err(f) = limits
        .work_bits()
        .and_then(|_| limits.clone_bytes())
        .and_then(|_| limits.polynomial())
    {
        return finish(f.response(), None);
    }
    let result = if request.len() > limits.max_input_bytes as usize {
        Err(Failure::Resource("cas_input_byte_budget"))
    } else {
        serde_json::from_str::<Request>(request)
            .map_err(|e| Failure::Error(e.to_string()))
            .and_then(|r| run(r, limits))
    };
    let response = match result {
        Ok(v) => v,
        Err(f) => f.response(),
    };
    finish(response, report_limits.then_some(limits))
}
fn finish(mut response: Value, limits: Option<&resources::Limits>) -> String {
    response["schema"] = json!("axeyum.cas.v1");
    if let Some(limits) = limits {
        response["resource_limits"] = json!(limits);
    }
    response.to_string()
}

fn index(value: u32) -> Result<usize, String> {
    usize::try_from(value).map_err(|_| "index exceeds this target's width".to_owned())
}

fn unknown() -> Value {
    json!({"status":"unknown", "detail":"native CAS declined: outside the supported fragment or exact arithmetic limits"})
}

fn computed(expr: Option<CasExpr>) -> Value {
    expr.map_or_else(
        unknown,
        |expr| json!({"status":"computed", "expr":Expr::from(&expr)}),
    )
}

fn value(result: Option<Value>) -> Value {
    result.map_or_else(
        unknown,
        |result| json!({"status":"computed", "value":result}),
    )
}

fn certificate(left: &CasExpr, right: &CasExpr, verdict: &ZeroTest) -> Result<Value, String> {
    if matches!(verdict, ZeroTest::Unknown) {
        return Ok(unknown());
    }
    if !cas::recheck_zero_test(left, right, verdict) {
        return Err("native CAS equality certificate failed independent revalidation".to_owned());
    }
    Ok(match verdict {
        ZeroTest::Certified { equal, witness } => json!({
            "status":"certified", "assurance":"cas_rechecked", "equal":equal,
            "witness":{"kind":"canonical_expression", "expr":Expr::from(&witness.to_expr())},
        }),
        ZeroTest::CertifiedBig { equal, witness } => {
            let terms: Vec<_> = witness.terms().into_iter().map(|(powers, coefficient)|
                json!({"powers":powers.into_iter().map(|(name, exponent)|
                        json!({"symbol":Expr::from(&CasExpr::Var(name)), "exponent":exponent})).collect::<Vec<_>>(),
                        "coefficient":coefficient.to_string()})).collect();
            json!({"status":"certified", "assurance":"cas_rechecked", "equal":equal,
                "witness":{"kind":"integer_monomials", "terms":terms}})
        }
        ZeroTest::Unknown => unreachable!("unknown is handled before revalidation"),
    })
}

fn integer_gcd_receipt(
    left: &str,
    right: &str,
    certificate: &cas::ntheory::BezoutCertificate,
) -> Result<Value, String> {
    if certificate.input_a.to_string() != left
        || certificate.input_b.to_string() != right
        || !certificate.verify()
    {
        return Err("integer GCD certificate failed statement-bound revalidation".to_owned());
    }
    Ok(
        json!({"status":"certified", "assurance":"integer_bezout_rechecked",
        "left":left, "right":right, "gcd":certificate.gcd.to_string(),
        "cofactor_left":certificate.cofactor_a.to_string(), "cofactor_right":certificate.cofactor_b.to_string()}),
    )
}

fn derivative_certificate(
    source: &CasExpr,
    var: &str,
    claimed: &CasExpr,
    verdict: &ZeroTest,
) -> Result<Value, String> {
    if matches!(verdict, ZeroTest::Unknown) {
        return Ok(unknown());
    }
    let replay =
        cas::replay_derivative_certificate(source, var, claimed, verdict).ok_or_else(|| {
            "native CAS derivative certificate failed context revalidation".to_owned()
        })?;
    let mut result = certificate(&replay.left, &replay.right, verdict)?;
    let normalization = match replay.normalization {
        cas::DerivativeNormalization::Direct => "direct",
        cas::DerivativeNormalization::Radicals => "radicals",
        cas::DerivativeNormalization::HalfAngle => "half_angle",
    };
    result["derivative_reference"] = json!({"normalization":normalization, "left":Expr::from(&replay.left), "right":Expr::from(&replay.right)});
    result["source"] = json!(Expr::from(source));
    result["claimed"] = json!(Expr::from(claimed));
    result["variable"] = json!(decode_variable(var).unwrap_or_else(|| var.to_owned()));
    Ok(result)
}

#[allow(clippy::too_many_lines)] // One exhaustive dispatch over the wire operations.
fn run(request: Request, limits: &resources::Limits) -> Result<Value, Failure> {
    Ok(match request {
        Request::IntegerGcd { left, right } => {
            resources::literal(&left, limits)?;
            resources::literal(&right, limits)?;
            let left = left
                .parse()
                .map_err(|error| format!("invalid left integer: {error}"))?;
            let right = right
                .parse()
                .map_err(|error| format!("invalid right integer: {error}"))?;
            let certificate = cas::ntheory::extended_gcd_exact(&left, &right);
            integer_gcd_receipt(&left.to_string(), &right.to_string(), &certificate)?
        }
        Request::Matrix { request } => matrix::run(request, limits),
        Request::IntegralHomology { request } => homology::run(*request, limits),
        Request::IntegerNormalForms { request } => normalforms::run(*request, limits),
        Request::Boolean { request } => boolean::run(request)?,
        Request::FiniteField { request } => finite_field::run(request)?,
        Request::Gf2 { request } => gf2::run(request)?,
        Request::NumberTheory { request } => number_theory::run(request)?,
        Request::Permutation { request } => permutation::run(request),
        Request::PermutationGroup { request } => group::run(*request),
        Request::MatrixGroup { request } => group::run_matrix(*request),
        Request::Statistics { request } => statistics::run(request, limits),
        Request::Fps { request } => fps::run(request, limits),
        Request::Sequences { request } => fps::sequences::run(request, limits),
        Request::AnalyticSeries { request } => fps::analytic::run(request, limits),
        Request::Capabilities {} => json!({"status":"ok", "operations":OPERATIONS,
            "unary_functions":function_examples(), "rational_input_components":"arbitrary-precision decimal strings",
            "rational_pool_capacity":Rational::big_pool_capacity(),
            "bounded_entrypoint":"cas_json_with_limits","default_resource_limits":resources::Limits::default(),
            "growth_admission_scope":"scalar eval, closed normalization, closed matrix entry evaluation, constant matrix products and numeric matrix power products; not matrix elimination or symbolic expansion",
            "matrix_entry_clone_node_bytes":resources::MATRIX_ENTRY_CLONE_NODE_BYTES,
            "polynomial_normalization_admission_scope":"symbolic polynomial normalize only: nodes, depth, completed terms, term work and nominal monomial/name clone bytes; other CAS normalization callers are separate",
            "root_analysis_admission_scope":"root_analysis and real_root_intervals: shared conversion, normalization, degree, dense storage, Sturm work, isolation/refinement and root payload estimates; machine rational arithmetic; computed results, no proof receipt",
            "integer_normal_form_admission_scope":"integer_normal_forms uses its own shared work/cell/storage/iteration controls across typed conversion, production and imported/publication replay; exact machine integer receipts, no kernel admission",
            "structural_admission_scope":"Laplace source-entry clone volume and recursion visits for determinant/cofactor/adjugate and symbolic linear matrix-power work; not symbolic canonicalization cost",
            "wide_rational_routes":["eval", "constant_normalize", "matrix_transpose", "rational_matrix_mul", "rational_matrix_solve", "rational_matrix_inverse", "rational_matrix_pow"],
            "variables":"injectively renamed UTF-8; named constants are explicit",
            "cancellation":"terminate the worker; no native CAS wall-clock timeout"}),
        Request::Normalize { expr } => {
            let expr = expr.native_wide_limited(limits)?;
            if closed_rational(&expr) {
                computed(resources::evaluate(&expr, &BTreeMap::new(), limits)?.map(CasExpr::Const))
            } else if contains_wide(&expr) {
                return Err(Failure::WideRoute);
            } else {
                computed(resources::normalize(&expr, limits)?)
            }
        }
        Request::Simplify { expr } => computed(Some(cas::simplify(&expr.native_limited(limits)?))),
        Request::Trigsimp { expr } => computed(Some(cas::trigsimp(&expr.native_limited(limits)?))),
        Request::SimplifyRadicals { expr } => {
            computed(Some(cas::simplify_radicals(&expr.native_limited(limits)?)))
        }
        Request::ExpandTrig { expr } => {
            computed(Some(cas::expand_trig(&expr.native_limited(limits)?)))
        }
        Request::EvaluateTrig { expr } => {
            computed(Some(cas::evaluate_trig(&expr.native_limited(limits)?)))
        }
        Request::ExpandLog { expr } => {
            computed(Some(cas::expand_log(&expr.native_limited(limits)?)))
        }
        Request::Logcombine { expr } => {
            computed(Some(cas::logcombine(&expr.native_limited(limits)?)))
        }
        Request::Conjugate { expr } => {
            computed(Some(cas::conjugate(&expr.native_limited(limits)?)))
        }
        Request::Expand { expr } => computed(cas::expand(&expr.native_limited(limits)?)),
        Request::Cancel { expr } => computed(cas::cancel(&expr.native_limited(limits)?)),
        Request::RealPart { expr } => computed(cas::real_part(&expr.native_limited(limits)?)),
        Request::ImaginaryPart { expr } => {
            computed(cas::imaginary_part(&expr.native_limited(limits)?))
        }
        Request::Modulus { expr } => computed(cas::modulus(&expr.native_limited(limits)?)),
        Request::Argument { expr } => computed(cas::argument(&expr.native_limited(limits)?)),
        Request::Factor { expr, var } => computed(cas::factor(&expr.native_limited(limits)?, &var)),
        Request::Apart { expr, var } => computed(cas::apart(&expr.native_limited(limits)?, &var)),
        Request::SumPolynomial { expr, var } => {
            computed(cas::sum_polynomial(&expr.native_limited(limits)?, &var))
        }
        Request::LeadingCoeff { expr, var } => {
            computed(cas::leading_coeff(&expr.native_limited(limits)?, &var))
        }
        Request::Content { expr, var } => {
            computed(cas::content(&expr.native_limited(limits)?, &var))
        }
        Request::PrimitivePart { expr, var } => {
            computed(cas::primitive_part(&expr.native_limited(limits)?, &var))
        }
        Request::Discriminant { expr, var } => {
            computed(cas::discriminant(&expr.native_limited(limits)?, &var))
        }
        Request::Differentiate { expr, var } => {
            computed(expr.native_limited(limits)?.try_differentiate(&var))
        }
        Request::DifferentiateN { expr, var, order } => computed(
            expr.native_limited(limits)?
                .try_differentiate_n(&var, index(order)?),
        ),
        Request::ForwardDifference { expr, var } => computed(Some(cas::forward_difference(
            &expr.native_limited(limits)?,
            &var,
        ))),
        Request::BackwardDifference { expr, var } => computed(Some(cas::backward_difference(
            &expr.native_limited(limits)?,
            &var,
        ))),
        Request::PolyGcd { left, right, var } => computed(cas::poly_gcd(
            &left.native_limited(limits)?,
            &right.native_limited(limits)?,
            &var,
        )),
        Request::PolyLcm { left, right, var } => computed(cas::poly_lcm(
            &left.native_limited(limits)?,
            &right.native_limited(limits)?,
            &var,
        )),
        Request::Resultant { left, right, var } => computed(cas::resultant(
            &left.native_limited(limits)?,
            &right.native_limited(limits)?,
            &var,
        )),
        Request::Equal { left, right } => {
            let (left, right) = (left.native_limited(limits)?, right.native_limited(limits)?);
            certificate(&left, &right, &cas::equal(&left, &right))?
        }
        Request::ProveDerivative { expr, var, claimed } => {
            let expr = expr.native_limited(limits)?;
            let claimed = claimed.native_limited(limits)?;
            derivative_certificate(
                &expr,
                &var,
                &claimed,
                &cas::prove_derivative(&expr, &var, &claimed),
            )?
        }
        Request::Integrate { expr, var } => {
            let expr = expr.native_limited(limits)?;
            if !expr.derivative_orders_fit() {
                return Ok(unknown());
            }
            match cas::integrate(&expr, &var) {
                None => unknown(),
                Some(result) => {
                    let check = derivative_certificate(
                        &result.antiderivative,
                        &var,
                        &expr,
                        &result.certificate,
                    )?;
                    json!({"status":"computed", "antiderivative":Expr::from(&result.antiderivative), "certificate":check})
                }
            }
        }
        Request::PolyDiv { left, right, var } => {
            match cas::poly_div(
                &left.native_limited(limits)?,
                &right.native_limited(limits)?,
                &var,
            ) {
                None => unknown(),
                Some((quotient, remainder)) => {
                    json!({"status":"computed", "quotient":Expr::from(&quotient), "remainder":Expr::from(&remainder)})
                }
            }
        }
        Request::Degree { expr, var } => {
            value(cas::degree(&expr.native_limited(limits)?, &var).map(|n| json!(n)))
        }
        Request::Coeff { expr, var, power } => computed(cas::coeff(
            &expr.native_limited(limits)?,
            &var,
            index(power)?,
        )),
        Request::Series { expr, var, order } => computed(cas::series(
            &expr.native_limited(limits)?,
            &var,
            index(order)?,
        )),
        Request::Solve { expr, var } => {
            let expr = expr.native_limited(limits)?;
            if !expr.derivative_orders_fit() {
                return Ok(unknown());
            }
            cas::solve(&expr, &var).map_or_else(unknown, |roots|
                json!({"status":"computed", "roots":roots.iter().map(Expr::from).collect::<Vec<_>>()}))
        }
        Request::RootAnalysis { request } => roots::run(request, limits)?,
        Request::RealRootIntervals { expr, var } => roots::legacy(expr, &var, limits)?,
        Request::Substitute {
            expr,
            var,
            replacement,
        } => computed(Some(
            expr.native_limited(limits)?
                .substitute(&var, &replacement.native_limited(limits)?),
        )),
        Request::Eval { expr, bindings } => {
            let env = bindings
                .into_iter()
                .map(|(key, rational)| {
                    rational
                        .native_limited(limits)
                        .map(|r| (encode_variable(&key), r))
                })
                .collect::<Result<BTreeMap<_, _>, _>>()?;
            value(
                resources::evaluate(&expr.native_wide_limited(limits)?, &env, limits)?
                    .map(|r| json!(Fraction::from(r))),
            )
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn call(request: Value) -> Value {
        serde_json::from_str(&cas_json(&request.to_string())).unwrap()
    }
    fn x() -> Value {
        json!({"kind":"var", "name":"x"})
    }
    fn integer(n: i128) -> Value {
        json!({"kind":"rational", "numerator":n.to_string(), "denominator":"1"})
    }

    #[test]
    fn wide_rational_results_round_trip_as_inputs() {
        let promoted = call(
            json!({"op":"normalize", "expr":{"kind":"rational", "numerator":i128::MIN.to_string(), "denominator":"-1"}}),
        );
        let evaluated = call(json!({"op":"eval", "expr":promoted["expr"], "bindings":{}}));
        assert_eq!(
            evaluated["value"],
            json!({"numerator":(BigInt::from(1) << 127_u32).to_string(), "denominator":"1"})
        );
        let n: BigInt = (BigInt::from(1) << 256_u32) + 1_i32;
        let d = -(BigInt::from(1) << 160_u32);
        let result = call(
            json!({"op":"eval", "expr":{"kind":"rational", "numerator":n.to_string(), "denominator":d.to_string()}, "bindings":{}}),
        );
        assert_eq!(
            result["value"],
            json!({"numerator":(-n).to_string(), "denominator":(-d).to_string()})
        );
        let bound = call(json!({"op":"eval", "expr":x(), "bindings":{"x":result["value"]}}));
        assert_eq!(bound["value"], result["value"]);
    }

    #[test]
    fn wide_literals_decline_before_legacy_integer_only_routes() {
        let wide = json!({"kind":"rational", "numerator":(BigInt::from(1) << 256_u32).to_string(), "denominator":"3"});
        for op in [
            "simplify",
            "trigsimp",
            "simplify_radicals",
            "expand_trig",
            "evaluate_trig",
            "expand_log",
            "logcombine",
            "conjugate",
            "expand",
            "cancel",
            "real_part",
            "imaginary_part",
            "modulus",
            "argument",
        ] {
            let result = call(json!({"op":op,"expr":wide}));
            assert_eq!(
                result["reason"], "wide_rational_outside_native_route",
                "{op}: {result}"
            );
        }
        let matrix = json!({"rows":1,"cols":1,"data":[wide]});
        for op in [
            "determinant",
            "bareiss_determinant",
            "adjugate",
            "trace",
            "rref",
            "rank",
            "null_space",
            "lu",
            "properties",
            "qr",
            "cholesky",
        ] {
            let result =
                call(json!({"op":"matrix", "request":{"operation":{"op":op,"input":matrix}}}));
            assert_eq!(
                result["reason"], "wide_rational_outside_native_route",
                "{op}: {result}"
            );
        }
    }

    #[test]
    fn huge_components_reduce_to_small_exact_values() {
        let n = BigInt::from(1) << 512_u32;
        let result = call(
            json!({"op":"eval", "expr":{"kind":"rational", "numerator":(&n * 3_i32).to_string(), "denominator":(&n * -6_i32).to_string()}, "bindings":{}}),
        );
        assert_eq!(
            result["value"],
            json!({"numerator":"-1", "denominator":"2"})
        );
        let zero = call(
            json!({"op":"eval", "expr":{"kind":"rational", "numerator":"0", "denominator":n.to_string()}, "bindings":{}}),
        );
        assert_eq!(zero["value"], json!({"numerator":"0", "denominator":"1"}));
    }

    #[test]
    fn rational_promotion_decline_is_unknown_and_zero_is_invalid() {
        let numerator = (BigInt::from(1) << 256_u32).to_string();
        let exhausted = Fraction {
            numerator: numerator.clone(),
            denominator: "1".to_owned(),
        }
        .native_with(|_| None)
        .unwrap_err()
        .response();
        assert_eq!(exhausted["status"], "unknown");
        assert_eq!(exhausted["reason"], "rational_literal_pool_capacity");
        let called = std::cell::Cell::new(false);
        let zero = Fraction {
            numerator,
            denominator: "0".to_owned(),
        }
        .native_with(|_| {
            called.set(true);
            None
        })
        .unwrap_err()
        .response();
        assert_eq!(zero["status"], "error");
        assert!(
            !called.get(),
            "zero must be rejected before promotion/BigRational construction"
        );
        assert_eq!(
            call(
                json!({"op":"normalize","expr":{"kind":"rational","numerator":"bad","denominator":"1"}})
            )["status"],
            "error"
        );
    }

    #[test]
    fn integer_gcd_represents_full_magnitudes_and_zero() {
        let result = call(json!({"op":"integer_gcd", "left":i128::MIN.to_string(), "right":"0"}));
        assert_eq!(result["status"], "certified");
        assert_eq!(result["gcd"], (1u128 << 127).to_string());
        assert_eq!(
            call(json!({"op":"integer_gcd","left":"0","right":"0"}))["gcd"],
            "0"
        );
        assert_eq!(
            call(json!({"op":"integer_gcd","left":"invalid","right":"1"}))["status"],
            "error"
        );
    }
    #[test]
    fn integer_gcd_rejects_forged_identity() {
        let mut certificate = cas::ntheory::extended_gcd_exact(&6.into(), &4.into());
        assert!(integer_gcd_receipt("6", "4", &certificate).is_ok());
        certificate.cofactor_a += 1;
        assert!(integer_gcd_receipt("6", "4", &certificate).is_err());
    }
    #[test]
    fn integer_gcd_rejects_valid_witness_for_other_inputs() {
        let certificate = cas::ntheory::extended_gcd_exact(&8.into(), &2.into());
        assert!(certificate.verify());
        assert!(integer_gcd_receipt("6", "4", &certificate).is_err());
    }

    #[test]
    fn calculus_round_trips_through_exact_evaluation() {
        let square = json!({"kind":"pow", "base":x(), "exponent":2});
        let derivative = call(json!({"op":"differentiate", "expr":square, "var":"x"}));
        assert_eq!(derivative["status"], "computed");
        let evaluated = call(
            json!({"op":"eval", "expr":derivative["expr"], "bindings":{"x":{"numerator":"3", "denominator":"2"}}}),
        );
        assert_eq!(
            evaluated["value"],
            json!({"numerator":"3", "denominator":"1"})
        );
        let integrated = call(json!({"op":"integrate", "expr":square, "var":"x"}));
        assert_eq!(integrated["certificate"]["status"], "certified");
        assert_eq!(integrated["certificate"]["equal"], true);
    }

    #[test]
    fn equality_distinguishes_true_false_and_unknown() {
        for (right, expected) in [(x(), true), (integer(0), false)] {
            let result = call(json!({"op":"equal", "left":x(), "right":right}));
            assert_eq!(result["status"], "certified", "{result}");
            assert_eq!(result["equal"], expected);
        }
        let result = call(
            json!({"op":"normalize", "expr":{"kind":"div", "numerator":x(), "denominator":integer(0)}}),
        );
        assert_eq!(result["status"], "unknown");
    }

    #[test]
    fn forged_equality_certificate_is_rejected() {
        let left = CasExpr::var("x");
        let right = CasExpr::zero();
        let unrelated = cas::equal(&left, &left);
        assert!(certificate(&left, &right, &unrelated).is_err());
    }

    #[test]
    fn invalid_wire_data_is_an_error() {
        for request in [
            json!({"op":"differentiate", "expr":x(), "var":"x", "typo":true}),
            json!({"op":"normalize", "expr":{"kind":"rational", "numerator":"1", "denominator":"0"}}),
            json!({"op":"normalize", "expr":{"kind":"call", "function":{"nth_root":0}, "arg":x()}}),
        ] {
            assert_eq!(call(request)["status"], "error");
        }
    }
    #[test]
    fn variable_names_cannot_impersonate_constants_or_canonical_atoms() {
        for name in ["I", "pi", "2", "\0sqrt:2", "_axeyum_wasm_var_78", "λ x"] {
            let var = json!({"kind":"var", "name":name});
            let result = call(json!({"op":"eval", "expr":var,
                "bindings":{name:{"numerator":"7", "denominator":"2"}}}));
            assert_eq!(
                result["value"],
                json!({"numerator":"7", "denominator":"2"}),
                "{name:?}: {result}"
            );
            let result = call(json!({"op":"differentiate", "expr":var, "var":name}));
            assert_eq!(result["expr"], integer(1));
        }
        let result = call(
            json!({"op":"equal", "left":{"kind":"pow", "base":{"kind":"var","name":"I"}, "exponent":2}, "right":integer(-1)}),
        );
        assert_eq!(
            result["equal"], false,
            "ordinary I is not the imaginary constant"
        );
        let result = call(
            json!({"op":"equal", "left":{"kind":"pow", "base":{"kind":"named_constant","name":"imaginary_unit"}, "exponent":2}, "right":integer(-1)}),
        );
        assert_eq!(result["equal"], true);
        let result = call(
            json!({"op":"equal", "left":{"kind":"call","function":"sqrt", "arg":{"kind":"var","name":"2"}},
            "right":{"kind":"call","function":"sqrt","arg":integer(2)}}),
        );
        assert_ne!(
            result["equal"], true,
            "numeric variable spelling must not collide with rational atom arguments"
        );
    }

    #[test]
    fn large_equality_witness_keeps_exact_coefficients_and_symbol_roles() {
        let power =
            json!({"kind":"pow", "base":{"kind":"add", "args":[x(), integer(1)]}, "exponent":160});
        let result = call(
            json!({"op":"equal", "left":{"kind":"mul", "args":[integer(2),power.clone()]}, "right":power}),
        );
        assert_eq!(result["status"], "certified", "{result}");
        assert_eq!(result["equal"], false);
        assert_eq!(result["witness"]["kind"], "integer_monomials");
        let terms = result["witness"]["terms"].as_array().unwrap();
        assert!(
            terms
                .iter()
                .any(|term| term["coefficient"].as_str().unwrap().len() > 39)
        );
        assert!(terms.iter().any(|term| {
            term["powers"]
                .as_array()
                .unwrap()
                .iter()
                .any(|p| p["symbol"] == x())
        }));
    }
    #[test]
    fn every_native_unary_head_round_trips_through_the_wire() {
        for function in function_examples() {
            let request = json!({"kind":"call", "function":function, "arg":x()});
            let native = serde_json::from_value::<Expr>(request)
                .unwrap()
                .native()
                .unwrap();
            let wire = serde_json::to_value(Expr::from(&native)).unwrap();
            assert_eq!(
                serde_json::from_value::<Expr>(wire)
                    .unwrap()
                    .native()
                    .unwrap(),
                native
            );
        }
        let catalog = call(json!({"op":"capabilities"}));
        assert_eq!(
            catalog["operations"].as_array().unwrap().len(),
            OPERATIONS.len()
        );
        assert!(
            catalog["operations"]
                .as_array()
                .unwrap()
                .iter()
                .any(|op| op == "integrate")
        );
    }
    #[test]
    fn integration_replays_radical_and_half_angle_contexts() {
        for (integrand, normalization) in [
            (
                json!({"kind":"call", "function":"exp", "arg":{"kind":"mul", "args":[integer(-2), {"kind":"pow","base":x(),"exponent":2}]}}),
                "radicals",
            ),
            (
                json!({"kind":"div", "numerator":integer(1), "denominator":{"kind":"add", "args":[integer(1), {"kind":"call","function":"cos","arg":x()}]}}),
                "half_angle",
            ),
        ] {
            let result = call(json!({"op":"integrate", "expr":integrand, "var":"x"}));
            assert_eq!(result["certificate"]["status"], "certified", "{result}");
            assert_eq!(result["certificate"]["equal"], true);
            assert_eq!(
                result["certificate"]["derivative_reference"]["normalization"],
                normalization
            );
            let replay = call(
                json!({"op":"prove_derivative", "expr":result["antiderivative"], "var":"x", "claimed":integrand}),
            );
            assert_eq!(replay["status"], "certified", "{replay}");
            assert_eq!(replay["equal"], true);
            assert_eq!(replay["variable"], "x");
        }
    }
}
