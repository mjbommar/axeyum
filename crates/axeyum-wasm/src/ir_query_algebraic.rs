//! Exact algebraic model descriptors; every input is independently isolated.
use super::*;
use axeyum_ir::RealAlgebraic;
use axeyum_ir::poly_big::admitted::{Budget, Error, Limits};

fn failure(error: Error) -> Failure {
    match error {
        Error::Arithmetic => input("exact algebraic descriptor arithmetic declined"),
        Error::RationalPool => Failure::RationalPool,
        _ => Failure::Resource("query_algebraic_admission_limit"),
    }
}

pub(super) fn parse(value: &Literal, budget: &mut Budget) -> Result<Option<NativeValue>, Failure> {
    let Literal::AlgebraicReal {
        polynomial,
        lower,
        upper,
    } = value
    else {
        return Ok(None);
    };
    let polynomial = budget
        .parse_polynomial_decimal(polynomial)
        .map_err(failure)?;
    let lower = budget
        .parse_rational_decimal(&lower.numerator, &lower.denominator)
        .map_err(failure)?;
    let upper = budget
        .parse_rational_decimal(&upper.numerator, &upper.denominator)
        .map_err(failure)?;
    let value = RealAlgebraic::new_big_admitted(&polynomial, &lower, &upper, budget)
        .map_err(failure)?
        .ok_or_else(|| input("descriptor does not establish a strict isolated real root"))?;
    Ok(Some(NativeValue::RealAlgebraic(value)))
}

pub(super) fn project(value: &RealAlgebraic, budget: &mut Budget) -> Result<Literal, Failure> {
    let (lower, upper) = value.interval_ref();
    // Legacy native model producers have a different constructor contract;
    // independently check their descriptor before projecting its exact components.
    let checked = RealAlgebraic::new_big_admitted(value.defining_poly(), lower, upper, budget)
        .map_err(failure)?
        .ok_or_else(|| input("native algebraic model isolation did not replay"))?;
    let polynomial = budget
        .format_polynomial_decimal(checked.defining_poly())
        .map_err(failure)?;
    let (lower, upper) = checked.interval_ref();
    let (numerator, denominator) = budget.format_rational_decimal(lower).map_err(failure)?;
    let lower = Fraction {
        numerator,
        denominator,
    };
    let (numerator, denominator) = budget.format_rational_decimal(upper).map_err(failure)?;
    Ok(Literal::AlgebraicReal {
        polynomial,
        lower,
        upper: Fraction {
            numerator,
            denominator,
        },
    })
}

pub(super) fn reserve(value: &RealAlgebraic, total: &mut u64) -> Result<(), Failure> {
    let coefficients = value.defining_poly();
    if coefficients.len().saturating_sub(1) > Limits::default().degree {
        return Err(Failure::Resource("query_model_algebraic_degree_limit"));
    }
    let mut bits = 0_u64;
    let mut component = |width: u64| -> Result<(), Failure> {
        if width > u64::from(MAX_WIDTH) {
            return Err(Failure::Resource("query_model_precision_limit"));
        }
        bits = bits.saturating_add(width.max(1));
        Ok(())
    };
    for coefficient in coefficients {
        component(coefficient.bits())?;
    }
    let (lower, upper) = value.interval_ref();
    for endpoint in [lower, upper] {
        component(endpoint.numer().bits())?;
        component(endpoint.denom().bits())?;
    }
    *total = total.saturating_add(bits);
    if *total > MAX_BITS {
        return Err(Failure::Resource("query_model_storage_limit"));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use axeyum_arith::big::{BigInt, BigRational};
    fn genuine_root() -> RealAlgebraic {
        RealAlgebraic::new(vec![-2, 0, 1], Rational::integer(1), Rational::integer(2)).unwrap()
    }
    #[test]
    fn native_root_projection_and_import_share_exact_admission() {
        let root = genuine_root();
        let mut budget = Budget::new(Limits::default());
        let wire = project(&root, &mut budget).unwrap();
        let projected = budget.usage().work;
        let Some(NativeValue::RealAlgebraic(restored)) = parse(&wire, &mut budget).unwrap() else {
            panic!("algebraic roundtrip value");
        };
        assert!(budget.usage().work > projected);
        assert_eq!(
            root.compare_admitted(&restored, &mut budget).unwrap(),
            std::cmp::Ordering::Equal
        );
    }
    #[test]
    fn genuine_root_projection_obeys_work_and_model_storage_limits() {
        let root = genuine_root();
        let mut denied = Budget::new(Limits {
            work: 0,
            ..Limits::default()
        });
        assert!(matches!(
            project(&root, &mut denied),
            Err(Failure::Resource("query_algebraic_admission_limit"))
        ));
        let mut full = MAX_BITS;
        assert!(matches!(
            reserve(&root, &mut full),
            Err(Failure::Resource("query_model_storage_limit"))
        ));
        let large = BigInt::from(1) << (MAX_WIDTH as usize);
        let large_root = RealAlgebraic::new_big(
            vec![-large.clone(), BigInt::from(1)],
            BigRational::from(large.clone() - BigInt::from(1)),
            BigRational::from(large + BigInt::from(1)),
        )
        .unwrap();
        assert!(matches!(
            reserve(&large_root, &mut 0),
            Err(Failure::Resource("query_model_precision_limit"))
        ));
        let mut polynomial = vec![BigInt::from(0); Limits::default().degree + 2];
        polynomial[0] = BigInt::from(-2);
        *polynomial.last_mut().unwrap() = BigInt::from(1);
        // On (1,2), this positive-degree polynomial is strictly increasing.
        let high_degree = RealAlgebraic::new_big(
            polynomial,
            BigRational::from(BigInt::from(1)),
            BigRational::from(BigInt::from(2)),
        )
        .unwrap();
        assert!(matches!(
            reserve(&high_degree, &mut 0),
            Err(Failure::Resource("query_model_algebraic_degree_limit"))
        ));

        assert!(project(&root, &mut Budget::new(Limits::default())).is_ok());
    }
}
