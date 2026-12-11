use super::*;
fn integer(value: i128) -> Rational {
    Rational::integer(value)
}
fn budget() -> RootBudget {
    RootBudget::new(RootLimits::default())
}
#[test]
fn finite_native_counts_and_complete_intervals_agree() {
    for input in [
        vec![7],
        vec![-1, 1],
        vec![-2, 0, 1],
        vec![1, -2, 1],
        vec![1, 0, 1],
        vec![0, -1, 0, 1],
    ] {
        let coefficients: Vec<_> = input.into_iter().map(integer).collect();
        let mut shared = budget();
        let mut analysis = RootAnalysis::from_coefficients(&coefficients, &mut shared).unwrap();
        assert_eq!(
            analysis
                .count(integer(-4), integer(4), &mut shared)
                .unwrap(),
            crate::sturm::count_real_roots_in(&coefficients, integer(-4), integer(4)).unwrap()
        );
        let intervals = analysis.isolate(&mut shared).unwrap();
        assert_eq!(
            intervals.len(),
            crate::sturm::isolate_real_roots(&coefficients)
                .unwrap()
                .len()
        );
        for (lower, upper) in intervals {
            assert_eq!(
                crate::sturm::count_real_roots_in(&coefficients, lower, upper),
                Some(1)
            );
        }
    }
}
#[test]
fn expression_degree_is_refused_before_dense_growth() {
    let expression = CasExpr::var("x").pow(2);
    let mut limited = RootBudget::new(RootLimits {
        max_degree: 1,
        ..RootLimits::default()
    });
    assert!(matches!(
        RootAnalysis::from_expr(&expression, "x", &mut limited),
        Err(RootError::Limit(RootLimit::Degree))
    ));
    assert_eq!(limited.usage().coefficients, 0);
    let mut shared = budget();
    let analysis = RootAnalysis::from_expr(&expression, "x", &mut shared).unwrap();
    assert_eq!(
        analysis.coefficients(),
        &[integer(0), integer(0), integer(1)]
    );
    assert!(shared.usage().normalization_nodes > 0);
    assert!(shared.usage().normalization_term_work > 0);
    assert!(shared.usage().work >= shared.usage().normalization_term_work);
}
#[test]
fn zero_constant_and_empty_interval_scopes_are_explicit() {
    let mut shared = budget();
    let mut zero = RootAnalysis::from_coefficients(&[], &mut shared).unwrap();
    assert_eq!(zero.count(integer(0), integer(0), &mut shared), Ok(0));
    assert_eq!(
        zero.count(integer(0), integer(1), &mut shared),
        Err(RootError::InfiniteRoots)
    );
    assert_eq!(zero.isolate(&mut shared), Err(RootError::InfiniteRoots));
    let mut constant = RootAnalysis::from_coefficients(&[integer(7)], &mut shared).unwrap();
    assert_eq!(constant.count(integer(1), integer(-1), &mut shared), Ok(0));
    assert!(constant.isolate(&mut shared).unwrap().is_empty());
    assert!(
        constant
            .approximate(integer(1), &mut shared)
            .unwrap()
            .is_empty()
    );
    assert_eq!(
        constant.approximate(integer(0), &mut shared),
        Err(RootError::NonPositiveWidth)
    );
}
#[test]
fn approximations_satisfy_an_independent_small_reference_enclosure() {
    let mut shared = budget();
    let mut roots =
        RootAnalysis::from_coefficients(&[integer(-2), integer(0), integer(1)], &mut shared)
            .unwrap();
    let width = Rational::new(1, 100);
    let approximations = roots.approximate(width, &mut shared).unwrap();
    assert_eq!(approximations.len(), 2);
    // Independently check rational enclosures of sqrt(2), then bound error
    // against both endpoints of the enclosure rather than our Sturm chain.
    let low = Rational::new(1_414_213, 1_000_000);
    let high = Rational::new(1_414_214, 1_000_000);
    assert_eq!(
        low.checked_mul(low).unwrap().checked_cmp(&integer(2)),
        Some(Ordering::Less)
    );
    assert_eq!(
        high.checked_mul(high).unwrap().checked_cmp(&integer(2)),
        Some(Ordering::Greater)
    );
    for (value, (lower, upper)) in approximations.iter().zip([
        (high.checked_neg().unwrap(), low.checked_neg().unwrap()),
        (low, high),
    ]) {
        for endpoint in [lower, upper] {
            let difference = value.checked_sub(endpoint).unwrap();
            let absolute = if difference.numerator() < 0 {
                difference.checked_neg().unwrap()
            } else {
                difference
            };
            assert!(absolute.checked_cmp(&width).unwrap() != Ordering::Greater);
        }
    }
}
#[test]
fn shared_work_and_iteration_refusals_return_no_partial_result() {
    let mut shared = budget();
    let mut analysis =
        RootAnalysis::from_coefficients(&[integer(-2), integer(0), integer(1)], &mut shared)
            .unwrap();
    let mut no_work = RootBudget::new(RootLimits {
        max_work: 0,
        ..RootLimits::default()
    });
    assert_eq!(
        analysis.isolate(&mut no_work),
        Err(RootError::Limit(RootLimit::Work))
    );
    let mut no_iterations = RootBudget::new(RootLimits {
        max_iterations: 0,
        ..RootLimits::default()
    });
    assert_eq!(
        analysis.approximate(Rational::new(1, 100), &mut no_iterations),
        Err(RootError::Limit(RootLimit::Iterations))
    );
    let mut no_coefficients = RootBudget::new(RootLimits {
        max_coefficients: 0,
        ..RootLimits::default()
    });
    assert!(matches!(
        RootAnalysis::from_coefficients(&[integer(1)], &mut no_coefficients),
        Err(RootError::Limit(RootLimit::Coefficients))
    ));
    let mut exhausted = RootBudget::new(RootLimits {
        max_work: 1,
        ..RootLimits::default()
    });
    assert!(RootAnalysis::from_expr(&CasExpr::var("x"), "x", &mut exhausted).is_err());
    assert!(exhausted.usage().work <= 1);
}

#[test]
fn normalization_allowance_is_shared_across_preparations() {
    let mut limits = RootLimits::default();
    limits.polynomial.max_nodes = 1;
    let mut shared = RootBudget::new(limits);
    RootAnalysis::from_expr(&CasExpr::int(7), "x", &mut shared).unwrap();
    assert!(matches!(
        RootAnalysis::from_expr(&CasExpr::int(7), "x", &mut shared),
        Err(RootError::NormalizationLimited(PolynomialLimit::Nodes))
    ));
    assert_eq!(shared.usage().normalization_nodes, 1);
}
#[test]
fn refinement_iteration_refusal_cannot_publish_an_estimate() {
    let mut shared = budget();
    let mut analysis =
        RootAnalysis::from_coefficients(&[integer(-2), integer(0), integer(1)], &mut shared)
            .unwrap();
    let limits = RootLimits {
        max_iterations: 3,
        ..RootLimits::default()
    };
    assert_eq!(
        analysis
            .isolate(&mut RootBudget::new(limits))
            .unwrap()
            .len(),
        2
    );
    assert_eq!(
        analysis.approximate(Rational::new(1, 100), &mut RootBudget::new(limits)),
        Err(RootError::Limit(RootLimit::Iterations))
    );
}

#[test]
fn promoted_scalar_inputs_decline_before_machine_analysis() {
    // Genuine native wide arithmetic produces a valid rational value.
    let wide = Rational::integer(i128::MAX)
        .wide_mul(Rational::integer(2))
        .unwrap();
    assert!(wide.is_big());
    let mut budget = RootBudget::new(RootLimits::default());
    assert!(matches!(
        RootAnalysis::from_coefficients(&[wide], &mut budget),
        Err(RootError::WideInput)
    ));
    assert!(matches!(
        RootAnalysis::from_expr(&CasExpr::Const(wide), "x", &mut budget),
        Err(RootError::WideInput)
    ));
    let mut analysis = RootAnalysis::from_coefficients(
        &[
            Rational::integer(-2),
            Rational::zero(),
            Rational::integer(1),
        ],
        &mut budget,
    )
    .unwrap();
    assert_eq!(
        analysis.count(wide, Rational::integer(2), &mut budget),
        Err(RootError::WideInput)
    );
    assert_eq!(
        analysis.count(Rational::integer(-2), wide, &mut budget),
        Err(RootError::WideInput)
    );
    assert_eq!(
        analysis.approximate(wide, &mut budget),
        Err(RootError::WideInput)
    );
    assert_eq!(
        analysis.count(Rational::integer(-2), Rational::integer(2), &mut budget),
        Ok(2)
    );
    // The standalone normalizer keeps its existing wide-constant behavior.
    assert!(matches!(
        crate::normalize_with_limits(&CasExpr::Const(wide), crate::PolynomialLimits::default()),
        crate::PolynomialNormalization::Normalized(_)
    ));
}
