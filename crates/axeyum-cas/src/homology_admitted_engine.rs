//! Complete source-bound integer homology with cumulative native admission.
//! Native checking is separate from kernel admission and WASM exposure.
use super::{Result, SimplicialComplex, boundary_matrix, count, reserve_list, slots};
use crate::normalforms_admitted::{
    IntegerMatrix, NormalformBudget, NormalformError as Error, NormalformLimit as Limit,
    SmithCertificate, smith_normal_form,
};

/// Independently recomputed integral homology invariants in degree order.
#[derive(Debug, PartialEq, Eq)]
pub struct HomologyReport {
    /// Complete simplex counts through the source's maximum dimension.
    pub simplex_counts: Vec<usize>,
    /// Free ranks in the same degree order.
    pub betti: Vec<usize>,
    /// Nontrivial positive Smith factors of the following boundary.
    pub torsion: Vec<Vec<i128>>,
    /// Checked alternating sum, agreeing for simplex counts and Betti values.
    pub euler_characteristic: i128,
}
/// Carried source, boundary Smith receipts and claimed invariants.
/// Fields alone establish no conclusion; call `verify` with an independent source.
#[derive(Debug)]
pub struct HomologyCertificate {
    /// Complete canonical complex, including vertex labels.
    pub complex: SimplicialComplex,
    /// Claimed full source dimension; never the authority for replay bounds.
    pub max_dimension: usize,
    /// Every boundary's Smith receipt, in degree order through dimension+1.
    pub smith: Vec<SmithCertificate>,
    /// Claimed complete invariant population.
    pub report: HomologyReport,
}
fn degree_count(complex: &SimplicialComplex, budget: &mut NormalformBudget) -> Result<usize> {
    budget.admit_conversion(
        count(complex.faces.len())?
            .checked_add(1)
            .ok_or(Limit::Work)?,
        0,
    )?;
    complex
        .max_dimension()
        .checked_add(1)
        .ok_or(Limit::AddressSpace.into())
}
fn complex_admission(
    complex: &SimplicialComplex,
    copy: bool,
    budget: &mut NormalformBudget,
) -> Result<()> {
    budget.admit_conversion(
        count(complex.faces.len())?
            .checked_add(1)
            .ok_or(Limit::Work)?,
        if copy { 128 } else { 0 },
    )?;
    for faces in complex.faces.values() {
        budget.admit_conversion(
            count(faces.len())?.checked_add(1).ok_or(Limit::Work)?,
            if copy { 128 } else { 0 },
        )?;
        for face in faces {
            let work = count(face.len())?.checked_add(4).ok_or(Limit::Work)?;
            let bytes = if copy {
                slots::<usize>(face.len())?
                    .checked_add(160)
                    .ok_or(Limit::Storage)?
            } else {
                0
            };
            budget.admit_conversion(work, bytes)?;
        }
    }
    Ok(())
}
fn bind_source(
    expected: &SimplicialComplex,
    carried: &SimplicialComplex,
    budget: &mut NormalformBudget,
) -> Result<()> {
    complex_admission(expected, false, budget)?;
    if expected != carried {
        return Err(Error::SourceMismatch);
    }
    Ok(())
}
fn population(
    dimension: usize,
    claimed_dimension: usize,
    smith: usize,
    counts: usize,
    betti: usize,
    torsion: usize,
) -> Result<()> {
    let degrees = dimension.checked_add(1).ok_or(Limit::AddressSpace)?;
    let boundaries = degrees.checked_add(1).ok_or(Limit::AddressSpace)?;
    if claimed_dimension != dimension
        || smith != boundaries
        || counts != degrees
        || betti != degrees
        || torsion != degrees
    {
        return Err(Error::InvalidCertificate);
    }
    Ok(())
}
fn composition_work(rows: usize, inner: usize, cols: usize) -> Result<u64> {
    let rows = count(rows)?;
    let cols = count(cols)?;
    let terms = count(inner)?.checked_mul(2).ok_or(Limit::Work)?;
    let visits = terms.checked_add(1).ok_or(Limit::Work)?;
    rows.checked_mul(cols)
        .and_then(|n| n.checked_mul(visits))
        .and_then(|n| n.checked_add(rows))
        .and_then(|n| n.checked_add(cols))
        .and_then(|n| n.checked_add(1))
        .ok_or_else(|| Limit::Work.into())
}
fn composition_zero(
    left: &IntegerMatrix,
    right: &IntegerMatrix,
    budget: &mut NormalformBudget,
) -> Result<()> {
    if left.cols() != right.rows() {
        return Err(Error::InvalidCertificate);
    }
    let work = composition_work(left.rows(), left.cols(), right.cols())?;
    budget.admit_conversion(work, 64)?;
    for row in 0..left.rows() {
        for col in 0..right.cols() {
            let mut sum = 0i128;
            for inner in 0..left.cols() {
                let product = left.data()[row][inner]
                    .checked_mul(right.data()[inner][col])
                    .ok_or(Error::Arithmetic)?;
                sum = sum.checked_add(product).ok_or(Error::Arithmetic)?;
            }
            if sum != 0 {
                return Err(Error::InvalidCertificate);
            }
        }
    }
    Ok(())
}
fn recompute(
    complex: &SimplicialComplex,
    smith: &[SmithCertificate],
    budget: &mut NormalformBudget,
) -> Result<HomologyReport> {
    let degrees = degree_count(complex, budget)?;
    if smith.len() != degrees.checked_add(1).ok_or(Limit::AddressSpace)? {
        return Err(Error::InvalidCertificate);
    }
    reserve_list::<usize>(smith.len(), count(smith.len())?, budget)?;
    let mut ranks = Vec::with_capacity(smith.len());
    for receipt in smith {
        let diagonal = &receipt.diagonal;
        let length = diagonal.rows().min(diagonal.cols());
        budget.admit_conversion(count(length)?.checked_add(1).ok_or(Limit::Work)?, 0)?;
        let rank = (0..length).filter(|&i| diagonal.data()[i][i] != 0).count();
        ranks.push(rank);
    }
    reserve_list::<usize>(degrees, count(degrees)?, budget)?;
    let mut simplex_counts = Vec::with_capacity(degrees);
    reserve_list::<usize>(degrees, count(degrees)?, budget)?;
    let mut betti = Vec::with_capacity(degrees);
    reserve_list::<Vec<i128>>(degrees, count(degrees)?, budget)?;
    let mut torsion = Vec::with_capacity(degrees);
    let (mut source_euler, mut betti_euler) = (0i128, 0i128);
    // The source dimension bounds all key lookups and invariant scans.
    let lookups = count(degrees)?
        .checked_mul(
            count(complex.faces.len())?
                .checked_add(1)
                .ok_or(Limit::Work)?,
        )
        .ok_or(Limit::Work)?;
    budget.admit_conversion(lookups, 0)?;
    for degree in 0..degrees {
        let n = complex.count(degree);
        let free = n
            .checked_sub(ranks[degree])
            .and_then(|n| n.checked_sub(ranks[degree + 1]))
            .ok_or(Error::InvalidCertificate)?;
        simplex_counts.push(n);
        betti.push(free);
        let diagonal = &smith[degree + 1].diagonal;
        let length = diagonal.rows().min(diagonal.cols());
        reserve_list::<i128>(length, count(length)?, budget)?;
        let mut factors = Vec::with_capacity(length);
        for i in 0..length {
            let value = diagonal.data()[i][i];
            if value > 1 {
                factors.push(value);
            }
        }
        torsion.push(factors);
        let n = i128::try_from(n).map_err(|_| Error::Arithmetic)?;
        let free = i128::try_from(free).map_err(|_| Error::Arithmetic)?;
        if degree % 2 == 0 {
            source_euler = source_euler.checked_add(n).ok_or(Error::Arithmetic)?;
            betti_euler = betti_euler.checked_add(free).ok_or(Error::Arithmetic)?;
        } else {
            source_euler = source_euler.checked_sub(n).ok_or(Error::Arithmetic)?;
            betti_euler = betti_euler.checked_sub(free).ok_or(Error::Arithmetic)?;
        }
    }
    if source_euler != betti_euler {
        return Err(Error::InvalidCertificate);
    }
    Ok(HomologyReport {
        simplex_counts,
        betti,
        torsion,
        euler_characteristic: source_euler,
    })
}
fn report_matches(
    claimed: &HomologyReport,
    expected: &HomologyReport,
    budget: &mut NormalformBudget,
) -> Result<()> {
    let mut work = count(expected.simplex_counts.len())?
        .checked_mul(3)
        .and_then(|n| n.checked_add(4))
        .ok_or(Limit::Work)?;
    budget.admit_conversion(work, 0)?;
    for factors in &expected.torsion {
        work = count(factors.len())?.checked_add(1).ok_or(Limit::Work)?;
        budget.admit_conversion(work, 0)?;
    }
    if claimed != expected {
        return Err(Error::InvalidCertificate);
    }
    Ok(())
}
impl HomologyCertificate {
    /// Rebuild and check complete integral homology against an independent source.
    ///
    /// Returns independently recomputed invariants; no kernel admission is implied.
    ///
    /// # Errors
    /// Returns source/population/identity/invariant rejection, exhausted shared
    /// admission, or checked machine-integer arithmetic refusal.
    pub fn verify(
        &self,
        expected: &SimplicialComplex,
        budget: &mut NormalformBudget,
    ) -> Result<HomologyReport> {
        budget.admit_conversion(8, 0)?;
        let dimension = degree_count(expected, budget)? - 1;
        population(
            dimension,
            self.max_dimension,
            self.smith.len(),
            self.report.simplex_counts.len(),
            self.report.betti.len(),
            self.report.torsion.len(),
        )?;
        bind_source(expected, &self.complex, budget)?;
        for (degree, receipt) in self.smith.iter().enumerate() {
            let boundary = boundary_matrix(expected, degree, budget)?;
            receipt.verify(&boundary, budget)?;
        }
        for pair in self.smith.windows(2) {
            composition_zero(&pair[0].source, &pair[1].source, budget)?;
        }
        let report = recompute(expected, &self.smith, budget)?;
        report_matches(&self.report, &report, budget)?;
        Ok(report)
    }
}
fn produce(
    complex: &SimplicialComplex,
    budget: &mut NormalformBudget,
) -> Result<HomologyCertificate> {
    let degrees = degree_count(complex, budget)?;
    let boundaries = degrees.checked_add(1).ok_or(Limit::AddressSpace)?;
    complex_admission(complex, true, budget)?;
    let source = complex.clone();
    reserve_list::<SmithCertificate>(boundaries, count(boundaries)?, budget)?;
    let mut smith = Vec::with_capacity(boundaries);
    for degree in 0..boundaries {
        let boundary = boundary_matrix(complex, degree, budget)?;
        smith.push(smith_normal_form(&boundary, budget)?);
    }
    let report = recompute(complex, &smith, budget)?;
    let certificate = HomologyCertificate {
        complex: source,
        max_dimension: degrees - 1,
        smith,
        report,
    };
    Ok(certificate)
}

/// Produce complete integral homology and independently replay before returning.
///
/// The caller's allowance covers source copies, boundaries, transforms, chain
/// arithmetic and both invariant derivations. Typed refusal returns no receipt.
///
/// # Errors
/// Returns shared quota/addressability refusal, checked arithmetic refusal or a
/// failed independent publication check. This is native checking, not kernel admission.
pub fn homology(
    complex: &SimplicialComplex,
    budget: &mut NormalformBudget,
) -> Result<HomologyCertificate> {
    let certificate = produce(complex, budget)?;
    certificate.verify(complex, budget)?;
    Ok(certificate)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::normalforms_admitted::NormalformLimits;
    use crate::{CasExpr, Matrix};
    fn budget() -> NormalformBudget {
        NormalformBudget::new(NormalformLimits::default())
    }
    fn complex(faces: &[&[usize]]) -> SimplicialComplex {
        let maximal = faces.iter().map(|face| face.to_vec()).collect::<Vec<_>>();
        super::super::from_maximal_simplices(&maximal, &mut budget()).unwrap()
    }
    #[test]
    fn ordinary_complexes_have_independently_known_integral_homology() {
        let fixtures = [
            (vec![], vec![0], 0),
            (vec![vec![0]], vec![1], 1),
            (vec![vec![0, 1]], vec![1, 0], 1),
            (vec![vec![0, 1], vec![1, 2], vec![0, 2]], vec![1, 1], 0),
            (vec![vec![0, 1, 2]], vec![1, 0, 0], 1),
            (
                vec![vec![0, 1, 2], vec![0, 1, 3], vec![0, 2, 3], vec![1, 2, 3]],
                vec![1, 0, 1],
                2,
            ),
        ];
        for (faces, betti, euler) in fixtures {
            let source = super::super::from_maximal_simplices(&faces, &mut budget()).unwrap();
            let certificate = homology(&source, &mut budget()).unwrap();
            assert_eq!(certificate.report.betti, betti);
            assert_eq!(certificate.report.euler_characteristic, euler);
            assert!(certificate.report.torsion.iter().all(Vec::is_empty));
            assert_eq!(
                certificate.verify(&source, &mut budget()).unwrap(),
                certificate.report
            );
        }
    }
    #[test]
    fn ordinary_projective_plane_retains_nontrivial_torsion() {
        let source = complex(&[
            &[0, 1, 2],
            &[0, 1, 4],
            &[0, 2, 3],
            &[0, 3, 5],
            &[0, 4, 5],
            &[1, 2, 5],
            &[1, 3, 4],
            &[1, 3, 5],
            &[2, 3, 4],
            &[2, 4, 5],
        ]);
        let certificate = homology(&source, &mut budget()).unwrap();
        assert_eq!(certificate.report.simplex_counts, vec![6, 15, 10]);
        assert_eq!(certificate.report.betti, vec![1, 0, 0]);
        assert_eq!(certificate.report.torsion, vec![vec![], vec![2], vec![]]);
        assert_eq!(certificate.report.euler_characteristic, 1);
        assert_eq!(
            certificate.verify(&source, &mut budget()).unwrap(),
            certificate.report
        );
    }
    #[test]
    fn unchanged_genuine_receipt_binds_labels_and_full_dimension() {
        let source = complex(&[&[0]]);
        let certificate = homology(&source, &mut budget()).unwrap();
        assert_eq!(
            certificate.verify(&complex(&[&[1]]), &mut budget()),
            Err(Error::SourceMismatch)
        );
        assert_eq!(
            certificate.verify(&complex(&[&[0, 1]]), &mut budget()),
            Err(Error::InvalidCertificate)
        );
        assert!(certificate.verify(&source, &mut budget()).is_ok());
    }
    #[test]
    fn zero_work_declines_both_production_and_genuine_import() {
        let source = complex(&[&[0]]);
        let certificate = homology(&source, &mut budget()).unwrap();
        let mut limited = NormalformBudget::new(NormalformLimits {
            work: 0,
            ..NormalformLimits::default()
        });
        assert!(matches!(
            homology(&source, &mut limited),
            Err(Error::Limit(Limit::Work))
        ));
        let mut limited = NormalformBudget::new(NormalformLimits {
            work: 0,
            ..NormalformLimits::default()
        });
        assert_eq!(
            certificate.verify(&source, &mut limited),
            Err(Error::Limit(Limit::Work))
        );
        assert!(certificate.verify(&source, &mut budget()).is_ok());
    }
    #[test]
    fn chain_work_admits_outer_visits_and_checked_products() {
        assert_eq!(composition_work(2, 0, 3), Ok(12));
        assert_eq!(composition_work(2, 1, 3), Ok(24));
        assert_eq!(
            composition_work(usize::MAX, usize::MAX, usize::MAX),
            Err(Error::Limit(Limit::Work))
        );
    }
    #[test]
    fn chain_zero_is_an_ordinary_integer_matrix_question() {
        let mut shared = budget();
        let one = shared
            .read_matrix(&Matrix::new(1, 1, vec![CasExpr::int(1)]).unwrap())
            .unwrap();
        let zero = shared
            .read_matrix(&Matrix::new(1, 1, vec![CasExpr::int(0)]).unwrap())
            .unwrap();
        assert_eq!(
            composition_zero(&one, &one, &mut shared),
            Err(Error::InvalidCertificate)
        );
        assert!(composition_zero(&one, &zero, &mut shared).is_ok());
        let mut limited = NormalformBudget::new(NormalformLimits {
            work: 0,
            ..NormalformLimits::default()
        });
        assert_eq!(
            composition_zero(&one, &zero, &mut limited),
            Err(Error::Limit(Limit::Work))
        );
    }
    #[test]
    fn complete_population_is_an_ordinary_shape_question() {
        assert!(population(0, 0, 2, 1, 1, 1).is_ok());
        for tuple in [
            (1, 2, 1, 1, 1),
            (0, 1, 1, 1, 1),
            (0, 3, 1, 1, 1),
            (0, 2, 0, 1, 1),
            (0, 2, 1, 0, 1),
            (0, 2, 1, 1, 2),
        ] {
            assert_eq!(
                population(0, tuple.0, tuple.1, tuple.2, tuple.3, tuple.4),
                Err(Error::InvalidCertificate)
            );
        }
    }
    #[test]
    fn invariant_comparison_is_an_ordinary_report_question() {
        let point = HomologyReport {
            simplex_counts: vec![1],
            betti: vec![1],
            torsion: vec![vec![]],
            euler_characteristic: 1,
        };
        let empty = HomologyReport {
            simplex_counts: vec![0],
            betti: vec![0],
            torsion: vec![vec![]],
            euler_characteristic: 0,
        };
        assert_eq!(
            report_matches(&point, &empty, &mut budget()),
            Err(Error::InvalidCertificate)
        );
        assert!(report_matches(&point, &point, &mut budget()).is_ok());
    }
    #[test]
    fn publication_needs_independently_measured_full_replay() {
        let source = complex(&[&[0, 1]]);
        let mut phase = budget();
        let genuine = produce(&source, &mut phase).unwrap();
        assert!(genuine.verify(&source, &mut budget()).is_ok());
        let mut limited = NormalformBudget::new(NormalformLimits {
            work: phase.usage().work,
            ..NormalformLimits::default()
        });
        assert!(matches!(
            homology(&source, &mut limited),
            Err(Error::Limit(Limit::Work))
        ));
        assert!(homology(&source, &mut budget()).is_ok());
    }
}
