//! Admitted complex expansion and integer boundary construction.
//!
//! These are prerequisites for admitted homology, not a homology producer.
//! One caller-owned normal-form allowance can continue through Smith reduction
//! and replay. Work/storage are cumulative nominal charges, not hard heap/time
//! limits. Face metadata consumes work/storage; coefficients count numeric grids.
/// Complete source-bound integral homology under the same allowance.
#[path = "homology_admitted_engine.rs"]
pub mod engine;

use std::collections::{BTreeMap, BTreeSet};

use super::SimplicialComplex;
use crate::normalforms_admitted::{NormalformBudget, NormalformError, NormalformLimit};
use crate::{CasExpr, Matrix};

type Result<T> = std::result::Result<T, NormalformError>;
fn count(value: usize) -> Result<u64> {
    u64::try_from(value).map_err(|_| NormalformLimit::AddressSpace.into())
}
fn slots<T>(length: usize) -> Result<u64> {
    let bytes = length
        .checked_mul(size_of::<T>())
        .ok_or(NormalformLimit::AddressSpace)?;
    if bytes > isize::MAX as usize {
        return Err(NormalformLimit::AddressSpace.into());
    }
    count(bytes)
}
fn reserve_list<T>(length: usize, work: u64, budget: &mut NormalformBudget) -> Result<()> {
    let bytes = slots::<T>(length)?
        .checked_add(32)
        .ok_or(NormalformLimit::Storage)?;
    budget.admit_conversion(work, bytes)
}

/// Expand maximal simplices in deterministic canonical order, under admission.
///
/// Sorting/deduplication preserves the existing complex semantics. Subsets are
/// enumerated with an admitted Boolean counter rather than a fixed-width mask.
/// Repeated faces spend work and nominal storage even when set insertion dedups
/// them. This produces a complex only; it establishes no homology conclusion.
///
/// # Errors
/// Returns cumulative work/storage or target-addressability refusal.
pub fn from_maximal_simplices(
    maximal: &[Vec<usize>],
    budget: &mut NormalformBudget,
) -> Result<SimplicialComplex> {
    budget.admit_conversion(
        count(maximal.len())?
            .checked_add(1)
            .ok_or(NormalformLimit::Work)?,
        128,
    )?;
    let mut faces: BTreeMap<usize, BTreeSet<Vec<usize>>> = BTreeMap::new();
    let mut attempted = 0u64;
    for simplex in maximal {
        let raw = count(simplex.len())?;
        let sorting = raw
            .checked_mul(raw)
            .and_then(|n| n.checked_add(raw))
            .and_then(|n| n.checked_add(1))
            .ok_or(NormalformLimit::Work)?;
        reserve_list::<usize>(simplex.len(), sorting, budget)?;
        let mut vertices = simplex.clone();
        vertices.sort_unstable();
        vertices.dedup();
        if vertices.is_empty() {
            continue;
        }
        let width = count(vertices.len())?;
        reserve_list::<bool>(vertices.len(), width, budget)?;
        let mut selected = vec![false; vertices.len()];
        loop {
            // Charge the counter scan, subset scan, comparisons and metadata
            // before any traversal/allocation. The linear comparison allowance
            // is conservative relative to the retained ordered-set population.
            let work = attempted
                .checked_add(3)
                .and_then(|n| n.checked_mul(width))
                .ok_or(NormalformLimit::Work)?;
            budget.admit_conversion(work, 128)?;
            let mut position = 0;
            while position < selected.len() && selected[position] {
                selected[position] = false;
                position += 1;
            }
            if position == selected.len() {
                break;
            }
            selected[position] = true;
            let length = selected.iter().filter(|&&yes| yes).count();
            reserve_list::<usize>(length, count(length)?, budget)?;
            let mut face = Vec::with_capacity(length);
            for (&vertex, &yes) in vertices.iter().zip(&selected) {
                if yes {
                    face.push(vertex);
                }
            }
            faces.entry(length - 1).or_default().insert(face);
            attempted = attempted.checked_add(1).ok_or(NormalformLimit::Work)?;
        }
    }
    Ok(SimplicialComplex { faces })
}

/// Construct the canonical integral boundary with the caller's shared budget.
///
/// Face/index storage, per-face deletion scratch, dense scalar storage and its
/// numeric-cell allowance are admitted before allocation. Index keys borrow the
/// canonical faces. Empty axes retain their dimensions. No symbolic fallback
/// or homology conclusion is introduced.
///
/// # Errors
/// Returns quota/addressability refusal, or invalid shape if closure is broken.
pub fn boundary_matrix(
    complex: &SimplicialComplex,
    degree: usize,
    budget: &mut NormalformBudget,
) -> Result<Matrix> {
    budget.admit_conversion(2, 64)?;
    let column_faces = complex.faces.get(&degree);
    let row_faces = degree.checked_sub(1).and_then(|k| complex.faces.get(&k));
    let rows = row_faces.map_or(0, BTreeSet::len);
    let cols = column_faces.map_or(0, BTreeSet::len);
    budget.admit_matrix(rows, cols)?;
    let cells = rows
        .checked_mul(cols)
        .ok_or(NormalformLimit::AddressSpace)?;
    reserve_list::<CasExpr>(cells, count(cells)?, budget)?;
    let row_count = count(rows)?;
    let index_bytes = row_count.checked_mul(128).ok_or(NormalformLimit::Storage)?;
    let key_work = row_count
        .checked_mul(row_count.checked_add(1).ok_or(NormalformLimit::Work)?)
        .and_then(|n| n.checked_mul(count(degree).ok()?))
        .ok_or(NormalformLimit::Work)?;
    budget.admit_conversion(key_work, index_bytes)?;
    let row_index: BTreeMap<&[usize], usize> = row_faces
        .into_iter()
        .flat_map(|set| set.iter())
        .enumerate()
        .map(|(i, face)| (face.as_slice(), i))
        .collect();
    let mut data = vec![CasExpr::zero(); cells];
    if degree != 0 {
        for (col, simplex) in column_faces
            .into_iter()
            .flat_map(|set| set.iter())
            .enumerate()
        {
            for omitted in 0..simplex.len() {
                let work = count(simplex.len())?
                    .checked_mul(row_count.checked_add(2).ok_or(NormalformLimit::Work)?)
                    .ok_or(NormalformLimit::Work)?;
                reserve_list::<usize>(simplex.len(), work, budget)?;
                let mut face = Vec::with_capacity(simplex.len() - 1);
                face.extend(
                    simplex
                        .iter()
                        .enumerate()
                        .filter_map(|(i, &v)| (i != omitted).then_some(v)),
                );
                let row = *row_index
                    .get(face.as_slice())
                    .ok_or(NormalformError::InvalidShape)?;
                data[row * cols + col] = CasExpr::int(if omitted % 2 == 0 { 1 } else { -1 });
            }
        }
    }
    Matrix::new(rows, cols, data).ok_or(NormalformError::InvalidShape)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::normalforms_admitted::NormalformLimits;
    fn budget() -> NormalformBudget {
        NormalformBudget::new(NormalformLimits::default())
    }
    fn triangle() -> Vec<Vec<usize>> {
        vec![vec![2, 0, 1, 1], vec![1, 0], vec![]]
    }
    #[test]
    fn expansion_matches_ordinary_canonical_complexes() {
        for maximal in [
            vec![],
            vec![vec![3]],
            triangle(),
            vec![vec![0, 1], vec![1, 2], vec![2, 3], vec![3, 0]],
        ] {
            let expected = SimplicialComplex::from_maximal_simplices(&maximal).unwrap();
            let actual = from_maximal_simplices(&maximal, &mut budget()).unwrap();
            assert_eq!(actual, expected);
        }
    }
    #[test]
    fn expansion_work_refusal_has_a_positive_control() {
        let mut limited = NormalformBudget::new(NormalformLimits {
            work: 0,
            ..NormalformLimits::default()
        });
        assert_eq!(
            from_maximal_simplices(&triangle(), &mut limited),
            Err(NormalformLimit::Work.into())
        );
        assert!(from_maximal_simplices(&triangle(), &mut budget()).is_ok());
    }
    #[test]
    fn expansion_storage_refusal_has_a_positive_control() {
        let mut limited = NormalformBudget::new(NormalformLimits {
            storage_bytes: 0,
            ..NormalformLimits::default()
        });
        assert_eq!(
            from_maximal_simplices(&triangle(), &mut limited),
            Err(NormalformLimit::Storage.into())
        );
        assert!(from_maximal_simplices(&triangle(), &mut budget()).is_ok());
    }
    #[test]
    fn repeated_expansion_keeps_one_allowance() {
        let mut probe = budget();
        from_maximal_simplices(&triangle(), &mut probe).unwrap();
        let work = probe.usage().work;
        let mut shared = NormalformBudget::new(NormalformLimits {
            work: work * 2 - 1,
            ..NormalformLimits::default()
        });
        from_maximal_simplices(&triangle(), &mut shared).unwrap();
        assert_eq!(
            from_maximal_simplices(&triangle(), &mut shared),
            Err(NormalformLimit::Work.into())
        );
    }
    #[test]
    fn boundaries_match_ordinary_sources_including_empty_axes() {
        for maximal in [vec![], vec![vec![3]], triangle()] {
            let mut shared = budget();
            let complex = from_maximal_simplices(&maximal, &mut shared).unwrap();
            for degree in 0..=3 {
                let actual = boundary_matrix(&complex, degree, &mut shared).unwrap();
                let expected = super::super::boundary_matrix(&complex, degree).unwrap();
                assert_eq!(actual, expected);
            }
        }
    }
    #[test]
    fn addressability_is_checked_without_allocating_a_list() {
        assert_eq!(
            slots::<u8>(isize::MAX as usize + 1),
            Err(NormalformLimit::AddressSpace.into())
        );
        assert_eq!(slots::<u8>(2), Ok(2));
    }
    #[test]
    fn point_expansion_admits_every_copy_and_counter_phase() {
        let point = vec![vec![0]];
        let mut limited = NormalformBudget::new(NormalformLimits {
            storage_bytes: 480,
            ..NormalformLimits::default()
        });
        assert_eq!(
            from_maximal_simplices(&point, &mut limited),
            Err(NormalformLimit::Storage.into())
        );
        let mut admitted = NormalformBudget::new(NormalformLimits {
            storage_bytes: 512,
            ..NormalformLimits::default()
        });
        assert_eq!(
            from_maximal_simplices(&point, &mut admitted)
                .unwrap()
                .count(0),
            1
        );
    }
    #[test]
    fn edge_boundary_admits_index_payload_and_deletion_scratch() {
        let edge = SimplicialComplex::from_maximal_simplices(&[vec![0, 1]]).unwrap();
        // Keep the ordinary profile portable across target scalar/vector layouts.
        let layout = 2 * size_of::<CasExpr>() as u64 + 4 * size_of::<usize>() as u64;
        let mut limited = NormalformBudget::new(NormalformLimits {
            storage_bytes: 520 + layout,
            ..NormalformLimits::default()
        });
        assert_eq!(
            boundary_matrix(&edge, 1, &mut limited),
            Err(NormalformLimit::Storage.into())
        );
        let mut admitted = NormalformBudget::new(NormalformLimits {
            storage_bytes: 640 + layout,
            ..NormalformLimits::default()
        });
        assert_eq!(
            boundary_matrix(&edge, 1, &mut admitted).unwrap(),
            super::super::boundary_matrix(&edge, 1).unwrap()
        );
    }
    #[test]
    fn boundary_cells_are_admitted_with_a_positive_control() {
        let complex = SimplicialComplex::from_maximal_simplices(&triangle()).unwrap();
        let mut limited = NormalformBudget::new(NormalformLimits {
            coefficients: 0,
            ..NormalformLimits::default()
        });
        assert_eq!(
            boundary_matrix(&complex, 1, &mut limited),
            Err(NormalformLimit::Coefficients.into())
        );
        assert!(boundary_matrix(&complex, 1, &mut budget()).is_ok());
    }
}
