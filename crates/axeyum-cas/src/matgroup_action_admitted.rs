//! Admitted matrix action construction and source-bound action/order replay.
use super::{
    MatrixBudget, MatrixError, action_points_admitted, determinant_mod_p_admitted, inverse, product,
};
use crate::matgroup::{
    ActionCertificate, ActionCertificateFailure, ActionKind, FpMatrix, MatrixGroup,
};
use crate::permgroup::{
    GroupBuildError, GroupCheckError, GroupLimit, OrderCertificate, PermutationGroup,
};
use crate::permutation::Permutation;

/// Invalid action/source data, unavailable field evidence or admitted refusal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MatrixActionError {
    /// Matrix/field validation or shared admission refused an operation.
    Matrix(MatrixError),
    /// One source generator failed matrix/field/admission checks.
    Generator {
        /// Ordered source generator index.
        index: usize,
        /// Exact native reason, including resource refusals.
        reason: MatrixError,
    },
    /// The supplied action data failed an independently recomputed obligation.
    Invalid(ActionCertificateFailure),
    /// Action images and the ordered source of the group receipt disagree.
    GroupSourceMismatch,
    /// Downstream construction declined or found an invalid action degree.
    GroupBuild(GroupBuildError),
    /// Downstream order replay declined or rejected an obligation.
    GroupCheck(GroupCheckError),
}
impl From<MatrixError> for MatrixActionError {
    fn from(value: MatrixError) -> Self {
        Self::Matrix(value)
    }
}
impl From<GroupLimit> for MatrixActionError {
    fn from(value: GroupLimit) -> Self {
        Self::Matrix(MatrixError::Group(value))
    }
}
fn number(n: usize) -> Result<u64, MatrixActionError> {
    u64::try_from(n).map_err(|_| MatrixError::AddressSpace.into())
}
fn dimension(n: usize, budget: &mut MatrixBudget) -> Result<(), MatrixActionError> {
    budget.work(1)?;
    if n == 0 {
        return Err(MatrixError::InvalidDimension.into());
    }
    if number(n)? > budget.limits.max_dimension {
        return Err(MatrixError::DimensionLimit.into());
    }
    Ok(())
}
fn validate_generators(
    p: i128,
    n: usize,
    generators: &[FpMatrix],
    budget: &mut MatrixBudget,
) -> Result<(), MatrixActionError> {
    for (index, matrix) in generators.iter().enumerate() {
        budget.work(1)?;
        if matrix.len() != n {
            return Err(MatrixActionError::Invalid(
                ActionCertificateFailure::InvalidGeneratorMatrix {
                    generator_index: index,
                },
            ));
        }
        let det = determinant_mod_p_admitted(matrix, p, budget)
            .map_err(|reason| MatrixActionError::Generator { index, reason })?;
        if det == 0 {
            return Err(MatrixActionError::Invalid(
                ActionCertificateFailure::SingularGenerator {
                    generator_index: index,
                },
            ));
        }
    }
    Ok(())
}
fn clone_generators(
    generators: &[FpMatrix],
    budget: &mut MatrixBudget,
) -> Result<Vec<FpMatrix>, MatrixActionError> {
    let mut headers = number(generators.len())?
        .checked_add(1)
        .ok_or(MatrixError::AddressSpace)?;
    let mut cells = 0u64;
    for matrix in generators {
        budget.work(1)?;
        headers = headers
            .checked_add(number(matrix.len())?)
            .ok_or(MatrixError::AddressSpace)?;
        for row in matrix {
            budget.work(1)?;
            cells = cells
                .checked_add(number(row.len())?)
                .ok_or(MatrixError::AddressSpace)?;
        }
    }
    let copy_bytes = cells
        .checked_mul(size_of::<i128>() as u64)
        .and_then(|v| {
            headers
                .checked_mul(size_of::<Vec<i128>>() as u64)?
                .checked_add(v)
        })
        .and_then(|v| v.checked_mul(2))
        .ok_or(MatrixError::AddressSpace)?;
    budget.bytes(copy_bytes)?;
    budget.work(
        cells
            .checked_add(headers)
            .ok_or(MatrixError::AddressSpace)?,
    )?;
    Ok(generators.to_vec())
}
fn map_point(
    matrix: &FpMatrix,
    point: &[i128],
    p: u128,
    action: ActionKind,
    generator: usize,
    budget: &mut MatrixBudget,
) -> Result<Vec<i128>, MatrixActionError> {
    let n = number(point.len())?;
    let bytes = n
        .checked_mul(size_of::<i128>() as u64)
        .and_then(|v| v.checked_add(size_of::<Vec<i128>>() as u64))
        .and_then(|v| v.checked_mul(2))
        .ok_or(MatrixError::AddressSpace)?;
    budget.bytes(bytes)?;
    budget.work(n)?;
    let mut out = vec![0i128; point.len()];
    for (row, target) in matrix.iter().zip(&mut out) {
        budget.work(1)?;
        let mut value = 0u128;
        for (&a, &b) in row.iter().zip(point) {
            let term = product(a.unsigned_abs(), b.unsigned_abs(), p, budget)?;
            budget.work(1)?;
            // Both residues are below a validated positive i128 modulus.
            value = (value + term) % p;
        }
        *target = i128::try_from(value).map_err(|_| MatrixError::AddressSpace)?;
    }
    if action == ActionKind::Projective {
        budget.work(n)?;
        let entry = out
            .iter()
            .find(|&&v| v != 0)
            .ok_or(MatrixActionError::Invalid(
                ActionCertificateFailure::ActionNotBijective {
                    generator_index: generator,
                },
            ))?
            .unsigned_abs();
        let inv = inverse(entry, p, budget)?;
        for value in &mut out {
            *value = i128::try_from(product(value.unsigned_abs(), inv, p, budget)?)
                .map_err(|_| MatrixError::AddressSpace)?;
        }
    }
    Ok(out)
}
fn images(
    p: i128,
    action: ActionKind,
    generators: &[FpMatrix],
    points: &[Vec<i128>],
    budget: &mut MatrixBudget,
) -> Result<Vec<Permutation>, MatrixActionError> {
    let count = number(generators.len())?;
    let degree = number(points.len())?;
    budget
        .group
        .external_storage(0, count.checked_add(1).ok_or(MatrixError::AddressSpace)?)?;
    budget.work(count)?;
    let mut out = Vec::with_capacity(generators.len());
    for (index, matrix) in generators.iter().enumerate() {
        // Image vector and the bijection constructor's temporary seen array.
        budget.group.external_storage(degree, 2)?;
        let mut image = Vec::with_capacity(points.len());
        for point in points {
            let mapped = map_point(matrix, point, p.unsigned_abs(), action, index, budget)?;
            let comparisons = u64::from(usize::BITS - points.len().leading_zeros()) + 1;
            budget.work(
                number(point.len())?
                    .checked_add(1)
                    .and_then(|n| n.checked_mul(comparisons))
                    .ok_or(MatrixError::AddressSpace)?,
            )?;
            let target = points.binary_search(&mapped).map_err(|_| {
                MatrixActionError::Invalid(ActionCertificateFailure::ActionNotBijective {
                    generator_index: index,
                })
            })?;
            image.push(target);
        }
        budget.work(degree.checked_mul(2).ok_or(MatrixError::AddressSpace)?)?;
        out.push(
            Permutation::from_images(image).ok_or(MatrixActionError::Invalid(
                ActionCertificateFailure::ActionNotBijective {
                    generator_index: index,
                },
            ))?,
        );
    }
    Ok(out)
}
fn clone_images(
    images: &[Permutation],
    budget: &mut MatrixBudget,
) -> Result<Vec<Permutation>, MatrixActionError> {
    let mut slots = 0u64;
    for image in images {
        budget.work(1)?;
        slots = slots
            .checked_add(number(image.len())?)
            .ok_or(MatrixError::AddressSpace)?;
    }
    budget.group.external_storage(
        slots,
        number(images.len())?
            .checked_add(1)
            .ok_or(MatrixError::AddressSpace)?,
    )?;
    budget.work(slots)?;
    Ok(images.to_vec())
}
fn check_points(expected: &[Vec<i128>], actual: &[Vec<i128>]) -> Result<(), MatrixActionError> {
    if expected != actual {
        return Err(MatrixActionError::Invalid(
            ActionCertificateFailure::PointsMismatch,
        ));
    }
    Ok(())
}
fn check_images(expected: &[Permutation], actual: &[Permutation]) -> Result<(), MatrixActionError> {
    if expected.len() != actual.len() {
        return Err(MatrixActionError::Invalid(
            ActionCertificateFailure::GeneratorCountMismatch,
        ));
    }
    for (index, (expected_image, actual_image)) in expected.iter().zip(actual).enumerate() {
        if expected_image != actual_image {
            return Err(MatrixActionError::Invalid(
                ActionCertificateFailure::ImageMismatch {
                    generator_index: index,
                },
            ));
        }
    }
    Ok(())
}
fn check_sources(
    expected_degree: usize,
    expected: &[Permutation],
    actual_degree: usize,
    actual: &[Permutation],
) -> Result<(), MatrixActionError> {
    if expected_degree != actual_degree || expected != actual {
        return Err(MatrixActionError::GroupSourceMismatch);
    }
    Ok(())
}
fn comparison_work(
    degree: usize,
    count: usize,
    budget: &mut MatrixBudget,
) -> Result<(), MatrixActionError> {
    budget.work(
        number(degree)?
            .checked_add(1)
            .and_then(|n| n.checked_mul(number(count).ok()?))
            .ok_or(MatrixError::AddressSpace)?,
    )?;
    Ok(())
}
/// Construct complete matrix-to-permutation action data without computing order.
///
/// Recheck the returned action before publishing a verified result. This route
/// remains separate from downstream group/order construction and its limits.
///
/// # Errors
/// Invalid matrix/field data, unavailable exact evidence or admission refusal.
pub fn matrix_action_admitted(
    p: i128,
    n: usize,
    generators: &[FpMatrix],
    action: ActionKind,
    budget: &mut MatrixBudget,
) -> Result<ActionCertificate, MatrixActionError> {
    dimension(n, budget)?;
    validate_generators(p, n, generators, budget)?;
    let points = action_points_admitted(p, n, action, budget)?;
    let generator_images = images(p, action, generators, &points, budget)?;
    let originals = clone_generators(generators, budget)?;
    Ok(ActionCertificate {
        p,
        n,
        action,
        points,
        generators: originals,
        generator_images,
    })
}

impl MatrixGroup {
    /// Construct an admitted action and a claimed permutation-group structure.
    ///
    /// Vector action is faithful; projective order is only the action image's
    /// order. Replay the action and order before publishing a certified result.
    ///
    /// # Errors
    /// Invalid input, unavailable field evidence, admission or group construction
    /// refusal is typed; a singular matrix never constructs an action.
    pub fn from_generators_admitted(
        p: i128,
        n: usize,
        generators: &[FpMatrix],
        action: ActionKind,
        budget: &mut MatrixBudget,
    ) -> Result<Self, MatrixActionError> {
        let action_certificate = matrix_action_admitted(p, n, generators, action, budget)?;
        let group_images = clone_images(&action_certificate.generator_images, budget)?;
        let permutation_group = PermutationGroup::from_generators_admitted(
            group_images,
            action_certificate.points.len(),
            budget.group_mut(),
        )
        .map_err(MatrixActionError::GroupBuild)?;
        Ok(Self {
            action_certificate,
            permutation_group,
        })
    }
    /// Replay the carried action and order and bind the stored group source.
    ///
    /// # Errors
    /// A failed obligation or cumulative resource refusal is returned unchanged.
    pub fn verify_admitted(&self, budget: &mut MatrixBudget) -> Result<(), MatrixActionError> {
        verify_matrix_action_and_order_admitted(
            &self.action_certificate,
            self.permutation_group.order_certificate(),
            budget,
        )?;
        comparison_work(
            self.action_certificate.points.len(),
            self.action_certificate.generator_images.len(),
            budget,
        )?;
        check_sources(
            self.action_certificate.points.len(),
            &self.action_certificate.generator_images,
            self.permutation_group.degree(),
            self.permutation_group.generators(),
        )
    }
}
impl ActionCertificate {
    /// Reconstruct canonical points and every matrix-induced image independently
    /// of the supplied point/image data, under the shared allowance.
    ///
    /// # Errors
    /// Invalid action data, missing exact field evidence or admission refusal.
    pub fn verify_admitted(&self, budget: &mut MatrixBudget) -> Result<(), MatrixActionError> {
        dimension(self.n, budget)?;
        let points = action_points_admitted(self.p, self.n, self.action, budget)?;
        comparison_work(self.n, points.len(), budget)?;
        check_points(&points, &self.points)?;
        validate_generators(self.p, self.n, &self.generators, budget)?;
        let expected = images(self.p, self.action, &self.generators, &points, budget)?;
        comparison_work(points.len(), expected.len(), budget)?;
        check_images(&expected, &self.generator_images)
    }
}
/// Check a complete action/order pair, including the ordered generator binding.
///
/// This is suitable for genuine producer output and imported receipt data. It
/// establishes native source-bound replay, not kernel admission.
///
/// # Errors
/// Invalid action/source/order data or a shared cumulative allowance refusal.
pub fn verify_matrix_action_and_order_admitted(
    action: &ActionCertificate,
    order: &OrderCertificate,
    budget: &mut MatrixBudget,
) -> Result<(), MatrixActionError> {
    action.verify_admitted(budget)?;
    comparison_work(action.points.len(), action.generator_images.len(), budget)?;
    check_sources(
        action.points.len(),
        &action.generator_images,
        order.degree,
        &order.original_generators,
    )?;
    order
        .verify_admitted(budget.group_mut())
        .map_err(MatrixActionError::GroupCheck)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::matgroup::MatrixLimits;
    use crate::permgroup::GroupLimits;
    fn budget() -> MatrixBudget {
        MatrixBudget::new(MatrixLimits::default(), GroupLimits::default())
    }
    fn generators() -> Vec<FpMatrix> {
        vec![vec![vec![1, 1], vec![0, 1]], vec![vec![0, 1], vec![1, 0]]]
    }
    #[test]
    fn ordinary_actions_match_legacy_and_replay_genuine_data() {
        for p in [2, 3] {
            for action in [ActionKind::Vector, ActionKind::Projective] {
                let mut b = budget();
                let group =
                    MatrixGroup::from_generators_admitted(p, 2, &generators(), action, &mut b)
                        .unwrap();
                group.verify_admitted(&mut b).unwrap();
                let legacy = MatrixGroup::build(p, 2, generators(), action).unwrap();
                assert_eq!(group.action_certificate(), legacy.action_certificate());
                assert_eq!(group.order(), legacy.order());
                group.action_certificate().verify().unwrap();
            }
        }
    }
    #[test]
    fn projective_image_order_does_not_become_matrix_group_order() {
        let source = vec![vec![vec![2]]];
        let mut vector_budget = budget();
        let vector = MatrixGroup::from_generators_admitted(
            3,
            1,
            &source,
            ActionKind::Vector,
            &mut vector_budget,
        )
        .unwrap();
        vector.verify_admitted(&mut vector_budget).unwrap();
        let mut projective_budget = budget();
        let projective = MatrixGroup::from_generators_admitted(
            3,
            1,
            &source,
            ActionKind::Projective,
            &mut projective_budget,
        )
        .unwrap();
        projective.verify_admitted(&mut projective_budget).unwrap();
        assert_eq!((vector.order(), projective.order()), (2, 1));
    }
    #[test]
    fn source_copy_admission_has_same_profile_positive_control() {
        let limits = MatrixLimits {
            max_bytes: 64,
            ..MatrixLimits::default()
        };
        assert!(
            clone_generators(&[], &mut MatrixBudget::new(limits, GroupLimits::default())).is_ok()
        );
        assert_eq!(
            clone_generators(
                &[vec![vec![1]]],
                &mut MatrixBudget::new(limits, GroupLimits::default())
            ),
            Err(MatrixError::ByteLimit.into())
        );
    }
    #[test]
    fn point_comparison_rejects_distinct_ordinary_arrays() {
        let left = vec![vec![0, 1], vec![1, 0]];
        let right = vec![vec![0, 1], vec![1, 1]];
        assert_eq!(check_points(&left, &left), Ok(()));
        assert!(check_points(&left, &right).is_err());
    }
    #[test]
    fn image_comparison_rejects_distinct_permutations_and_counts() {
        let left = vec![Permutation::identity(2)];
        let right = vec![Permutation::from_images(vec![1, 0]).unwrap()];
        assert_eq!(check_images(&left, &left), Ok(()));
        assert!(check_images(&left, &right).is_err());
        assert!(check_images(&left, &[]).is_err());
    }
    #[test]
    fn source_comparison_preserves_ordered_generators_and_degree() {
        let left = vec![
            Permutation::identity(2),
            Permutation::from_images(vec![1, 0]).unwrap(),
        ];
        let right = vec![left[1].clone(), left[0].clone()];
        assert_eq!(check_sources(2, &left, 2, &left), Ok(()));
        assert!(check_sources(2, &left, 2, &right).is_err());
        assert!(check_sources(2, &left, 3, &left).is_err());
    }
    #[test]
    fn singular_sources_and_shared_work_refusals_are_explicit() {
        assert!(matches!(
            MatrixGroup::from_generators_admitted(
                3,
                1,
                &[vec![vec![0]]],
                ActionKind::Vector,
                &mut budget()
            ),
            Err(MatrixActionError::Invalid(
                ActionCertificateFailure::SingularGenerator { generator_index: 0 }
            ))
        ));
        let mut limited = MatrixBudget::new(
            MatrixLimits::default(),
            GroupLimits {
                max_work: 0,
                ..GroupLimits::default()
            },
        );
        assert_eq!(
            MatrixGroup::from_generators_admitted(3, 1, &[], ActionKind::Vector, &mut limited)
                .unwrap_err(),
            MatrixError::Group(GroupLimit::Work).into()
        );
        assert!(
            MatrixGroup::from_generators_admitted(3, 1, &[], ActionKind::Vector, &mut budget())
                .is_ok()
        );
    }
    #[test]
    fn genuine_action_order_replay_preserves_resource_refusal() {
        let group = MatrixGroup::from_generators_admitted(
            2,
            2,
            &generators(),
            ActionKind::Vector,
            &mut budget(),
        )
        .unwrap();
        let mut limited = MatrixBudget::new(
            MatrixLimits::default(),
            GroupLimits {
                max_work: 0,
                ..GroupLimits::default()
            },
        );
        assert_eq!(
            verify_matrix_action_and_order_admitted(
                group.action_certificate(),
                group.permutation_group().order_certificate(),
                &mut limited
            ),
            Err(MatrixError::Group(GroupLimit::Work).into())
        );
        verify_matrix_action_and_order_admitted(
            group.action_certificate(),
            group.permutation_group().order_certificate(),
            &mut budget(),
        )
        .unwrap();
    }
}
