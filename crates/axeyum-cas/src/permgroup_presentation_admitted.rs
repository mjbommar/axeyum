//! Admitted presentations with explicit completed-versus-declined replay.
use super::{
    COSET_ENUMERATION_BOUND, CosetEnumerationOutcome, CosetTableCertificate, CosetTableFailure,
    IsoCheckError, PresentationCertificate, PresentationFailure, Relator, admitted_replay,
};
use crate::permgroup::{GroupBudget, GroupCheckError, GroupLimit, PermutationGroup};
#[path = "permgroup_coset_enumeration_admitted.rs"]
mod engine;
/// Presentation production/replay declined or rejected an obligation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PresentationAdmissionError {
    /// Shared work or storage refusal.
    Limit(GroupLimit),
    /// The permitted retained-coset ceiling is insufficient.
    CosetLimit,
    /// Doubled generator columns exceed target arithmetic.
    ColumnOverflow,
    /// A relation does not refer to a declared generator.
    InvalidRelation,
    /// A source/group presentation obligation failed.
    Invalid(PresentationFailure),
    /// A completed table obligation failed.
    Table(CosetTableFailure),
    /// A claimed algorithmic decline instead replays to completion.
    DeclineReplaysCompleted,
    /// Relation derivation could not represent its result.
    Relation(IsoCheckError),
    /// Internal enumeration could not produce a closed compact table.
    ConstructionFailed,
}
impl From<GroupLimit> for PresentationAdmissionError {
    fn from(value: GroupLimit) -> Self {
        Self::Limit(value)
    }
}
impl From<IsoCheckError> for PresentationAdmissionError {
    fn from(value: IsoCheckError) -> Self {
        match value {
            IsoCheckError::Limit(limit) => Self::Limit(limit),
            other => Self::Relation(other),
        }
    }
}
use PresentationAdmissionError as Error;
fn bound(value: usize) -> Result<(), Error> {
    if value > COSET_ENUMERATION_BOUND {
        return Err(Error::CosetLimit);
    }
    Ok(())
}
fn source_order(
    receipt: &crate::permgroup::OrderCertificate,
    budget: &mut GroupBudget,
) -> Result<(), Error> {
    receipt.verify_admitted(budget).map_err(|e| match e {
        GroupCheckError::Limit(limit) => Error::Limit(limit),
        GroupCheckError::Invalid(_) => Error::Invalid(PresentationFailure::GroupCertificateInvalid),
    })
}
fn copy_relations(relations: &[Relator], budget: &mut GroupBudget) -> Result<Vec<Relator>, Error> {
    budget.nodes(relations.len().checked_add(1).ok_or(GroupLimit::Nodes)?)?;
    relations
        .iter()
        .map(|word| {
            budget.slots(word.len())?;
            Ok(word.clone())
        })
        .collect()
}
fn same_table(
    expected: &[Vec<usize>],
    claimed: &[Vec<usize>],
    budget: &mut GroupBudget,
) -> Result<(), Error> {
    for row in expected {
        budget.tick(row.len().saturating_add(1))?;
    }
    budget.tick(1)?;
    if expected != claimed {
        return Err(Error::Table(CosetTableFailure::DoesNotReplay));
    }
    Ok(())
}
fn require_declined(outcome: Option<&[Vec<usize>]>) -> Result<(), Error> {
    if outcome.is_some() {
        return Err(Error::DeclineReplaysCompleted);
    }
    Ok(())
}
impl PermutationGroup {
    /// Derive relations and run bounded admitted coset enumeration.
    /// A declined enumeration carries checked relations, not completed order evidence.
    ///
    /// # Errors
    /// Returns resource/representation refusal or failed source obligations.
    pub fn presentation_admitted(
        &self,
        max_cosets: usize,
        budget: &mut GroupBudget,
    ) -> Result<PresentationCertificate, Error> {
        bound(max_cosets)?;
        source_order(self.order_certificate(), budget)?;
        let group_order = budget.clone_order(self.order_certificate())?;
        let relators = admitted_replay::relators(&group_order, budget)?;
        let num_generators = group_order.strong_generators.len();
        let coset_enumeration =
            match engine::enumerate(num_generators, &relators, max_cosets, budget)? {
                Some(table) => {
                    let order = table.len() as u128;
                    let copied = copy_relations(&relators, budget)?;
                    budget.nodes(1)?;
                    CosetEnumerationOutcome::Completed(CosetTableCertificate {
                        num_generators,
                        relators: copied,
                        table,
                        order,
                    })
                }
                None => CosetEnumerationOutcome::Declined { bound: max_cosets },
            };
        budget.nodes(1)?;
        Ok(PresentationCertificate {
            group_order,
            relators,
            coset_enumeration,
        })
    }
}
impl CosetTableCertificate {
    /// Check structural closure and deterministic replay within admitted bounds.
    ///
    /// # Errors
    /// A limit or failed table obligation prevents acceptance.
    pub fn verify_admitted(
        &self,
        max_cosets: usize,
        budget: &mut GroupBudget,
    ) -> Result<(), Error> {
        use CosetTableFailure as F;
        bound(max_cosets)?;
        let rows = self.table.len();
        if rows > max_cosets {
            return Err(Error::CosetLimit);
        }
        let cols = self
            .num_generators
            .checked_mul(2)
            .ok_or(Error::ColumnOverflow)?;
        budget.tick(1)?;
        if rows as u128 != self.order {
            return Err(Error::Table(F::OrderMismatch));
        }
        budget.nodes(rows.checked_add(1).ok_or(GroupLimit::Nodes)?)?;
        for row in &self.table {
            budget.tick(1)?;
            if row.len() != cols {
                return Err(Error::Table(F::TableShapeMismatch));
            }
            budget.slots(row.len())?;
            if row.iter().any(|&entry| entry >= rows) {
                return Err(Error::Table(F::EntryOutOfRange));
            }
        }
        for coset in 0..rows {
            for generator in 0..self.num_generators {
                budget.tick(1)?;
                let forward = self.table[coset][2 * generator];
                if self.table[forward][2 * generator + 1] != coset {
                    return Err(Error::Table(F::NotAPermutation));
                }
            }
        }
        let columns = engine::columns(self.num_generators, &self.relators, budget)?;
        for (index, relation) in columns.iter().enumerate() {
            for coset in 0..rows {
                let mut current = coset;
                for &column in relation {
                    budget.tick(1)?;
                    current = self.table[current][column];
                }
                budget.tick(1)?;
                if current != coset {
                    return Err(Error::Table(F::RelatorNotClosed {
                        relator_index: index,
                        coset,
                    }));
                }
            }
        }
        let recomputed =
            engine::enumerate(self.num_generators, &self.relators, max_cosets, budget)?
                .ok_or(Error::CosetLimit)?;
        same_table(&recomputed, &self.table, budget)
    }
}
impl PresentationCertificate {
    /// Replay checked relations and the completed or bounded-decline outcome.
    ///
    /// # Errors
    /// Resource refusal, invalid relations/table or unreplayed decline metadata.
    pub fn verify_admitted(
        &self,
        max_cosets: usize,
        budget: &mut GroupBudget,
    ) -> Result<(), Error> {
        bound(max_cosets)?;
        source_order(&self.group_order, budget)?;
        for (index, relation) in self.relators.iter().enumerate() {
            let product = budget
                .signed_product(
                    &self.group_order.strong_generators,
                    relation,
                    self.group_order.degree,
                )?
                .ok_or(Error::Invalid(
                    PresentationFailure::RelatorDoesNotMultiply { index },
                ))?;
            if !budget.identity_test(&product, self.group_order.degree)? {
                return Err(Error::Invalid(
                    PresentationFailure::RelatorNotIdentityInGroup { index },
                ));
            }
        }
        match &self.coset_enumeration {
            CosetEnumerationOutcome::Declined { bound: limit } => {
                if *limit > max_cosets {
                    return Err(Error::CosetLimit);
                }
                bound(*limit)?;
                let replayed = engine::enumerate(
                    self.group_order.strong_generators.len(),
                    &self.relators,
                    *limit,
                    budget,
                )?;
                require_declined(replayed.as_deref())
            }
            CosetEnumerationOutcome::Completed(table) => {
                budget.tick(1)?;
                if table.num_generators != self.group_order.strong_generators.len() {
                    return Err(Error::Invalid(PresentationFailure::GeneratorCountMismatch));
                }
                for relation in self.relators.iter().chain(&table.relators) {
                    budget.slots(relation.len())?;
                }
                if table.relators != self.relators {
                    return Err(Error::Invalid(PresentationFailure::RelatorSetMismatch));
                }
                table.verify_admitted(max_cosets, budget)?;
                budget.tick(1)?;
                if table.order != self.group_order.claimed_order {
                    return Err(Error::Invalid(
                        PresentationFailure::OrderDoesNotMatchGroup {
                            computed: table.order,
                            claimed: self.group_order.claimed_order,
                        },
                    ));
                }
                Ok(())
            }
        }
    }
}
#[cfg(test)]
#[path = "permgroup_presentation_admitted_tests.rs"]
mod tests;
