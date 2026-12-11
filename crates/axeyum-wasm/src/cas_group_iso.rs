//! Complete isomorphism and presentation receipt conversion under codec admission.
use super::*;
use axeyum_cas::permgroup::{
    CosetEnumerationOutcome, CosetTableCertificate, IsoCertificate, PresentationCertificate,
    Relator, SearchExhaustionCertificate,
};

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct IsoWire {
    left: OrderWire,
    right: OrderWire,
    generator_images: Vec<Vec<u32>>,
    image_order: OrderWire,
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct ExhaustionWire {
    left: OrderWire,
    right: OrderWire,
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct CosetTableWire {
    num_generators: u32,
    relators: Vec<Vec<String>>,
    table: Vec<Vec<u32>>,
    order: String,
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(tag = "outcome", rename_all = "snake_case", deny_unknown_fields)]
enum EnumerationWire {
    Completed { table: Box<CosetTableWire> },
    Declined { bound: u32 },
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PresentationWire {
    max_cosets: u32,
    group_order: OrderWire,
    relators: Vec<Vec<String>>,
    coset_enumeration: EnumerationWire,
}
impl WireBudget<'_> {
    fn relation_words(&mut self, relations: &[Relator]) -> Reply<Vec<Vec<String>>> {
        self.list(relations.len())?;
        relations
            .iter()
            .map(|word| {
                self.words(word.len())?;
                Ok(word.iter().map(ToString::to_string).collect())
            })
            .collect()
    }
    fn native_relation_words(&mut self, relations: &[Vec<String>]) -> Reply<Vec<Relator>> {
        self.list(relations.len())?;
        relations
            .iter()
            .map(|word| {
                self.words(word.len())?;
                word.iter().map(|letter| signed_code(letter)).collect()
            })
            .collect()
    }
    fn measure_relation_words(&mut self, relations: &[Vec<String>]) -> Reply<()> {
        self.list(relations.len())?;
        for word in relations {
            self.words(word.len())?;
            // Use the existing bounded signed-code parser; no truncating cast.
            for letter in word {
                signed_code(letter)?;
            }
        }
        Ok(())
    }
    pub(super) fn iso(&mut self, receipt: &IsoCertificate) -> Reply<IsoWire> {
        self.object()?;
        Ok(IsoWire {
            left: self.order(&receipt.left)?,
            right: self.order(&receipt.right)?,
            generator_images: self.permutations(&receipt.generator_images)?,
            image_order: self.order(&receipt.image_order)?,
        })
    }
    pub(super) fn native_iso(&mut self, receipt: &IsoWire) -> Reply<IsoCertificate> {
        self.object()?;
        Ok(IsoCertificate {
            left: self.native_order(&receipt.left)?,
            right: self.native_order(&receipt.right)?,
            generator_images: self.native_permutations(&receipt.generator_images)?,
            image_order: self.native_order(&receipt.image_order)?,
        })
    }
    pub(super) fn measure_iso(&mut self, receipt: &IsoWire) -> Reply<()> {
        self.object()?;
        self.measure_order(&receipt.left)?;
        self.measure_order(&receipt.right)?;
        self.measure_matrix(&receipt.generator_images)?;
        self.measure_order(&receipt.image_order)
    }
    pub(super) fn exhaustion(
        &mut self,
        receipt: &SearchExhaustionCertificate,
    ) -> Reply<ExhaustionWire> {
        self.object()?;
        Ok(ExhaustionWire {
            left: self.order(&receipt.left)?,
            right: self.order(&receipt.right)?,
        })
    }
    pub(super) fn native_exhaustion(
        &mut self,
        receipt: &ExhaustionWire,
    ) -> Reply<SearchExhaustionCertificate> {
        self.object()?;
        Ok(SearchExhaustionCertificate {
            left: self.native_order(&receipt.left)?,
            right: self.native_order(&receipt.right)?,
        })
    }
    pub(super) fn measure_exhaustion(&mut self, receipt: &ExhaustionWire) -> Reply<()> {
        self.object()?;
        self.measure_order(&receipt.left)?;
        self.measure_order(&receipt.right)
    }
    fn coset_table_receipt(&mut self, receipt: &CosetTableCertificate) -> Reply<CosetTableWire> {
        self.object()?;
        self.charge(2, 64)?;
        self.list(receipt.table.len())?;
        let table = receipt
            .table
            .iter()
            .map(|row| self.output_indices(row))
            .collect::<Reply<_>>()?;
        Ok(CosetTableWire {
            num_generators: index(receipt.num_generators)?,
            relators: self.relation_words(&receipt.relators)?,
            table,
            order: receipt.order.to_string(),
        })
    }
    fn native_coset_table_receipt(
        &mut self,
        receipt: &CosetTableWire,
    ) -> Reply<CosetTableCertificate> {
        self.object()?;
        self.charge(2, 64)?;
        self.list(receipt.table.len())?;
        let table = receipt
            .table
            .iter()
            .map(|row| self.input_indices(row))
            .collect::<Reply<_>>()?;
        Ok(CosetTableCertificate {
            num_generators: receipt.num_generators as usize,
            relators: self.native_relation_words(&receipt.relators)?,
            table,
            order: order_value(&receipt.order)?,
        })
    }
    fn measure_coset_table_receipt(&mut self, receipt: &CosetTableWire) -> Reply<()> {
        self.object()?;
        self.charge(2, 64)?;
        self.measure_relation_words(&receipt.relators)?;
        self.measure_matrix(&receipt.table)?;
        order_value(&receipt.order)?;
        Ok(())
    }
    pub(super) fn presentation(
        &mut self,
        receipt: &PresentationCertificate,
        max_cosets: u32,
    ) -> Reply<PresentationWire> {
        self.object()?;
        let group_order = self.order(&receipt.group_order)?;
        let relators = self.relation_words(&receipt.relators)?;
        self.object()?;
        let coset_enumeration = match &receipt.coset_enumeration {
            CosetEnumerationOutcome::Completed(table) => {
                self.object()?;
                EnumerationWire::Completed {
                    table: Box::new(self.coset_table_receipt(table)?),
                }
            }
            CosetEnumerationOutcome::Declined { bound } => {
                self.charge(1, 16)?;
                EnumerationWire::Declined {
                    bound: index(*bound)?,
                }
            }
        };
        self.charge(1, 16)?;
        Ok(PresentationWire {
            max_cosets,
            group_order,
            relators,
            coset_enumeration,
        })
    }
    pub(super) fn native_presentation(
        &mut self,
        receipt: &PresentationWire,
    ) -> Reply<PresentationCertificate> {
        self.object()?;
        self.charge(1, 16)?;
        if let EnumerationWire::Declined { bound } = &receipt.coset_enumeration {
            require_decline_bound(receipt.max_cosets, *bound)?;
        }
        let group_order = self.native_order(&receipt.group_order)?;
        let relators = self.native_relation_words(&receipt.relators)?;
        self.object()?;
        let coset_enumeration = match &receipt.coset_enumeration {
            EnumerationWire::Completed { table } => {
                self.object()?;
                CosetEnumerationOutcome::Completed(self.native_coset_table_receipt(table)?)
            }
            EnumerationWire::Declined { bound } => {
                self.charge(1, 16)?;
                CosetEnumerationOutcome::Declined {
                    bound: *bound as usize,
                }
            }
        };
        Ok(PresentationCertificate {
            group_order,
            relators,
            coset_enumeration,
        })
    }
    pub(super) fn measure_presentation(&mut self, receipt: &PresentationWire) -> Reply<()> {
        self.object()?;
        self.charge(1, 16)?;
        self.measure_order(&receipt.group_order)?;
        self.measure_relation_words(&receipt.relators)?;
        self.object()?;
        match &receipt.coset_enumeration {
            EnumerationWire::Completed { table } => {
                self.object()?;
                self.measure_coset_table_receipt(table)
            }
            EnumerationWire::Declined { .. } => self.charge(1, 16),
        }
    }
}

fn source_pair<'a>(left: &'a OrderWire, right: &'a OrderWire) -> Statement<'a> {
    Statement {
        kind: "isomorphism",
        degree: left.degree,
        original_generators: &left.original_generators,
        subject: None,
        point: None,
        prime: None,
        subgroup_generators: None,
        other_degree: Some(right.degree),
        other_generators: Some(&right.original_generators),
        max_cosets: None,
    }
}
impl IsoWire {
    pub(super) fn statement(&self) -> Statement<'_> {
        source_pair(&self.left, &self.right)
    }
    pub(super) fn summary(&self) -> Value {
        json!({"result":"isomorphic", "left_order":self.left.claimed_order,
            "right_order":self.right.claimed_order})
    }
}
impl ExhaustionWire {
    pub(super) fn statement(&self) -> Statement<'_> {
        source_pair(&self.left, &self.right)
    }
    pub(super) fn summary(&self) -> Value {
        json!({"result":"not_isomorphic", "reason":"exhausted_search",
            "left_order":self.left.claimed_order, "right_order":self.right.claimed_order})
    }
}
impl PresentationWire {
    pub(super) fn max_cosets(&self) -> usize {
        self.max_cosets as usize
    }
    pub(super) fn statement(&self) -> Statement<'_> {
        Statement {
            kind: "presentation",
            degree: self.group_order.degree,
            original_generators: &self.group_order.original_generators,
            subject: None,
            point: None,
            prime: None,
            subgroup_generators: None,
            other_degree: None,
            other_generators: None,
            max_cosets: Some(self.max_cosets),
        }
    }
    pub(super) fn summary(&self) -> Value {
        match &self.coset_enumeration {
            EnumerationWire::Completed { table } => json!({
                "result":"presentation", "enumeration":"completed",
                "group_order":self.group_order.claimed_order, "presented_order":table.order,
                "max_cosets":self.max_cosets,
                "scope":"relations_in_source_and_completed_same_engine_coset_replay"}),
            EnumerationWire::Declined { bound } => json!({
                "result":"presentation", "enumeration":"declined", "bound":bound,
                "group_order":self.group_order.claimed_order, "max_cosets":self.max_cosets,
                "scope":"relations_in_source_and_replayed_bound_decline"}),
        }
    }
}

pub(super) fn iso_error(error: axeyum_cas::permgroup::IsoCheckError) -> Value {
    use axeyum_cas::permgroup::IsoCheckError;
    match error {
        IsoCheckError::Limit(limit) => native_limit(limit),
        IsoCheckError::Invalid(failure) => rejected(failure),
        other => {
            let mut response = limited("native_isomorphism_replay_declined");
            response["detail"] = json!(format!("{other:?}"));
            response
        }
    }
}
pub(super) fn search_error(error: axeyum_cas::permgroup::IsomorphismError) -> Value {
    use axeyum_cas::permgroup::IsomorphismError;
    match error {
        IsomorphismError::Limit(limit) => native_limit(limit),
        IsomorphismError::ElementLimit => limited("group_element_budget"),
        IsomorphismError::Invalid(failure) => rejected(failure),
        IsomorphismError::Replay(error) => iso_error(error),
        other => {
            let mut response = limited("native_isomorphism_declined");
            response["detail"] = json!(format!("{other:?}"));
            response
        }
    }
}
pub(super) fn presentation_error(
    error: axeyum_cas::permgroup::PresentationAdmissionError,
) -> Value {
    use axeyum_cas::permgroup::PresentationAdmissionError;
    match error {
        PresentationAdmissionError::Limit(limit) => native_limit(limit),
        PresentationAdmissionError::CosetLimit => limited("group_coset_budget"),
        PresentationAdmissionError::ColumnOverflow => limited("group_coset_column_overflow"),
        PresentationAdmissionError::Relation(error) => iso_error(error),
        PresentationAdmissionError::ConstructionFailed => limited("native_presentation_declined"),
        other => rejected(other),
    }
}

fn require_decline_bound(requested: u32, observed: u32) -> Reply<()> {
    if requested != observed {
        return Err(rejected(
            "decline bound differs from the requested statement bound",
        ));
    }
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn decline_observation_is_bound_to_requested_limit() {
        for requested in [0, 1, 20_000] {
            require_decline_bound(requested, requested).unwrap();
            assert_eq!(
                require_decline_bound(requested, requested + 1),
                Err(rejected(
                    "decline bound differs from the requested statement bound"
                ))
            );
        }
        require_decline_bound(u32::MAX, u32::MAX).unwrap();
        assert!(require_decline_bound(u32::MAX, 0).is_err());
    }
}
