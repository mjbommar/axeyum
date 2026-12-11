//! Complete invariant/comparison wire receipts and bounded conversion.
use super::*;
use axeyum_cas::permgroup::{
    DistinguishCertificate, DistinguishError, InvariantField, Invariants, InvariantsCertificate,
    InvariantsError,
};
use std::collections::btree_map::Entry;

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct OrderCountWire {
    order: String,
    count: u32,
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct InvariantValuesWire {
    order: String,
    abelian: bool,
    center_order: String,
    derived_order: String,
    element_order_counts: Vec<OrderCountWire>,
    conjugacy_class_sizes: Vec<String>,
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct InvariantsWire {
    group_order: OrderWire,
    abelian: AbelianResult,
    center: CenterWire,
    derived: DerivedSubgroupWire,
    conjugacy: ConjugacyWire,
    values: InvariantValuesWire,
}
#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum DifferenceWire {
    Order,
    Abelian,
    CenterOrder,
    DerivedOrder,
    ElementOrderCounts,
    ConjugacyClassSizes,
}
impl DifferenceWire {
    fn from_native(field: InvariantField) -> Self {
        match field {
            InvariantField::Order => Self::Order,
            InvariantField::Abelian => Self::Abelian,
            InvariantField::CenterOrder => Self::CenterOrder,
            InvariantField::DerivedOrder => Self::DerivedOrder,
            InvariantField::ElementOrderCounts => Self::ElementOrderCounts,
            InvariantField::ConjugacyClassSizes => Self::ConjugacyClassSizes,
        }
    }
    fn native(self) -> InvariantField {
        match self {
            Self::Order => InvariantField::Order,
            Self::Abelian => InvariantField::Abelian,
            Self::CenterOrder => InvariantField::CenterOrder,
            Self::DerivedOrder => InvariantField::DerivedOrder,
            Self::ElementOrderCounts => InvariantField::ElementOrderCounts,
            Self::ConjugacyClassSizes => InvariantField::ConjugacyClassSizes,
        }
    }
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct DistinguishWire {
    left: InvariantsWire,
    right: InvariantsWire,
    difference: Option<DifferenceWire>,
}

pub(super) fn invariants_error(error: InvariantsError) -> Value {
    match error {
        InvariantsError::Limit(limit) => native_limit(limit),
        InvariantsError::ElementLimit => limited("group_element_budget"),
        InvariantsError::Invalid(failure) => rejected(failure),
        InvariantsError::ConstructionFailed => limited("native_invariant_computation_declined"),
    }
}
pub(super) fn distinguish_error(error: DistinguishError) -> Value {
    match error {
        DistinguishError::Limit(limit) => native_limit(limit),
        DistinguishError::ElementLimit => limited("group_element_budget"),
        DistinguishError::Invalid(failure) => rejected(failure),
        DistinguishError::Left(error) => {
            let mut reply = invariants_error(error);
            reply["source"] = json!("left");
            reply
        }
        DistinguishError::Right(error) => {
            let mut reply = invariants_error(error);
            reply["source"] = json!("right");
            reply
        }
    }
}
fn insert_count(counts: &mut BTreeMap<u128, usize>, order: u128, count: usize) -> Reply<()> {
    match counts.entry(order) {
        Entry::Vacant(entry) => {
            entry.insert(count);
            Ok(())
        }
        Entry::Occupied(_) => Err(invalid("duplicate element-order count")),
    }
}
impl InvariantsWire {
    pub(super) fn statement(&self) -> Statement<'_> {
        Statement {
            kind: "invariants",
            degree: self.group_order.degree,
            original_generators: &self.group_order.original_generators,
            subject: None,
            point: None,
            prime: None,
            subgroup_generators: None,
            other_degree: None,
            other_generators: None,
            max_cosets: None,
        }
    }
    pub(super) fn summary(&self) -> Value {
        json!({"claim":"invariants","group_order":self.values.order,"invariants":self.values})
    }
}
impl DistinguishWire {
    pub(super) fn statement(&self) -> Statement<'_> {
        Statement {
            kind: "distinguish",
            degree: self.left.group_order.degree,
            original_generators: &self.left.group_order.original_generators,
            subject: None,
            point: None,
            prime: None,
            subgroup_generators: None,
            other_degree: Some(self.right.group_order.degree),
            other_generators: Some(&self.right.group_order.original_generators),
            max_cosets: None,
        }
    }
    pub(super) fn summary(&self) -> Value {
        json!({"claim":"distinguish","comparison":if self.difference.is_some(){"distinguished"}else{"invariant_agreement"},"difference":self.difference,"left_order":self.left.values.order,"right_order":self.right.values.order})
    }
}
impl WireBudget<'_> {
    fn abelian_result(&mut self, result: &AbelianCertificate) -> Reply<AbelianResult> {
        self.object()?;
        Ok(match *result {
            AbelianCertificate::Abelian => AbelianResult::Abelian,
            AbelianCertificate::NonAbelian { i, j } => {
                self.charge(2, 32)?;
                AbelianResult::NonAbelian {
                    i: index(i)?,
                    j: index(j)?,
                }
            }
        })
    }
    fn measure_abelian_result(&mut self, result: &AbelianResult) -> Reply<()> {
        self.object()?;
        if matches!(result, AbelianResult::NonAbelian { .. }) {
            self.charge(2, 32)?;
        }
        Ok(())
    }
    fn invariant_values(&mut self, values: &Invariants) -> Reply<InvariantValuesWire> {
        self.object()?;
        self.charge(4, 152)?;
        self.elements(values.element_order_counts.len())?;
        self.list(values.element_order_counts.len())?;
        let element_order_counts = values
            .element_order_counts
            .iter()
            .map(|(&order, &count)| {
                self.object()?;
                self.charge(2, 64)?;
                Ok(OrderCountWire {
                    order: order.to_string(),
                    count: index(count)?,
                })
            })
            .collect::<Reply<_>>()?;
        self.elements(values.conjugacy_class_sizes.len())?;
        self.list(values.conjugacy_class_sizes.len())?;
        let conjugacy_class_sizes = values
            .conjugacy_class_sizes
            .iter()
            .map(|size| {
                self.charge(1, 48)?;
                Ok(size.to_string())
            })
            .collect::<Reply<_>>()?;
        Ok(InvariantValuesWire {
            order: values.order.to_string(),
            abelian: values.abelian,
            center_order: values.center_order.to_string(),
            derived_order: values.derived_order.to_string(),
            element_order_counts,
            conjugacy_class_sizes,
        })
    }
    fn measure_invariant_values(&mut self, values: &InvariantValuesWire) -> Reply<()> {
        self.object()?;
        self.charge(1, 8)?;
        for value in [&values.order, &values.center_order, &values.derived_order] {
            self.charge(1, (value.len() as u64).saturating_add(8))?;
        }
        self.elements(values.element_order_counts.len())?;
        self.list(values.element_order_counts.len())?;
        for entry in &values.element_order_counts {
            self.object()?;
            self.charge(2, (entry.order.len() as u64).saturating_add(24))?;
        }
        self.elements(values.conjugacy_class_sizes.len())?;
        self.list(values.conjugacy_class_sizes.len())?;
        for size in &values.conjugacy_class_sizes {
            self.charge(1, (size.len() as u64).saturating_add(8))?;
        }
        Ok(())
    }
    fn native_invariant_values(&mut self, values: &InvariantValuesWire) -> Reply<Invariants> {
        self.measure_invariant_values(values)?;
        let mut element_order_counts = BTreeMap::new();
        for entry in &values.element_order_counts {
            insert_count(
                &mut element_order_counts,
                order_value(&entry.order)?,
                entry.count as usize,
            )?;
        }
        let conjugacy_class_sizes = values
            .conjugacy_class_sizes
            .iter()
            .map(|value| order_value(value))
            .collect::<Reply<_>>()?;
        Ok(Invariants {
            order: order_value(&values.order)?,
            abelian: values.abelian,
            center_order: order_value(&values.center_order)?,
            derived_order: order_value(&values.derived_order)?,
            element_order_counts,
            conjugacy_class_sizes,
        })
    }
    pub(super) fn invariants(&mut self, receipt: &InvariantsCertificate) -> Reply<InvariantsWire> {
        self.object()?;
        Ok(InvariantsWire {
            group_order: self.order(&receipt.group_order)?,
            abelian: self.abelian_result(&receipt.abelian)?,
            center: self.center(&receipt.center)?,
            derived: self.derived_subgroup(&receipt.derived)?,
            conjugacy: self.conjugacy(&receipt.conjugacy)?,
            values: self.invariant_values(&receipt.invariants)?,
        })
    }
    pub(super) fn native_invariants(
        &mut self,
        receipt: &InvariantsWire,
    ) -> Reply<InvariantsCertificate> {
        self.object()?;
        self.measure_abelian_result(&receipt.abelian)?;
        Ok(InvariantsCertificate {
            group_order: self.native_order(&receipt.group_order)?,
            abelian: receipt.abelian.native(),
            center: self.native_center(&receipt.center)?,
            derived: self.native_derived_subgroup(&receipt.derived)?,
            conjugacy: self.native_conjugacy(&receipt.conjugacy)?,
            invariants: self.native_invariant_values(&receipt.values)?,
        })
    }
    pub(super) fn measure_invariants(&mut self, receipt: &InvariantsWire) -> Reply<()> {
        self.object()?;
        self.measure_order(&receipt.group_order)?;
        self.measure_abelian_result(&receipt.abelian)?;
        self.object()?;
        self.measure_order(&receipt.center.group_order)?;
        self.measure_order(&receipt.center.center_order)?;
        self.object()?;
        self.measure_order(&receipt.derived.group_order)?;
        self.measure_order(&receipt.derived.derived_order)?;
        self.class_volume(&receipt.conjugacy.classes)?;
        self.object()?;
        self.measure_order(&receipt.conjugacy.group_order)?;
        self.list(receipt.conjugacy.classes.len())?;
        for class in &receipt.conjugacy.classes {
            self.measure_matrix(class)?;
        }
        self.measure_invariant_values(&receipt.values)
    }
    pub(super) fn distinguish(
        &mut self,
        receipt: &DistinguishCertificate,
    ) -> Reply<DistinguishWire> {
        self.object()?;
        self.charge(1, 32)?;
        Ok(DistinguishWire {
            left: self.invariants(&receipt.left)?,
            right: self.invariants(&receipt.right)?,
            difference: receipt.difference.map(DifferenceWire::from_native),
        })
    }
    pub(super) fn native_distinguish(
        &mut self,
        receipt: &DistinguishWire,
    ) -> Reply<DistinguishCertificate> {
        self.object()?;
        self.charge(1, 32)?;
        Ok(DistinguishCertificate {
            left: self.native_invariants(&receipt.left)?,
            right: self.native_invariants(&receipt.right)?,
            difference: receipt.difference.map(DifferenceWire::native),
        })
    }
    pub(super) fn measure_distinguish(&mut self, receipt: &DistinguishWire) -> Reply<()> {
        self.object()?;
        self.charge(1, 32)?;
        self.measure_invariants(&receipt.left)?;
        self.measure_invariants(&receipt.right)
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn histogram_insertion_requires_unique_numeric_orders() {
        let mut counts = BTreeMap::new();
        insert_count(&mut counts, 1, 1).unwrap();
        assert_eq!(counts.get(&1), Some(&1));
        assert_eq!(
            insert_count(&mut counts, 1, 1),
            Err(invalid("duplicate element-order count"))
        );
        insert_count(&mut counts, 2, 3).unwrap();
        assert_eq!(counts.len(), 2);
    }
}
