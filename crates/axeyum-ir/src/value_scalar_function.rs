//! Admitted scalar construction/lookup with equality at the declared sort.
use super::{
    FuncStorage, FuncValue, Sort, Value, canonicalize_for_sort, encode_to, mask, value_matches_sort,
};
use crate::IrError;
use crate::poly_big::admitted::{Budget, Error};

fn resource(error: Error) -> IrError {
    IrError::AdmissionLimited(error)
}
pub(crate) fn scalar(sort: Sort) -> bool {
    match sort {
        Sort::Bool | Sort::Int | Sort::Real | Sort::RoundingMode => true,
        Sort::BitVec(width) => width > 0 && width <= crate::sort::MAX_BV_WIDTH,
        Sort::Float { exp, sig } => {
            exp > 1
                && sig > 1
                && exp
                    .checked_add(sig)
                    .is_some_and(|width| width <= crate::sort::MAX_BV_WIDTH)
        }
        _ => false,
    }
}
pub(super) fn reserve<T>(count: usize, budget: &mut Budget) -> Result<(), IrError> {
    let bytes = count
        .checked_mul(core::mem::size_of::<T>())
        .and_then(|n| n.checked_add(core::mem::size_of::<Vec<T>>()))
        .ok_or_else(|| resource(Error::AddressSpace))?;
    if bytes > isize::MAX as usize {
        return Err(resource(Error::AddressSpace));
    }
    let count = u64::try_from(count).map_err(|_| resource(Error::AddressSpace))?;
    let bytes = u64::try_from(bytes)
        .map_err(|_| resource(Error::AddressSpace))?
        .checked_add(
            count
                .checked_mul(32)
                .ok_or_else(|| resource(Error::Storage))?,
        )
        .ok_or_else(|| resource(Error::Storage))?;
    budget
        .admit_evaluation(count.saturating_add(1), bytes, 0)
        .map_err(resource)
}
fn checked(value: &Value, sort: Sort, budget: &mut Budget) -> Result<(), IrError> {
    budget.admit_evaluation(1, 0, 0).map_err(resource)?;
    if !value_matches_sort(value, sort) {
        return Err(IrError::SortsDiffer(sort, value.sort()));
    }
    let bits = match value {
        Value::Bool(_) => 1,
        Value::Bv { width, .. } => u64::from(*width),
        Value::WideBv(value) => u64::from(value.width()),
        Value::Int(value) => u64::from(128 - value.unsigned_abs().leading_zeros()),
        Value::WideInt(value) => value.bits(),
        Value::Real(value) => {
            let (n, d) = value.component_bits();
            n.max(d)
        }
        _ => 0,
    };
    budget
        .admit_evaluation(bits.saturating_add(1), 0, bits)
        .map_err(resource)?;
    let canonical = match value {
        Value::Bool(_) | Value::Int(_) | Value::Real(_) => true,
        Value::Bv { width, value } => *width > 0 && *width <= 128 && value & !mask(*width) == 0,
        Value::WideBv(value) => value.width() > 128,
        Value::WideInt(value) => value.checked_i128().is_none(),
        Value::RealAlgebraic(value) => {
            let visits =
                u64::try_from(value.defining_poly().len()).map_err(|_| resource(Error::Work))?;
            budget.admit_evaluation(visits, 0, 0).map_err(resource)?;
            let (lower, upper) = value.interval_ref();
            crate::RealAlgebraic::new_big_admitted(value.defining_poly(), lower, upper, budget)
                .map_err(resource)?
                .is_some()
        }
        _ => false,
    };
    if !canonical {
        return Err(IrError::Unsupported(
            "noncanonical or non-scalar function value",
        ));
    }
    Ok(())
}
fn prepared_copy(value: &Value, sort: Sort, budget: &mut Budget) -> Result<Value, IrError> {
    let value = crate::eval::copy_scalar_admitted(value, budget)?;
    if matches!(sort, Sort::Float { .. } | Sort::RoundingMode) {
        let bits = match sort {
            Sort::Float { exp, sig } => u64::from(exp) + u64::from(sig),
            _ => 3,
        };
        budget
            .admit_evaluation(
                bits.saturating_mul(2).saturating_add(1),
                bits.saturating_mul(4).saturating_add(128),
                bits,
            )
            .map_err(resource)?;
        Ok(canonicalize_for_sort(sort, value))
    } else {
        Ok(value)
    }
}
pub(super) fn equal_for_sort(
    left: &Value,
    right: &Value,
    sort: Sort,
    budget: &mut Budget,
) -> Result<bool, IrError> {
    if matches!(sort, Sort::Float { .. } | Sort::RoundingMode) {
        let left = prepared_copy(left, sort, budget)?;
        let right = prepared_copy(right, sort, budget)?;
        crate::eval::equal_scalar_admitted(&left, &right, budget)
    } else {
        crate::eval::equal_scalar_admitted(left, right, budget)
    }
}
impl Value {
    /// Validate and copy a scalar using its owning sort and one allowance.
    /// Float/rounding-mode encodings use the existing native canonicalization;
    /// Float's physical BV representation does not supply its semantic sort.
    /// Algebraic values undergo independent root checking before the copy.
    ///
    /// # Errors
    /// Returns unsupported-domain, sort/canonical-value or admission refusal.
    pub fn scalar_at_sort_admitted(
        &self,
        sort: Sort,
        budget: &mut Budget,
    ) -> Result<Self, IrError> {
        if !scalar(sort) {
            return Err(IrError::Unsupported(
                "scalar copy requires a supported owning sort",
            ));
        }
        checked(self, sort, budget)?;
        prepared_copy(self, sort, budget)
    }
}
impl FuncValue {
    /// Construct a complete scalar interpretation under one allowance.
    /// Bool/BV/Int/Real, valid Float formats and rounding modes are supported.
    /// FP theory equality uses canonical bits, preserving signed zero distinctions.
    /// Every supplied row is validated. Numeric aliases share a key; the last
    /// definition wins, and results numerically equal to the default are omitted.
    /// No partially constructed interpretation is returned on admission refusal.
    ///
    /// # Errors
    /// Returns typed arity/sort errors, unsupported domains or admission refusal.
    pub fn from_scalar_entries_admitted(
        params: &[Sort],
        result: Sort,
        default: &Value,
        rows: &[(Vec<Value>, Value)],
        budget: &mut Budget,
    ) -> Result<Self, IrError> {
        reserve::<Sort>(params.len(), budget)?;
        if !scalar(result) || params.iter().any(|sort| !scalar(*sort)) {
            return Err(IrError::Unsupported(
                "function admission requires supported scalar parameters and result",
            ));
        }
        checked(default, result, budget)?;
        let default = prepared_copy(default, result, budget)?;
        reserve::<(Vec<Value>, Value)>(rows.len(), budget)?;
        let mut entries: Vec<(Vec<Value>, Value)> = Vec::with_capacity(rows.len());
        for (key, value) in rows {
            budget.admit_evaluation(1, 0, 0).map_err(resource)?;
            if key.len() != params.len() {
                return Err(IrError::ArityMismatch {
                    expected: params.len(),
                    found: key.len(),
                });
            }
            for (argument, sort) in key.iter().zip(params) {
                checked(argument, *sort, budget)?;
            }
            checked(value, result, budget)?;
            let mut position = None;
            for (index, (stored, _)) in entries.iter().enumerate() {
                budget.admit_evaluation(1, 0, 0).map_err(resource)?;
                let mut matches = true;
                for ((left, right), sort) in stored.iter().zip(key).zip(params) {
                    if !equal_for_sort(left, right, *sort, budget)? {
                        matches = false;
                        break;
                    }
                }
                if matches {
                    position = Some(index);
                    break;
                }
            }
            if equal_for_sort(value, &default, result, budget)? {
                if let Some(index) = position {
                    let shifts =
                        u64::try_from(entries.len() - index).map_err(|_| resource(Error::Work))?;
                    budget.admit_evaluation(shifts, 0, 0).map_err(resource)?;
                    entries.remove(index);
                }
            } else {
                let value = prepared_copy(value, result, budget)?;
                if let Some(index) = position {
                    entries[index].1 = value;
                } else {
                    reserve::<Value>(key.len(), budget)?;
                    let key = key
                        .iter()
                        .zip(params)
                        .map(|(value, sort)| prepared_copy(value, *sort, budget))
                        .collect::<Result<Vec<_>, _>>()?;
                    entries.push((key, value));
                }
            }
        }
        Ok(Self {
            params: params.to_vec(),
            result,
            storage: FuncStorage::FullValue { default, entries },
        })
    }
    /// Copy the scalar default under the caller's cumulative allowance.
    /// Algebraic defaults are independently checked before the admitted copy.
    ///
    /// # Errors
    /// Returns unsupported-result, canonical-value or typed admission refusal.
    pub fn default_scalar_admitted(&self, budget: &mut Budget) -> Result<Value, IrError> {
        if !scalar(self.result) {
            return Err(IrError::Unsupported(
                "function default requires a scalar result",
            ));
        }
        match &self.storage {
            FuncStorage::Scalar { default, .. } => {
                let value = Value::from_scalar_code(self.result, *default);
                checked(&value, self.result, budget)?;
                prepared_copy(&value, self.result, budget)
            }
            FuncStorage::FullValue { default, .. } => {
                checked(default, self.result, budget)?;
                prepared_copy(default, self.result, budget)
            }
        }
    }

    /// Apply a scalar interpretation under one cumulative allowance.
    /// Numeric real keys use the evaluator's exact equality, including independently
    /// checked algebraic roots. Full-value rows are examined in stored order; the
    /// first numeric match wins. Exhaustion never selects the default result.
    /// Float and rounding-mode values use their owning signature and the native
    /// canonical bit representation. Aggregate and uninterpreted carriers remain
    /// explicitly declined by this entry.
    ///
    /// # Errors
    /// Returns arity/sort errors, unsupported-domain errors or typed admission refusal.
    pub fn apply_scalar_admitted(
        &self,
        args: &[Value],
        budget: &mut Budget,
    ) -> Result<Value, IrError> {
        if args.len() != self.params.len() {
            return Err(IrError::ArityMismatch {
                expected: self.params.len(),
                found: args.len(),
            });
        }
        reserve::<Sort>(self.params.len(), budget)?;
        if !scalar(self.result) || self.params.iter().any(|sort| !scalar(*sort)) {
            return Err(IrError::Unsupported(
                "function admission requires supported scalar parameters and result",
            ));
        }
        for (value, sort) in args.iter().zip(&self.params) {
            checked(value, *sort, budget)?;
        }
        let result = match &self.storage {
            FuncStorage::Scalar { default, entries } => {
                reserve::<u128>(args.len(), budget)?;
                let work = u64::try_from(entries.len())
                    .map_err(|_| resource(Error::Work))?
                    .checked_mul(
                        u64::try_from(args.len())
                            .map_err(|_| resource(Error::Work))?
                            .saturating_add(1),
                    )
                    .ok_or_else(|| resource(Error::Work))?;
                budget.admit_evaluation(work, 0, 0).map_err(resource)?;
                let key: Vec<u128> = self
                    .params
                    .iter()
                    .zip(args)
                    .map(|(sort, value)| encode_to(*sort, value.scalar_code()))
                    .collect();
                let value = Value::from_scalar_code(
                    self.result,
                    entries.get(&key).copied().unwrap_or(*default),
                );
                return prepared_copy(&value, self.result, budget);
            }
            FuncStorage::FullValue { default, entries } => {
                let mut selected = default;
                for (key, value) in entries {
                    budget.admit_evaluation(1, 0, 0).map_err(resource)?;
                    if key.len() != args.len() {
                        return Err(IrError::ArityMismatch {
                            expected: args.len(),
                            found: key.len(),
                        });
                    }
                    let mut matches = true;
                    for ((stored, argument), sort) in key.iter().zip(args).zip(&self.params) {
                        checked(stored, *sort, budget)?;
                        if !equal_for_sort(stored, argument, *sort, budget)? {
                            matches = false;
                            break;
                        }
                    }
                    if matches {
                        selected = value;
                        break;
                    }
                }
                selected
            }
        };
        checked(result, self.result, budget)?;
        prepared_copy(result, self.result, budget)
    }
}
