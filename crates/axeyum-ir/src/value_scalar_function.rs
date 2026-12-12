//! Admitted scalar interpretation lookup using the evaluator's numeric equality.
use super::{FuncStorage, FuncValue, Sort, Value, encode_to, mask};
use crate::IrError;
use crate::poly_big::admitted::{Budget, Error};

fn resource(error: Error) -> IrError {
    IrError::AdmissionLimited(error)
}
fn scalar(sort: Sort) -> bool {
    matches!(
        sort,
        Sort::Bool | Sort::BitVec(1..) | Sort::Int | Sort::Real
    )
}
fn reserve<T>(count: usize, budget: &mut Budget) -> Result<(), IrError> {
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
    if value.sort() != sort {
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
impl FuncValue {
    /// Construct a complete Bool/BV/Int/Real interpretation under one allowance.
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
                "function admission requires Bool/BV/Int/Real parameters and result",
            ));
        }
        checked(default, result, budget)?;
        let default = crate::eval::copy_scalar_admitted(default, budget)?;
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
                for (left, right) in stored.iter().zip(key) {
                    if !crate::eval::equal_scalar_admitted(left, right, budget)? {
                        matches = false;
                        break;
                    }
                }
                if matches {
                    position = Some(index);
                    break;
                }
            }
            if crate::eval::equal_scalar_admitted(value, &default, budget)? {
                if let Some(index) = position {
                    let shifts =
                        u64::try_from(entries.len() - index).map_err(|_| resource(Error::Work))?;
                    budget.admit_evaluation(shifts, 0, 0).map_err(resource)?;
                    entries.remove(index);
                }
            } else {
                let value = crate::eval::copy_scalar_admitted(value, budget)?;
                if let Some(index) = position {
                    entries[index].1 = value;
                } else {
                    reserve::<Value>(key.len(), budget)?;
                    let key = key
                        .iter()
                        .map(|value| crate::eval::copy_scalar_admitted(value, budget))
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
                crate::eval::copy_scalar_admitted(&value, budget)
            }
            FuncStorage::FullValue { default, .. } => {
                checked(default, self.result, budget)?;
                crate::eval::copy_scalar_admitted(default, budget)
            }
        }
    }

    /// Apply a Bool/BV/Int/Real interpretation under one cumulative allowance.
    /// Numeric real keys use the evaluator's exact equality, including independently
    /// checked algebraic roots. Full-value rows are examined in stored order; the
    /// first numeric match wins. Exhaustion never selects the default result.
    /// Aggregate, floating-point and uninterpreted-carrier domains require further
    /// admission and are explicitly declined by this entry.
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
                "function admission requires Bool/BV/Int/Real parameters and result",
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
                return crate::eval::copy_scalar_admitted(&value, budget);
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
                        if !crate::eval::equal_scalar_admitted(stored, argument, budget)? {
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
        crate::eval::copy_scalar_admitted(result, budget)
    }
}
