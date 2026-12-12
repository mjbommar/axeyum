//! Admission policy for the shared ground scalar evaluator body.
use super::{Assignment, IrError, Op, Rational, Sort, TermArena, TermId, Value};
use crate::RealAlgebraic;
use crate::poly_big::admitted::{Budget, Error as Limit};
use crate::term::TermNode;
use std::borrow::Cow;

pub(super) struct Admission<'a> {
    budget: Option<&'a mut Budget>,
}
impl<'a> Admission<'a> {
    pub(super) fn unbounded() -> Self {
        Self { budget: None }
    }
    pub(super) fn bounded(budget: &'a mut Budget) -> Self {
        Self {
            budget: Some(budget),
        }
    }
    pub(super) fn numeric_budget(&mut self) -> Option<&mut Budget> {
        self.budget.as_deref_mut()
    }
    pub(super) fn bounded_mode(&self) -> bool {
        self.budget.is_some()
    }
    fn charge(&mut self, work: u64, bytes: u64, bits: u64) -> Result<(), IrError> {
        if let Some(budget) = &mut self.budget {
            budget.admit_evaluation(work, bytes, bits).map_err(limit)?;
        }
        Ok(())
    }
    pub(super) fn vector(&mut self, count: usize) -> Result<(), IrError> {
        if !self.bounded_mode() {
            return Ok(());
        }
        let address = count
            .checked_mul(core::mem::size_of::<Value>())
            .and_then(|n| n.checked_add(core::mem::size_of::<Vec<Value>>()))
            .ok_or_else(|| limit(Limit::AddressSpace))?;
        if address > isize::MAX as usize {
            return Err(limit(Limit::AddressSpace));
        }
        let count = u64::try_from(count).map_err(|_| limit(Limit::AddressSpace))?;
        let bytes = count
            .checked_mul(128)
            .and_then(|v| v.checked_add(32))
            .ok_or_else(|| limit(Limit::Storage))?;
        self.charge(count, bytes, 0)
    }
    pub(super) fn node(&mut self, arena: &TermArena, term: TermId) -> Result<(), IrError> {
        if !self.bounded_mode() {
            return Ok(());
        }
        let sort = arena.sort_of(term);
        if !crate::value::admitted_scalar_sort(sort) {
            return Err(IrError::Unsupported(
                "admitted ground scalar evaluation requires a supported scalar sort",
            ));
        }
        let bits = match arena.node(term) {
            TermNode::BoolConst(_) => 1,
            TermNode::BvConst { width, .. } => u64::from(*width),
            TermNode::WideBvConst(value) => u64::from(value.width()),
            TermNode::IntConst(value) => u64::from(128 - value.unsigned_abs().leading_zeros()),
            TermNode::WideIntConst(value) => value.bits(),
            TermNode::RealConst(value) => {
                let (n, d) = value.component_bits();
                n.max(d)
            }
            _ => match sort {
                Sort::Bool => 1,
                Sort::BitVec(width) => u64::from(width),
                Sort::Float { exp, sig } => u64::from(exp) + u64::from(sig),
                Sort::RoundingMode => 3,
                _ => 0,
            },
        };
        self.charge(1, 256, bits)
    }
    pub(super) fn canonical_copy(&mut self, value: &Value, sort: Sort) -> Result<Value, IrError> {
        if let Some(budget) = self.budget.as_deref_mut()
            && matches!(sort, Sort::Float { .. } | Sort::RoundingMode)
        {
            value.scalar_at_sort_admitted(sort, budget)
        } else {
            Ok(crate::value::canonicalize_for_sort(sort, self.copy(value)?))
        }
    }
    pub(super) fn payload(&mut self, bits: u64) -> Result<(), IrError> {
        let bytes = bits
            .checked_add(7)
            .and_then(|v| v.checked_div(8))
            .and_then(|v| v.checked_add(64))
            .ok_or_else(|| limit(Limit::Storage))?;
        self.charge(bits.saturating_add(1), bytes, bits)
    }
    pub(super) fn copy(&mut self, value: &Value) -> Result<Value, IrError> {
        if !self.bounded_mode() {
            return Ok(value.clone());
        }
        if let Value::RealAlgebraic(value) = value {
            Ok(Value::RealAlgebraic(
                value
                    .clone_admitted(self.budget.as_deref_mut().expect("bounded mode"))
                    .map_err(limit)?,
            ))
        } else {
            self.payload(value_bits(value)?)?;
            Ok(value.clone())
        }
    }

    pub(super) fn division_lookup(&mut self, assignment: &Assignment) -> Result<(), IrError> {
        if !self.bounded_mode() {
            return Ok(());
        }
        // Reserve the native rational hash lookup's possible key comparisons and
        // pool-value temporaries before real_div_zero_hit uses that table.
        if let Some(values) = &assignment.real_div_zero {
            let count = u64::try_from(values.len()).map_err(|_| limit(Limit::Work))?;
            self.charge(count, 0, 0)?;
            let mut largest = 0u64;
            for (key, value) in values.iter() {
                let (kn, kd) = key.component_bits();
                let (vn, vd) = value.component_bits();
                largest = largest.max(kn).max(kd).max(vn).max(vd);
            }
            let span = largest
                .checked_mul(4)
                .and_then(|v| v.checked_add(1))
                .ok_or_else(|| limit(Limit::Work))?;
            let work = span
                .checked_mul(span)
                .and_then(|v| v.checked_mul(count))
                .ok_or_else(|| limit(Limit::Work))?;
            let bytes = span
                .checked_add(7)
                .and_then(|v| v.checked_div(8))
                .and_then(|v| v.checked_add(128))
                .and_then(|v| v.checked_mul(8))
                .and_then(|v| v.checked_mul(count))
                .ok_or_else(|| limit(Limit::Storage))?;
            self.charge(work, bytes, largest)?;
        }
        Ok(())
    }
    pub(super) fn operation(
        &mut self,
        op: Op,
        values: &[Value],
        sort: Sort,
    ) -> Result<Option<Value>, IrError> {
        if !self.bounded_mode() {
            return Ok(None);
        }
        self.vector(values.len())?;
        if matches!(op, Op::FpFromBits { .. } | Op::RoundingModeFromBits) {
            return self.canonical_copy(&values[0], sort).map(Some);
        }
        if matches!(op, Op::Ite) {
            let selected = if values[0].as_bool().expect("typed ITE condition") {
                &values[1]
            } else {
                &values[2]
            };
            return self.copy(selected).map(Some);
        }
        if let Some(result) = real_operation(
            op,
            values,
            self.budget.as_deref_mut().expect("bounded mode"),
        )? {
            return Ok(Some(result));
        }
        let mut bits = 1u64;
        for value in values {
            bits = bits
                .checked_add(value_bits(value)?)
                .ok_or_else(|| limit(Limit::Precision))?;
        }
        let output = match sort {
            Sort::Bool => 1,
            Sort::BitVec(width) => u64::from(width),
            Sort::Int if matches!(op, Op::IntPow2) => match values[0].as_int() {
                Some(exponent) if (0..127).contains(&exponent) => {
                    u64::try_from(exponent).expect("bounded nonnegative exponent") + 1
                }
                // Negative exponents produce zero. Out-of-range or wide
                // exponents are declined by the native evaluator before a result.
                Some(exponent) if exponent < 0 => 0,
                _ => bits,
            },
            Sort::Int | Sort::Real => bits,
            _ => return Err(IrError::Unsupported("unadmitted scalar result sort")),
        };
        let span = bits.checked_add(output).ok_or_else(|| limit(Limit::Work))?;
        let work = span.checked_mul(span).ok_or_else(|| limit(Limit::Work))?;
        let bytes = span
            .checked_add(7)
            .and_then(|v| v.checked_div(8))
            .and_then(|v| v.checked_add(128))
            .and_then(|v| v.checked_mul(8))
            .ok_or_else(|| limit(Limit::Storage))?;
        self.charge(work, bytes, output)?;
        Ok(None)
    }
}
fn value_bits(value: &Value) -> Result<u64, IrError> {
    match value {
        Value::Bool(_) => Ok(1),
        Value::Bv { width, .. } => Ok(u64::from(*width)),
        Value::WideBv(value) => Ok(u64::from(value.width())),
        Value::Int(value) => Ok(u64::from(128 - value.unsigned_abs().leading_zeros())),
        Value::WideInt(value) => Ok(value.bits()),
        Value::Real(value) => {
            let (n, d) = value.component_bits();
            Ok(n.max(d))
        }
        Value::RealAlgebraic(_) => Err(IrError::Unsupported(
            "algebraic operand needs admitted numeric operation",
        )),
        _ => Err(IrError::Unsupported(
            "value kind is outside admitted ground scalar evaluation",
        )),
    }
}
fn limit(error: Limit) -> IrError {
    IrError::AdmissionLimited(error)
}
fn root_operand<'v>(
    value: &'v Value,
    budget: &mut Budget,
) -> Result<Cow<'v, RealAlgebraic>, IrError> {
    match value {
        Value::RealAlgebraic(value) => Ok(Cow::Borrowed(value)),
        Value::Real(value) => Ok(Cow::Owned(
            RealAlgebraic::from_rational_admitted(*value, budget).map_err(limit)?,
        )),
        _ => Err(IrError::Unsupported("real arithmetic needs real operands")),
    }
}
fn real_result(value: RealAlgebraic, budget: &mut Budget) -> Result<Value, IrError> {
    match value.as_rational_admitted(budget).map_err(limit)? {
        Some(value) => Ok(Value::Real(value)),
        None => Ok(Value::RealAlgebraic(value)),
    }
}
fn rational_work(values: &[Value], budget: &mut Budget) -> Result<(), IrError> {
    let mut bits = 1u64;
    for value in values {
        let Value::Real(value) = value else {
            return Err(IrError::Unsupported(
                "rational operation needs rational operands",
            ));
        };
        let (n, d) = value.component_bits();
        bits = bits
            .checked_add(n)
            .and_then(|v| v.checked_add(d))
            .ok_or_else(|| limit(Limit::Precision))?;
    }
    let work = bits.checked_mul(bits).ok_or_else(|| limit(Limit::Work))?;
    let bytes = bits
        .checked_add(7)
        .and_then(|v| v.checked_div(8))
        .and_then(|v| v.checked_add(128))
        .and_then(|v| v.checked_mul(8))
        .ok_or_else(|| limit(Limit::Storage))?;
    budget.admit_evaluation(work, bytes, bits).map_err(limit)
}
fn real_operation(op: Op, values: &[Value], budget: &mut Budget) -> Result<Option<Value>, IrError> {
    let numeric = matches!(
        op,
        Op::RealNeg
            | Op::RealAdd
            | Op::RealSub
            | Op::RealMul
            | Op::RealDiv
            | Op::RealLt
            | Op::RealLe
            | Op::RealGt
            | Op::RealGe
    ) || matches!(op, Op::Eq) && values.iter().all(super::is_real_value);
    if !numeric {
        return Ok(None);
    }
    if values
        .iter()
        .any(|value| matches!(value, Value::RealAlgebraic(_)))
    {
        if matches!(op, Op::RealDiv) {
            return Err(IrError::AlgebraicArithmeticUnsupported { op: "real_div" });
        }
        let left = root_operand(&values[0], budget)?;
        if matches!(op, Op::RealNeg) {
            return real_result(left.neg_admitted(budget).map_err(limit)?, budget).map(Some);
        }
        let right = root_operand(&values[1], budget)?;
        let result = match op {
            Op::RealAdd => left.add_admitted(&right, budget).map_err(limit)?,
            Op::RealSub => {
                let negative = right.neg_admitted(budget).map_err(limit)?;
                left.add_admitted(&negative, budget).map_err(limit)?
            }
            Op::RealMul => left.mul_admitted(&right, budget).map_err(limit)?,
            Op::Eq | Op::RealLt | Op::RealLe | Op::RealGt | Op::RealGe => {
                let order = left.compare_admitted(&right, budget).map_err(limit)?;
                let value = match op {
                    Op::Eq => order.is_eq(),
                    Op::RealLt => order.is_lt(),
                    Op::RealLe => order.is_le(),
                    Op::RealGt => order.is_gt(),
                    _ => order.is_ge(),
                };
                return Ok(Some(Value::Bool(value)));
            }
            _ => return Err(IrError::Unsupported("unadmitted algebraic operator")),
        };
        return real_result(result, budget).map(Some);
    }
    rational_work(values, budget)?;
    let Value::Real(left) = values[0] else {
        return Err(IrError::Unsupported("real arithmetic operand"));
    };
    if matches!(op, Op::RealNeg) {
        return left
            .wide_neg()
            .map(Value::Real)
            .map(Some)
            .ok_or_else(|| limit(Limit::RationalPool));
    }
    let Value::Real(right) = values[1] else {
        return Err(IrError::Unsupported("real arithmetic operand"));
    };
    let result = match op {
        Op::RealAdd => left.wide_add(right),
        Op::RealSub => left.wide_sub(right),
        Op::RealMul => left.wide_mul(right),
        Op::RealDiv if right.is_zero() => Some(Rational::zero()),
        Op::RealDiv => left.wide_div(right),
        Op::Eq | Op::RealLt | Op::RealLe | Op::RealGt | Op::RealGe => {
            let order = left.wide_cmp(&right);
            let value = match op {
                Op::Eq => order.is_eq(),
                Op::RealLt => order.is_lt(),
                Op::RealLe => order.is_le(),
                Op::RealGt => order.is_gt(),
                _ => order.is_ge(),
            };
            return Ok(Some(Value::Bool(value)));
        }
        _ => return Err(IrError::Unsupported("unadmitted real arithmetic")),
    };
    result
        .map(Value::Real)
        .map(Some)
        .ok_or_else(|| limit(Limit::RationalPool))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::poly_big::admitted::Limits;

    #[test]
    fn pow2_result_width_is_admitted_before_native_evaluation() {
        let mut denied = Budget::new(Limits {
            component_bits: 16,
            ..Limits::default()
        });
        assert!(matches!(
            Admission::bounded(&mut denied).operation(Op::IntPow2, &[Value::Int(20)], Sort::Int),
            Err(IrError::AdmissionLimited(Limit::Precision))
        ));
        // Only the operand-vector reservation was consumed; operation work
        // was refused with the predicted result width before native arithmetic.
        assert_eq!(denied.usage().work, 1);
        let mut accepted = Budget::new(Limits {
            component_bits: 21,
            ..Limits::default()
        });
        assert!(
            Admission::bounded(&mut accepted)
                .operation(Op::IntPow2, &[Value::Int(20)], Sort::Int)
                .unwrap()
                .is_none()
        );
        let mut negative = Budget::new(Limits {
            component_bits: 8,
            ..Limits::default()
        });
        assert!(
            Admission::bounded(&mut negative)
                .operation(Op::IntPow2, &[Value::Int(-20)], Sort::Int)
                .unwrap()
                .is_none()
        );
    }
}
