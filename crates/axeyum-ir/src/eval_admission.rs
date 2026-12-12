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
        let sequence_supported = matches!(sort, Sort::Seq(element)
            if element.to_sort().is_some_and(crate::value::admitted_scalar_sort));
        let array_supported = matches!(sort, Sort::Array { index, element }
            if index.to_sort().is_some_and(crate::value::admitted_scalar_sort)
            && element.to_sort().is_some_and(crate::value::admitted_scalar_sort));
        if !crate::value::admitted_scalar_sort(sort) && !sequence_supported && !array_supported {
            return Err(IrError::Unsupported(
                "admitted evaluation requires supported scalar or flat compound sorts",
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
        if self.bounded_mode() && matches!(sort, Sort::Array { .. }) {
            return value
                .array_at_sort_admitted(sort, self.budget.as_deref_mut().expect("bounded mode"));
        }

        if self.bounded_mode()
            && let Sort::Seq(key) = sort
        {
            let Value::Seq(elements) = value else {
                return Err(IrError::Unsupported(
                    "sequence assignment requires a sequence value",
                ));
            };
            let element_sort = key
                .to_sort()
                .filter(|sort| crate::value::admitted_scalar_sort(*sort))
                .ok_or(IrError::Unsupported(
                    "sequence element sort is not admitted",
                ))?;
            self.vector(elements.len())?;
            let mut output = Vec::with_capacity(elements.len());
            for element in elements {
                if !crate::value::value_matches_sort(element, element_sort) {
                    return Err(IrError::SortsDiffer(element_sort, element.sort()));
                }
                output.push(self.canonical_copy(element, element_sort)?);
            }
            return Ok(Value::Seq(output));
        }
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
        if matches!(value, Value::Array(_) | Value::GenericArray(_)) {
            return value.array_at_sort_admitted(
                value.sort(),
                self.budget.as_deref_mut().expect("bounded mode"),
            );
        }
        if let Value::Seq(elements) = value {
            self.vector(elements.len())?;
            let mut copied = Vec::with_capacity(elements.len());
            for element in elements {
                if matches!(element, Value::Seq(_)) {
                    return Err(IrError::Unsupported("nested sequences are not admitted"));
                }
                copied.push(self.copy(element)?);
            }
            return Ok(Value::Seq(copied));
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

    pub(super) fn sequence_unit(&mut self, element: &Value) -> Result<Value, IrError> {
        self.vector(1)?;
        Ok(Value::Seq(vec![self.copy(element)?]))
    }
    pub(super) fn sequence_concat(
        &mut self,
        left: &Value,
        right: &Value,
    ) -> Result<Value, IrError> {
        let (Value::Seq(left), Value::Seq(right)) = (left, right) else {
            return Err(IrError::Unsupported("str.++ of non-sequence values"));
        };
        let count = left
            .len()
            .checked_add(right.len())
            .ok_or_else(|| limit(Limit::AddressSpace))?;
        self.vector(count)?;
        let mut output = Vec::with_capacity(count);
        for element in left.iter().chain(right) {
            output.push(self.copy(element)?);
        }
        Ok(Value::Seq(output))
    }
    fn sequence_equality(&mut self, left: &[Value], right: &[Value]) -> Result<bool, IrError> {
        self.charge(1, 128, 1)?;
        if left.len() != right.len() {
            return Ok(false);
        }
        for (left, right) in left.iter().zip(right) {
            self.charge(1, 0, 0)?;
            if !super::equal_scalar_admitted(
                left,
                right,
                self.budget.as_deref_mut().expect("bounded mode"),
            )? {
                return Ok(false);
            }
        }
        Ok(true)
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
    fn array_operation(
        &mut self,
        op: Op,
        values: &[Value],
        sort: Sort,
    ) -> Result<Option<Value>, IrError> {
        match op {
            Op::ConstArray {
                index: operator_index,
            } => {
                let Sort::Array { index, element } = sort else {
                    return Err(IrError::Unsupported(
                        "array constructor owning sort invariant",
                    ));
                };
                if operator_index != index {
                    return Err(IrError::Unsupported(
                        "array constructor index sort invariant",
                    ));
                }
                let i = index
                    .to_sort()
                    .ok_or(IrError::Unsupported("nested array index admission pending"))?;
                let e = element.to_sort().ok_or(IrError::Unsupported(
                    "nested array element admission pending",
                ))?;
                Value::array_constant_admitted(
                    i,
                    e,
                    &values[0],
                    self.budget.as_deref_mut().expect("bounded mode"),
                )
                .map(Some)
            }
            Op::Select => values[0]
                .array_select_admitted(
                    &values[1],
                    self.budget.as_deref_mut().expect("bounded mode"),
                )
                .map(Some),
            Op::Store => values[0]
                .array_store_admitted(
                    &values[1],
                    &values[2],
                    self.budget.as_deref_mut().expect("bounded mode"),
                )
                .map(Some),
            Op::Eq if matches!(values[0], Value::Array(_) | Value::GenericArray(_)) => values[0]
                .array_equal_admitted(
                    &values[1],
                    self.budget.as_deref_mut().expect("bounded mode"),
                )
                .map(|value| Some(Value::Bool(value))),
            _ => Ok(None),
        }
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
        if let Some(value) = self.array_operation(op, values, sort)? {
            return Ok(Some(value));
        }
        if matches!(op, Op::FpFromBits { .. } | Op::RoundingModeFromBits) {
            return self.canonical_copy(&values[0], sort).map(Some);
        }
        if matches!(op, Op::Eq)
            && let [Value::Seq(left), Value::Seq(right)] = values
        {
            return self
                .sequence_equality(left, right)
                .map(Value::Bool)
                .map(Some);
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
            Sort::Seq(_) => 0,
            Sort::Int if matches!(op, Op::SeqLen) => match &values[0] {
                Value::Seq(elements) => {
                    u64::from(usize::BITS - elements.len().leading_zeros()).max(1)
                }
                _ => bits,
            },
            Sort::Int | Sort::Real => bits,
            _ => return Err(IrError::Unsupported("unadmitted scalar result sort")),
        };
        let span = bits.checked_add(output).ok_or_else(|| limit(Limit::Work))?;
        let work = if matches!(
            op,
            Op::SeqEmpty(_) | Op::SeqUnit | Op::SeqConcat | Op::SeqLen
        ) {
            span
        } else {
            span.checked_mul(span).ok_or_else(|| limit(Limit::Work))?
        };
        let bytes = span
            .checked_add(7)
            .and_then(|v| v.checked_div(8))
            .and_then(|v| v.checked_add(128))
            .and_then(|v| v.checked_mul(8))
            .ok_or_else(|| limit(Limit::Storage))?;
        self.charge(work, bytes, output)?;
        match op {
            Op::SeqUnit => self.sequence_unit(&values[0]).map(Some),
            Op::SeqConcat => self.sequence_concat(&values[0], &values[1]).map(Some),
            _ => Ok(None),
        }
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
        Value::Seq(elements) => elements.iter().try_fold(0_u64, |total, element| {
            if matches!(element, Value::Seq(_)) {
                return Err(IrError::Unsupported("nested sequences are not admitted"));
            }
            total
                .checked_add(value_bits(element)?)
                .ok_or_else(|| limit(Limit::Precision))
        }),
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
    #[test]
    fn sequence_equality_charges_exact_algebraic_comparison() {
        let root = |p| {
            Value::RealAlgebraic(
                RealAlgebraic::new(p, Rational::integer(1), Rational::integer(2)).unwrap(),
            )
        };
        let left = [root(vec![-2, 0, 1])];
        let right = [root(vec![-4, 0, 0, 0, 1])];
        let mut tiny = Budget::new(crate::poly_big::admitted::Limits {
            coefficients: 0,
            ..Default::default()
        });
        assert!(matches!(
            Admission::bounded(&mut tiny).sequence_equality(&left, &right),
            Err(IrError::AdmissionLimited(Limit::Coefficients))
        ));
        let mut positive = Budget::new(crate::poly_big::admitted::Limits::default());
        assert!(
            Admission::bounded(&mut positive)
                .sequence_equality(&left, &right)
                .unwrap()
        );
    }
    use super::*;
    use crate::poly_big::admitted::Limits;

    #[test]
    fn admitted_sequences_match_native_empty_unit_concat_length_and_equality() {
        let mut arena = TermArena::new();
        let fp_bits = arena.bv_const(32, 0x7fc0_1234).unwrap();
        let float = arena.fp_from_bits(fp_bits, 8, 24).unwrap();
        let rm_bits = arena.bv_const(3, 7).unwrap();
        let rounding = arena.rounding_mode_from_bits(rm_bits).unwrap();
        for (sort, element) in [
            (
                crate::ArraySortKey::BitVec(18),
                arena.bv_const(18, 0x0002_ffff).unwrap(),
            ),
            (crate::ArraySortKey::Bool, arena.bool_const(true)),
            (crate::ArraySortKey::Int, arena.int_const(-7)),
            (
                crate::ArraySortKey::Real,
                arena.real_const(Rational::integer(3)),
            ),
            (crate::ArraySortKey::Float { exp: 8, sig: 24 }, float),
            (crate::ArraySortKey::RoundingMode, rounding),
        ] {
            let empty = arena.seq_empty(sort);
            let unit = arena.seq_unit(element).unwrap();
            let joined = arena.seq_concat(empty, unit).unwrap();
            let doubled = arena.seq_concat(joined, unit).unwrap();
            let length = arena.seq_len(doubled).unwrap();
            let equal = arena.eq(joined, unit).unwrap();
            for term in [empty, unit, joined, doubled, length, equal] {
                let expected = crate::eval(&arena, term, &Assignment::new()).unwrap();
                let actual = crate::eval_scalar_admitted(
                    &arena,
                    term,
                    &Assignment::new(),
                    &mut Budget::new(Limits::default()),
                )
                .unwrap();
                assert_eq!(actual, expected);
            }
        }
    }

    #[test]
    fn admitted_array_constructor_checks_operator_and_result_index_sorts() {
        let mut budget = Budget::new(Limits::default());
        let mut admission = Admission::bounded(&mut budget);
        let sort = Sort::Array {
            index: crate::ArraySortKey::Bool,
            element: crate::ArraySortKey::Bool,
        };
        assert!(matches!(
            admission.operation(
                Op::ConstArray {
                    index: crate::ArraySortKey::Int
                },
                &[Value::Bool(false)],
                sort
            ),
            Err(IrError::Unsupported(_))
        ));
        assert!(
            admission
                .operation(
                    Op::ConstArray {
                        index: crate::ArraySortKey::Bool
                    },
                    &[Value::Bool(false)],
                    sort
                )
                .unwrap()
                .is_some()
        );
    }

    #[test]
    fn admitted_sequence_assignment_rejects_mixed_scalar_elements() {
        let mut arena = TermArena::new();
        let symbol = arena
            .declare("bools", Sort::Seq(crate::ArraySortKey::Bool))
            .unwrap();
        let term = arena.var(symbol);
        let mut assignment = Assignment::new();
        assignment.set(symbol, Value::Seq(vec![Value::Bool(true), Value::Int(1)]));
        assert!(
            crate::eval_scalar_admitted(
                &arena,
                term,
                &assignment,
                &mut Budget::new(Limits::default())
            )
            .is_err()
        );
    }

    #[test]
    fn admitted_sequence_assignment_checks_owning_sort_for_empty_and_each_element() {
        for (key, element) in [
            (crate::ArraySortKey::Bool, Value::Bool(true)),
            (crate::ArraySortKey::Int, Value::Int(-7)),
            (crate::ArraySortKey::Real, Value::Real(Rational::integer(3))),
            (
                crate::ArraySortKey::BitVec(18),
                Value::Bv {
                    width: 18,
                    value: 0x3ffff,
                },
            ),
            (
                crate::ArraySortKey::Float { exp: 8, sig: 24 },
                Value::Bv {
                    width: 32,
                    value: 0x3f80_0000,
                },
            ),
            (
                crate::ArraySortKey::RoundingMode,
                Value::Bv { width: 3, value: 0 },
            ),
        ] {
            let mut arena = TermArena::new();
            let symbol = arena.declare("xs", Sort::Seq(key)).unwrap();
            let term = arena.var(symbol);
            for elements in [vec![], vec![element.clone(), element.clone()]] {
                let expected = Value::Seq(elements);
                let mut assignment = Assignment::new();
                assignment.set(symbol, expected.clone());
                let actual = crate::eval_scalar_admitted(
                    &arena,
                    term,
                    &assignment,
                    &mut Budget::new(Limits::default()),
                );
                assert_eq!(actual.unwrap(), expected, "{key:?}");
            }
        }
        let mut arena = TermArena::new();
        let symbol = arena
            .declare("bools", Sort::Seq(crate::ArraySortKey::Bool))
            .unwrap();
        let term = arena.var(symbol);
        for bad in [
            Value::Bool(true),
            Value::Seq(vec![Value::Int(1)]),
            Value::Seq(vec![Value::Bool(true), Value::Int(1)]),
        ] {
            let mut assignment = Assignment::new();
            assignment.set(symbol, bad);
            assert!(
                crate::eval_scalar_admitted(
                    &arena,
                    term,
                    &assignment,
                    &mut Budget::new(Limits::default())
                )
                .is_err()
            );
        }
    }

    #[test]
    fn admitted_sequence_assignments_and_shared_concatenation_preserve_values() {
        let mut arena = TermArena::new();
        let symbol = arena.declare("text", Sort::string()).unwrap();
        let variable = arena.var(symbol);
        let character = arena.bv_const(18, 0).unwrap();
        let unit = arena.seq_unit(character).unwrap();
        let mut term = variable;
        for _ in 0..64 {
            term = arena.seq_concat(term, unit).unwrap();
        }
        let length = arena.seq_len(term).unwrap();
        let mut assignment = Assignment::new();
        assignment.set(
            symbol,
            Value::Seq(vec![
                Value::Bv {
                    width: 18,
                    value: 0x0002_ffff
                };
                3
            ]),
        );
        for root in [variable, term, length] {
            let expected = crate::eval(&arena, root, &assignment).unwrap();
            let actual = crate::eval_scalar_admitted(
                &arena,
                root,
                &assignment,
                &mut Budget::new(Limits::default()),
            )
            .unwrap();
            assert_eq!(actual, expected);
        }
        assert_eq!(
            crate::eval_scalar_admitted(
                &arena,
                length,
                &assignment,
                &mut Budget::new(Limits::default())
            )
            .unwrap(),
            Value::Int(67)
        );
        let mut denied = Budget::new(Limits {
            bytes: 512,
            ..Limits::default()
        });
        assert!(matches!(
            crate::eval_scalar_admitted(&arena, term, &assignment, &mut denied),
            Err(IrError::AdmissionLimited(Limit::Storage))
        ));
    }

    #[test]
    fn admitted_sequence_payload_is_not_a_numeric_component_and_memo_hits_admit_copying() {
        let mut arena = TermArena::new();
        let symbol = arena.declare("long_text", Sort::string()).unwrap();
        let variable = arena.var(symbol);
        let joined = arena.seq_concat(variable, variable).unwrap();
        let length = arena.seq_len(joined).unwrap();
        let equal = arena.eq(joined, joined).unwrap();
        let mut assignment = Assignment::new();
        assignment.set(
            symbol,
            Value::Seq(vec![
                Value::Bv {
                    width: 18,
                    value: 65
                };
                1024
            ]),
        );
        let mut memo = std::collections::HashMap::new();
        let mut budget = Budget::new(Limits::default());
        for root in [joined, length, equal] {
            let expected = crate::eval(&arena, root, &assignment).unwrap();
            let actual =
                crate::eval_with_memo_admitted(&arena, root, &assignment, &mut memo, &mut budget)
                    .unwrap();
            assert_eq!(actual, expected);
        }
        assert_eq!(memo.get(&length), Some(&Value::Int(2048)));
        let before = memo.len();
        let mut denied = Budget::new(Limits {
            work: 0,
            ..Limits::default()
        });
        assert!(matches!(
            crate::eval_with_memo_admitted(&arena, joined, &assignment, &mut memo, &mut denied),
            Err(IrError::AdmissionLimited(Limit::Work))
        ));
        assert_eq!(memo.len(), before);
    }

    #[test]
    fn admitted_sequence_storage_is_reserved_before_copy_and_concat() {
        let input = Value::Seq(vec![Value::Bool(true); 8]);
        for concatenate in [false, true] {
            let mut denied = Budget::new(Limits {
                bytes: 512,
                ..Limits::default()
            });
            let mut admission = Admission::bounded(&mut denied);
            let result = if concatenate {
                admission.sequence_concat(&input, &input)
            } else {
                admission.copy(&input)
            };
            assert!(matches!(
                result,
                Err(IrError::AdmissionLimited(Limit::Storage))
            ));
            assert_eq!(denied.usage().bytes, 0);
        }
        let mut work_denied = Budget::new(Limits {
            work: 0,
            ..Limits::default()
        });
        assert!(matches!(
            Admission::bounded(&mut work_denied).copy(&input),
            Err(IrError::AdmissionLimited(Limit::Work))
        ));
        let mut nested_budget = Budget::new(Limits::default());
        assert!(matches!(
            Admission::bounded(&mut nested_budget).copy(&Value::Seq(vec![input.clone()])),
            Err(IrError::Unsupported(_))
        ));
        let mut allowed = Budget::new(Limits::default());
        let actual = Admission::bounded(&mut allowed)
            .sequence_concat(&input, &input)
            .unwrap();
        assert_eq!(actual, Value::Seq(vec![Value::Bool(true); 16]));
        assert!(allowed.usage().bytes >= 16 * 128);
    }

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
