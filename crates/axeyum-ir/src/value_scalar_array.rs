//! Flat arrays under one scalar/numeric/retention allowance.
use super::scalar_function::{equal_for_sort, reserve, scalar};
use super::{ArraySortKey, ArrayValue, GenericArrayValue, Sort, Value};
use crate::IrError;
use crate::poly_big::admitted::{Budget, Error};
use std::fmt::Write;

fn resource(error: Error) -> IrError {
    IrError::AdmissionLimited(error)
}
fn charge(budget: &mut Budget, work: u64, bytes: u64) -> Result<(), IrError> {
    budget.admit_evaluation(work, bytes, 0).map_err(resource)
}
fn components(sort: Sort) -> Result<(ArraySortKey, ArraySortKey, Sort, Sort), IrError> {
    let Sort::Array { index, element } = sort else {
        return Err(IrError::Unsupported(
            "admitted array requires owning array sort",
        ));
    };
    let i = index
        .to_sort()
        .filter(|s| scalar(*s))
        .ok_or(IrError::Unsupported(
            "admitted array requires scalar index sort",
        ))?;
    let e = element
        .to_sort()
        .filter(|s| scalar(*s))
        .ok_or(IrError::Unsupported(
            "admitted array requires scalar element sort",
        ))?;
    Ok((index, element, i, e))
}
fn own_sort(value: &Value) -> Result<Sort, IrError> {
    if !matches!(value, Value::Array(_) | Value::GenericArray(_)) {
        return Err(IrError::Unsupported("expected native array value"));
    }
    Ok(value.sort())
}
fn scalar_payload(value: &Value) -> Result<(), IrError> {
    if matches!(
        value,
        Value::Bool(_)
            | Value::Bv { .. }
            | Value::WideBv(_)
            | Value::Int(_)
            | Value::WideInt(_)
            | Value::Real(_)
            | Value::RealAlgebraic(_)
    ) {
        Ok(())
    } else {
        Err(IrError::Unsupported(
            "array payload requires a scalar value",
        ))
    }
}
struct Parts {
    index: ArraySortKey,
    element: ArraySortKey,
    default: Value,
    rows: Vec<(Value, Value)>,
    compact: bool,
}
impl Parts {
    fn sorts(&self) -> (Sort, Sort) {
        (
            self.index.to_sort().expect("checked scalar index"),
            self.element.to_sort().expect("checked scalar element"),
        )
    }
    fn finish(self, budget: &mut Budget) -> Result<Value, IrError> {
        charge(budget, self.rows.len() as u64 + 1, 256)?;
        if self.compact {
            let (ArraySortKey::BitVec(index_width), ArraySortKey::BitVec(element_width)) =
                (self.index, self.element)
            else {
                return Err(IrError::Unsupported("compact array component invariant"));
            };
            reserve::<(Value, Value)>(
                self.rows
                    .len()
                    .checked_mul(2)
                    .ok_or_else(|| resource(Error::AddressSpace))?,
                budget,
            )?;
            let (_, default) = self
                .default
                .as_bv()
                .ok_or(IrError::Unsupported("compact array default invariant"))?;
            let mut result = ArrayValue::constant(index_width, element_width, default);
            for (index, element) in self.rows {
                let (_, key) = index
                    .as_bv()
                    .ok_or(IrError::Unsupported("compact array key invariant"))?;
                let (_, value) = element
                    .as_bv()
                    .ok_or(IrError::Unsupported("compact array value invariant"))?;
                result.entries.insert(key, value);
            }
            Ok(Value::Array(result))
        } else {
            Ok(Value::GenericArray(GenericArrayValue {
                index: self.index,
                element: self.element,
                default: Box::new(self.default),
                entries: self.rows,
            }))
        }
    }
}
fn retain_row(
    parts: &mut Parts,
    key: Value,
    value: Value,
    budget: &mut Budget,
) -> Result<(), IrError> {
    let (i, e) = parts.sorts();
    for (old_key, old_value) in &parts.rows {
        charge(budget, 1, 0)?;
        if equal_for_sort(old_key, &key, i, budget)? {
            return if equal_for_sort(old_value, &value, e, budget)? {
                Ok(())
            } else {
                Err(IrError::Unsupported(
                    "ambiguous semantic array index values",
                ))
            };
        }
    }
    if !equal_for_sort(&value, &parts.default, e, budget)? {
        parts.rows.push((key, value));
    }
    Ok(())
}
fn copy_parts(value: &Value, sort: Sort, budget: &mut Budget) -> Result<Parts, IrError> {
    let (index, element, i, e) = components(sort)?;
    if own_sort(value)? != sort {
        return Err(IrError::SortsDiffer(sort, value.sort()));
    }
    let count = match value {
        Value::Array(a) => a.entries.len(),
        Value::GenericArray(a) => a.entries.len(),
        _ => return Err(IrError::Unsupported("expected native array value")),
    };
    charge(budget, 1, 256)?;
    reserve::<(Value, Value)>(count, budget)?;
    let mut parts = match value {
        Value::Array(a) => {
            if a.index_width > 128 || a.element_width > 128 {
                return Err(IrError::Unsupported(
                    "wide components require generic array storage",
                ));
            }
            let default = Value::Bv {
                width: a.element_width,
                value: a.default,
            }
            .scalar_at_sort_admitted(e, budget)?;
            let mut parts = Parts {
                index,
                element,
                default,
                rows: Vec::with_capacity(count),
                compact: true,
            };
            for (&key, &value) in &a.entries {
                let key = Value::Bv {
                    width: a.index_width,
                    value: key,
                }
                .scalar_at_sort_admitted(i, budget)?;
                let value = Value::Bv {
                    width: a.element_width,
                    value,
                }
                .scalar_at_sort_admitted(e, budget)?;
                retain_row(&mut parts, key, value, budget)?;
            }
            parts
        }
        Value::GenericArray(a) => {
            scalar_payload(&a.default)?;
            let default = a.default.scalar_at_sort_admitted(e, budget)?;
            let mut parts = Parts {
                index,
                element,
                default,
                rows: Vec::with_capacity(count),
                compact: false,
            };
            for (key, value) in &a.entries {
                scalar_payload(key)?;
                scalar_payload(value)?;
                let key = key.scalar_at_sort_admitted(i, budget)?;
                let value = value.scalar_at_sort_admitted(e, budget)?;
                retain_row(&mut parts, key, value, budget)?;
            }
            parts
        }
        _ => unreachable!("array shape checked above"),
    };
    sort_rows(&mut parts.rows, budget)?;
    Ok(parts)
}
fn display_bound(value: &Value, budget: &mut Budget) -> Result<u64, IrError> {
    let bits = match value {
        Value::Bool(_) => 1,
        Value::Bv { width, .. } => u64::from(*width),
        Value::WideBv(value) => u64::from(value.width()),
        Value::Int(_) => 128,
        Value::WideInt(value) => value.bits(),
        Value::Real(value) => {
            let (n, d) = value.component_bits();
            n.saturating_add(d)
        }
        Value::RealAlgebraic(value) => {
            let n = value.defining_poly().len() as u64;
            charge(budget, n + 4, 0)?;
            let mut bits = n.checked_mul(64).ok_or_else(|| resource(Error::Work))?;
            for coefficient in value.defining_poly() {
                bits = bits
                    .checked_add(coefficient.bits() + 1)
                    .ok_or_else(|| resource(Error::Work))?;
            }
            let (lo, hi) = value.interval_ref();
            for component in [lo.numer(), lo.denom(), hi.numer(), hi.denom()] {
                bits = bits
                    .checked_add(component.bits() + 1)
                    .ok_or_else(|| resource(Error::Work))?;
            }
            bits
        }
        _ => {
            return Err(IrError::Unsupported(
                "array key formatter requires scalar value",
            ));
        }
    };
    bits.checked_add(256)
        .ok_or_else(|| resource(Error::Storage))
}
struct KeySink {
    text: String,
    limit: usize,
}
impl Write for KeySink {
    fn write_str(&mut self, s: &str) -> std::fmt::Result {
        if self
            .text
            .len()
            .checked_add(s.len())
            .is_none_or(|n| n > self.limit)
        {
            return Err(std::fmt::Error);
        }
        self.text.push_str(s);
        Ok(())
    }
}
fn display_key(value: &Value, budget: &mut Budget) -> Result<(String, u64), IrError> {
    let bound = display_bound(value, budget)?;
    let work = if matches!(value, Value::Bool(_) | Value::Bv { .. } | Value::WideBv(_)) {
        bound.saturating_mul(4)
    } else {
        bound
            .checked_mul(bound)
            .ok_or_else(|| resource(Error::Work))?
    };
    charge(
        budget,
        work,
        bound
            .checked_mul(4)
            .and_then(|n| n.checked_add(128))
            .ok_or_else(|| resource(Error::Storage))?,
    )?;
    let count = usize::try_from(bound).map_err(|_| resource(Error::AddressSpace))?;
    if count > isize::MAX as usize {
        return Err(resource(Error::AddressSpace));
    }
    let mut sink = KeySink {
        text: String::with_capacity(count),
        limit: count,
    };
    write!(&mut sink, "{}:{value}", value.sort()).map_err(|_| resource(Error::Storage))?;
    Ok((sink.text, bound))
}
fn sort_rows(rows: &mut Vec<(Value, Value)>, budget: &mut Budget) -> Result<(), IrError> {
    if rows.len() < 2 {
        return Ok(());
    }
    let n = rows.len();
    reserve::<(String, Value, Value)>(
        n.checked_mul(4)
            .ok_or_else(|| resource(Error::AddressSpace))?,
        budget,
    )?;
    let mut keyed = Vec::with_capacity(n);
    let mut maximum = 0;
    for (key, value) in std::mem::take(rows) {
        let (text, bound) = display_key(&key, budget)?;
        maximum = maximum.max(bound);
        keyed.push((text, key, value));
    }
    charge(
        budget,
        (n as u64)
            .checked_mul(n as u64)
            .and_then(|v| v.checked_mul(maximum))
            .ok_or_else(|| resource(Error::Work))?,
        0,
    )?;
    keyed.sort_by(|a, b| a.0.cmp(&b.0));
    *rows = keyed
        .into_iter()
        .map(|(_, key, value)| (key, value))
        .collect();
    Ok(())
}
struct Bounded<'a>(&'a mut Budget);
impl crate::eval::array_equality::EqualityPolicy for Bounded<'_> {
    fn same(&mut self, left: &Value, right: &Value, sort: ArraySortKey) -> Result<bool, IrError> {
        let sort = sort
            .to_sort()
            .filter(|s| scalar(*s))
            .ok_or(IrError::Unsupported(
                "bounded array comparison requires scalar components",
            ))?;
        equal_for_sort(left, right, sort, self.0)
    }
    fn prepare(&mut self, count: usize, keys: bool) -> Result<(), IrError> {
        let n = u64::try_from(count).map_err(|_| resource(Error::AddressSpace))?;
        charge(
            self.0,
            n.checked_mul(n)
                .and_then(|n| n.checked_add(1))
                .ok_or_else(|| resource(Error::Work))?,
            256,
        )?;
        if keys {
            let capacity = count
                .checked_mul(2)
                .ok_or_else(|| resource(Error::AddressSpace))?
                .max(4);
            reserve::<std::borrow::Cow<'static, Value>>(capacity, self.0)?;
        }
        Ok(())
    }
    fn visit(&mut self) -> Result<(), IrError> {
        charge(self.0, 1, 0)
    }
}
impl Value {
    /// Build a flat scalar constant array under one cumulative allowance.
    ///
    /// # Errors
    /// Returns unsupported sorts, invalid scalar payloads or admission refusal.
    pub fn array_constant_admitted(
        index: Sort,
        element: Sort,
        default: &Self,
        budget: &mut Budget,
    ) -> Result<Self, IrError> {
        if !scalar(index) || !scalar(element) {
            return Err(IrError::Unsupported(
                "admitted array requires scalar component sorts",
            ));
        }
        charge(budget, 1, 256)?;
        scalar_payload(default)?;
        let default = default.scalar_at_sort_admitted(element, budget)?;
        let compact = matches!((index,element),(Sort::BitVec(i),Sort::BitVec(e)) if i<=128&&e<=128);
        Parts {
            index: ArraySortKey::from_sort(index)
                .ok_or(IrError::Unsupported("array index requires scalar key"))?,
            element: ArraySortKey::from_sort(element)
                .ok_or(IrError::Unsupported("array element requires scalar key"))?,
            default,
            rows: Vec::new(),
            compact,
        }
        .finish(budget)
    }
    /// Validate and copy a flat array at its owning sort.
    ///
    /// # Errors
    /// Returns sort, canonical-value, ambiguous-key or admission refusal.
    pub fn array_at_sort_admitted(&self, sort: Sort, budget: &mut Budget) -> Result<Self, IrError> {
        copy_parts(self, sort, budget)?.finish(budget)
    }
    /// Select at the owning index sort, validating the retained source map first.
    ///
    /// # Errors
    /// Returns invalid source/key or admission refusal.
    pub fn array_select_admitted(&self, key: &Self, budget: &mut Budget) -> Result<Self, IrError> {
        let parts = copy_parts(self, own_sort(self)?, budget)?;
        let (i, e) = parts.sorts();
        scalar_payload(key)?;
        let key = key.scalar_at_sort_admitted(i, budget)?;
        for (stored, value) in &parts.rows {
            charge(budget, 1, 0)?;
            if equal_for_sort(stored, &key, i, budget)? {
                return value.scalar_at_sort_admitted(e, budget);
            }
        }
        parts.default.scalar_at_sort_admitted(e, budget)
    }
    /// Store with semantic last-write behavior and default-entry removal.
    ///
    /// # Errors
    /// Returns invalid source/key/value or cumulative admission refusal.
    pub fn array_store_admitted(
        &self,
        key: &Self,
        value: &Self,
        budget: &mut Budget,
    ) -> Result<Self, IrError> {
        let mut parts = copy_parts(self, own_sort(self)?, budget)?;
        let (i, e) = parts.sorts();
        scalar_payload(key)?;
        let key = key.scalar_at_sort_admitted(i, budget)?;
        scalar_payload(value)?;
        let value = value.scalar_at_sort_admitted(e, budget)?;
        let is_default = equal_for_sort(&value, &parts.default, e, budget)?;
        let mut position = None;
        for (index, (stored, _)) in parts.rows.iter().enumerate() {
            charge(budget, 1, 0)?;
            if equal_for_sort(stored, &key, i, budget)? {
                position = Some(index);
                break;
            }
        }
        charge(budget, parts.rows.len() as u64 + 1, 0)?;
        match (position, is_default) {
            (Some(index), true) => {
                parts.rows.remove(index);
            }
            (Some(index), false) => parts.rows[index].1 = value,
            (None, false) => {
                reserve::<(Value, Value)>(
                    parts
                        .rows
                        .len()
                        .checked_add(1)
                        .and_then(|n| n.checked_mul(2))
                        .ok_or_else(|| resource(Error::AddressSpace))?,
                    budget,
                )?;
                parts.rows.push((key, value));
            }
            (None, true) => {}
        }
        sort_rows(&mut parts.rows, budget)?;
        parts.finish(budget)
    }
    /// Compare flat total maps using the shared native extensional rule.
    ///
    /// # Errors
    /// Returns invalid maps, unsupported sorts or cumulative admission refusal.
    pub fn array_equal_admitted(&self, other: &Self, budget: &mut Budget) -> Result<bool, IrError> {
        let sort = own_sort(self)?;
        let left = self.array_at_sort_admitted(sort, budget)?;
        let right = other.array_at_sort_admitted(sort, budget)?;
        crate::eval::array_equality::equal_with_policy(&left, &right, &mut Bounded(budget))?
            .ok_or(IrError::Unsupported("expected array comparison"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Rational, RealAlgebraic, WideUint};
    #[test]
    fn normalization_key_formatting_is_native_and_pre_admitted() {
        let root =
            RealAlgebraic::new(vec![-2, 0, 1], Rational::integer(1), Rational::integer(2)).unwrap();
        for value in [
            Value::Bool(true),
            Value::Int(-17),
            Value::WideBv(WideUint::ones(257)),
            Value::Real(Rational::new(2, 3)),
            Value::RealAlgebraic(root),
        ] {
            let (key, bound) = display_key(
                &value,
                &mut Budget::new(crate::poly_big::admitted::Limits::default()),
            )
            .unwrap();
            assert_eq!(key, super::super::value_order_key(&value));
            assert!(key.len() as u64 <= bound);
            assert!(matches!(
                display_key(
                    &value,
                    &mut Budget::new(crate::poly_big::admitted::Limits {
                        bytes: 0,
                        ..Default::default()
                    })
                ),
                Err(IrError::AdmissionLimited(Error::Storage))
            ));
        }
        assert!(matches!(
            display_key(
                &Value::Bool(true),
                &mut Budget::new(crate::poly_big::admitted::Limits {
                    work: 0,
                    ..Default::default()
                })
            ),
            Err(IrError::AdmissionLimited(Error::Work))
        ));
    }
    #[test]
    fn normalization_sink_refuses_growth_beyond_reserved_output() {
        let mut sink = KeySink {
            text: String::new(),
            limit: 3,
        };
        assert!(sink.write_str("abc").is_ok());
        assert!(sink.write_str("d").is_err());
        assert_eq!(sink.text, "abc");
    }
}
