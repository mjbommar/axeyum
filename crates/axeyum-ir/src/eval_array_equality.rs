//! Native array equality uses represented points and actual domain coverage.
use super::{ArraySortKey, IrError, Sort, Value};
use crate::value::{ArrayValue, GenericArrayValue};
use std::borrow::Cow;

type Entry<'a> = (Cow<'a, Value>, Cow<'a, Value>);
/// One comparison body; bounded callers supply scalar checks and storage costs.
pub(crate) trait EqualityPolicy {
    fn same(&mut self, left: &Value, right: &Value, sort: ArraySortKey) -> Result<bool, IrError>;
    fn prepare(&mut self, entries: usize, keys: bool) -> Result<(), IrError>;
    fn visit(&mut self) -> Result<(), IrError>;
}
struct Legacy;
impl EqualityPolicy for Legacy {
    fn same(&mut self, left: &Value, right: &Value, _: ArraySortKey) -> Result<bool, IrError> {
        equivalent(left, right)
    }
    fn prepare(&mut self, _: usize, _: bool) -> Result<(), IrError> {
        Ok(())
    }
    fn visit(&mut self) -> Result<(), IrError> {
        Ok(())
    }
}

#[derive(Clone, Copy)]
enum View<'a> {
    Bits(&'a ArrayValue),
    Generic(&'a GenericArrayValue),
}
impl<'a> View<'a> {
    fn new(value: &'a Value) -> Option<Self> {
        match value {
            Value::Array(value) => Some(Self::Bits(value)),
            Value::GenericArray(value) => Some(Self::Generic(value)),
            _ => None,
        }
    }
    fn sorts(self) -> (ArraySortKey, ArraySortKey) {
        match self {
            Self::Bits(value) => (
                ArraySortKey::BitVec(value.index_width()),
                ArraySortKey::BitVec(value.element_width()),
            ),
            Self::Generic(value) => (value.index_sort(), value.element_sort()),
        }
    }
    fn count(self) -> usize {
        match self {
            Self::Bits(value) => value.num_entries(),
            Self::Generic(value) => value.num_entries(),
        }
    }
    fn default(self) -> Cow<'a, Value> {
        match self {
            Self::Bits(value) => Cow::Owned(Value::Bv {
                width: value.element_width(),
                value: value.default_element(),
            }),
            Self::Generic(value) => Cow::Borrowed(value.default_value()),
        }
    }
    fn entries(self) -> Box<dyn Iterator<Item = Entry<'a>> + 'a> {
        match self {
            Self::Bits(value) => Box::new(value.entries().map(move |(index, element)| {
                (
                    Cow::Owned(Value::Bv {
                        width: value.index_width(),
                        value: index,
                    }),
                    Cow::Owned(Value::Bv {
                        width: value.element_width(),
                        value: element,
                    }),
                )
            })),
            Self::Generic(value) => Box::new(
                value
                    .entries()
                    .map(|(index, element)| (Cow::Borrowed(index), Cow::Borrowed(element))),
            ),
        }
    }
    fn at(
        self,
        index: &Value,
        policy: &mut impl EqualityPolicy,
    ) -> Result<Cow<'a, Value>, IrError> {
        match self {
            Self::Bits(value) => {
                let Some((width, key)) = index.as_bv() else {
                    return Err(IrError::SortsDiffer(
                        Sort::BitVec(value.index_width()),
                        index.sort(),
                    ));
                };
                if width != value.index_width() {
                    return Err(IrError::SortsDiffer(
                        Sort::BitVec(value.index_width()),
                        index.sort(),
                    ));
                }
                policy.visit()?;
                Ok(Cow::Owned(Value::Bv {
                    width: value.element_width(),
                    value: value.select(key),
                }))
            }
            Self::Generic(value) => {
                let mut found: Option<&Value> = None;
                for (key, element) in value.entries() {
                    policy.visit()?;
                    if policy.same(key, index, value.index_sort())? {
                        if let Some(previous) = found {
                            if !policy.same(previous, element, value.element_sort())? {
                                return Err(IrError::Unsupported(
                                    "ambiguous semantic array index values",
                                ));
                            }
                        } else {
                            found = Some(element);
                        }
                    }
                }
                Ok(Cow::Borrowed(
                    found.unwrap_or_else(|| value.default_value()),
                ))
            }
        }
    }
}
enum Domain {
    Finite(u128),
    TooLarge,
    Infinite,
    Unknown,
}
fn domain(key: ArraySortKey) -> Domain {
    match key {
        ArraySortKey::Bool => Domain::Finite(2),
        ArraySortKey::RoundingMode => Domain::Finite(5),
        ArraySortKey::BitVec(width) if width < 128 => Domain::Finite(1_u128 << width),
        ArraySortKey::BitVec(_) => Domain::TooLarge,
        ArraySortKey::Float { exp, sig } if exp > 1 && sig > 1 => match exp.checked_add(sig) {
            Some(width) if width < 128 => Domain::Finite((1_u128 << width) - (1_u128 << sig) + 3),
            _ => Domain::TooLarge,
        },
        ArraySortKey::Int | ArraySortKey::Real => Domain::Infinite,
        _ => Domain::Unknown,
    }
}
fn equivalent(left: &Value, right: &Value) -> Result<bool, IrError> {
    if let Some(result) = equal(left, right)? {
        return Ok(result);
    }
    if super::is_real_value(left) || super::is_real_value(right) {
        return super::real_cmp(left, right).map(std::cmp::Ordering::is_eq);
    }
    match (left, right) {
        (Value::Seq(left), Value::Seq(right)) => {
            if left.len() != right.len() {
                return Ok(false);
            }
            for (left, right) in left.iter().zip(right) {
                if !equivalent(left, right)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (
            Value::Datatype {
                datatype: ld,
                constructor: lc,
                fields: left,
            },
            Value::Datatype {
                datatype: rd,
                constructor: rc,
                fields: right,
            },
        ) => {
            if ld != rd || lc != rc || left.len() != right.len() {
                return Ok(false);
            }
            for (left, right) in left.iter().zip(right) {
                if !equivalent(left, right)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        _ => Ok(left == right),
    }
}
/// Returns None only when neither value is an array.
pub(super) fn equal(left: &Value, right: &Value) -> Result<Option<bool>, IrError> {
    equal_with_policy(left, right, &mut Legacy)
}
pub(crate) fn equal_with_policy(
    left: &Value,
    right: &Value,
    policy: &mut impl EqualityPolicy,
) -> Result<Option<bool>, IrError> {
    let (left_view, right_view) = match (View::new(left), View::new(right)) {
        (Some(left), Some(right)) => (left, right),
        (None, None) => return Ok(None),
        _ => return Err(IrError::SortsDiffer(left.sort(), right.sort())),
    };
    if left_view.sorts() != right_view.sorts() {
        return Err(IrError::SortsDiffer(left.sort(), right.sort()));
    }
    let (index_sort, element_sort) = left_view.sorts();
    let same_default = policy.same(&left_view.default(), &right_view.default(), element_sort)?;
    let carrier = domain(left_view.sorts().0);
    if !same_default && matches!(carrier, Domain::Infinite | Domain::TooLarge) {
        return Ok(Some(false));
    }
    let count =
        left_view
            .count()
            .checked_add(right_view.count())
            .ok_or(IrError::AdmissionLimited(
                crate::poly_big::admitted::Error::AddressSpace,
            ))?;
    policy.prepare(count, !same_default)?;
    let mut keys: Vec<Cow<'_, Value>> = Vec::new();
    for (key, _) in left_view.entries().chain(right_view.entries()) {
        policy.visit()?;
        let left_value = left_view.at(&key, policy)?;
        let right_value = right_view.at(&key, policy)?;
        if !policy.same(left_value.as_ref(), right_value.as_ref(), element_sort)? {
            return Ok(Some(false));
        }
        if !same_default {
            let mut known = false;
            for previous in &keys {
                if policy.same(previous, &key, index_sort)? {
                    known = true;
                    break;
                }
            }
            if !known {
                keys.push(key);
            }
        }
    }
    if same_default {
        return Ok(Some(true));
    }
    match carrier {
        Domain::Finite(count) => Ok(Some(keys.len() as u128 == count)),
        // SMT carriers are nonempty: unequal constants already have a witness.
        Domain::Unknown if keys.is_empty() => Ok(Some(false)),
        Domain::Unknown => Err(IrError::Unsupported(
            "array equality requires index domain cardinality",
        )),
        Domain::Infinite | Domain::TooLarge => unreachable!("different defaults decided above"),
    }
}
/// The result sort owns FP/RMode metadata and wide indices cannot use u128 keys.
pub(super) fn constant(sort: Sort, index: ArraySortKey, default: &Value) -> Result<Value, IrError> {
    let Sort::Array {
        index: owning_index,
        element,
    } = sort
    else {
        return Err(IrError::Unsupported(
            "constant array requires owning array sort",
        ));
    };
    if index != owning_index {
        return Err(IrError::Unsupported("constant array index sort mismatch"));
    }
    let element_sort = element
        .to_sort()
        .ok_or(IrError::Unsupported("evaluation of nested constant arrays"))?;
    if !crate::value::value_matches_sort(default, element_sort) {
        return Err(IrError::SortsDiffer(element_sort, default.sort()));
    }
    if let (
        ArraySortKey::BitVec(index_width),
        ArraySortKey::BitVec(element_width),
        Value::Bv { value, .. },
    ) = (index, element, default)
        && index_width <= 128
        && element_width <= 128
    {
        return Ok(Value::Array(ArrayValue::constant(
            index_width,
            element_width,
            *value,
        )));
    }
    Ok(Value::GenericArray(GenericArrayValue::constant(
        index,
        element,
        default.clone(),
    )))
}
