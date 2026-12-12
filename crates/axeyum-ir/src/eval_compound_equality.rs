//! Equality of compound values follows owning sorts, not payload identities.
use super::{ArraySortKey, IrError, Op, Sort, TermArena, Value, array_equality};
use crate::value::{canonicalize_for_sort, value_matches_sort};

struct Native<'a>(&'a TermArena);
impl array_equality::EqualityPolicy for Native<'_> {
    fn same(&mut self, left: &Value, right: &Value, sort: ArraySortKey) -> Result<bool, IrError> {
        equal(self.0, self.0.array_key_sort(sort), left, right)
    }
    fn prepare(&mut self, _: usize, _: bool) -> Result<(), IrError> {
        Ok(())
    }
    fn visit(&mut self) -> Result<(), IrError> {
        Ok(())
    }
}
fn datatype_fields<'a>(
    arena: &TermArena,
    expected: crate::DatatypeId,
    value: &'a Value,
) -> Result<(crate::ConstructorId, &'a [Value]), IrError> {
    let Value::Datatype {
        datatype,
        constructor,
        fields,
    } = value
    else {
        return Err(IrError::SortsDiffer(Sort::Datatype(expected), value.sort()));
    };
    if *datatype != expected {
        return Err(IrError::SortsDiffer(Sort::Datatype(expected), value.sort()));
    }
    if !arena.datatype_constructors(expected).contains(constructor) {
        return Err(IrError::Unsupported(
            "datatype value constructor differs from owning declaration",
        ));
    }
    let expected = arena.constructor_fields(*constructor).len();
    if fields.len() != expected {
        return Err(IrError::ArityMismatch {
            expected,
            found: fields.len(),
        });
    }
    Ok((*constructor, fields))
}
pub(super) fn equal(
    arena: &TermArena,
    sort: Sort,
    left: &Value,
    right: &Value,
) -> Result<bool, IrError> {
    match sort {
        Sort::Array { .. } => {
            for value in [left, right] {
                if !matches!(value, Value::Array(_) | Value::GenericArray(_))
                    || value.sort() != sort
                {
                    return Err(IrError::SortsDiffer(sort, value.sort()));
                }
            }
            array_equality::equal_with_policy(left, right, &mut Native(arena))?
                .ok_or(IrError::Unsupported("array equality value invariant"))
        }
        Sort::Seq(element) => {
            let (Value::Seq(left), Value::Seq(right)) = (left, right) else {
                return Err(IrError::Unsupported(
                    "sequence equality requires sequence values",
                ));
            };
            if left.len() != right.len() {
                return Ok(false);
            }
            let element = arena.array_key_sort(element);
            for (left, right) in left.iter().zip(right) {
                if !equal(arena, element, left, right)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        Sort::Datatype(datatype) => {
            let (lc, left) = datatype_fields(arena, datatype, left)?;
            let (rc, right) = datatype_fields(arena, datatype, right)?;
            if lc != rc {
                return Ok(false);
            }
            for ((left, right), (_, sort)) in
                left.iter().zip(right).zip(arena.constructor_fields(lc))
            {
                if !equal(arena, *sort, left, right)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        _ => {
            for value in [left, right] {
                if !value_matches_sort(value, sort) {
                    return Err(IrError::SortsDiffer(sort, value.sort()));
                }
            }
            if sort == Sort::Real {
                return super::real_cmp(left, right).map(std::cmp::Ordering::is_eq);
            }
            if matches!(sort, Sort::Float { .. } | Sort::RoundingMode) {
                return Ok(canonicalize_for_sort(sort, left.clone())
                    == canonicalize_for_sort(sort, right.clone()));
            }
            match super::apply(Op::Eq, &[left.clone(), right.clone()])? {
                Value::Bool(value) => Ok(value),
                _ => Err(IrError::Unsupported("scalar equality result invariant")),
            }
        }
    }
}
