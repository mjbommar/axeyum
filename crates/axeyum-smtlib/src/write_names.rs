//! Deterministic export namespaces and source identity receipts.
use super::{FuncId, SortId, TermArena};
use axeyum_ir::SymbolId;

/// Source symbol identity and its name in the exported script.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportSymbol {
    /// Native request-owned identity.
    pub symbol: SymbolId,
    /// Original arena name, which need not be unique across native namespaces.
    pub source_name: String,
    /// Unique script identifier.
    pub exported_name: String,
}
/// Source function identity and its name in the exported script.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportFunction {
    /// Native request-owned identity.
    pub function: FuncId,
    /// Original arena name.
    pub source_name: String,
    /// Unique script identifier.
    pub exported_name: String,
}
/// Source uninterpreted sort identity and its exported name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportSort {
    /// Native request-owned identity.
    pub sort: SortId,
    /// Original arena name.
    pub source_name: String,
    /// Unique script identifier.
    pub exported_name: String,
}
/// Complete script and reachable declaration identities for canonical export.
/// This receipt describes serialization; it is not proof evidence.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanonicalExport {
    /// Complete SMT-LIB script, using ALL rather than an inferred narrow logic.
    pub script: String,
    /// Referenced symbols, in native identity order.
    pub symbols: Vec<ExportSymbol>,
    /// Referenced functions, in native identity order.
    pub functions: Vec<ExportFunction>,
    /// Referenced uninterpreted sorts, in native identity order.
    pub sorts: Vec<ExportSort>,
}
#[derive(Default)]
pub(super) struct Manifest {
    pub(super) symbols: Vec<ExportSymbol>,
    pub(super) functions: Vec<ExportFunction>,
    pub(super) sorts: Vec<ExportSort>,
}
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Policy {
    Source,
    Canonical,
}
impl Policy {
    pub(super) fn symbol(self, arena: &TermArena, id: SymbolId) -> String {
        match self {
            Self::Source => arena.symbol(id).0.to_owned(),
            Self::Canonical => format!("axy.v{}", id.index()),
        }
    }
    pub(super) fn function(self, arena: &TermArena, id: FuncId) -> String {
        match self {
            Self::Source => arena.function(id).0.to_owned(),
            Self::Canonical => format!("axy.f{}", id.index()),
        }
    }
    pub(super) fn sort(self, arena: &TermArena, id: SortId) -> String {
        match self {
            Self::Source => arena.uninterpreted_sort_name(id).to_owned(),
            Self::Canonical => format!("axy.s{}", id.index()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{ExportLimits, parse_script, write_script, write_script_canonical_with_limits};
    use axeyum_ir::{Assignment, FuncValue, Sort, TermNode, Value, eval};

    #[test]
    fn canonical_names_preserve_distinct_native_namespaces_and_function_models() {
        let mut arena = TermArena::new();
        let user = arena.declare("choice", Sort::Bool).unwrap();
        let internal = arena.declare_internal("choice", Sort::Bool).unwrap();
        let u = arena.var(user);
        let i = arena.var(internal);
        let function = arena
            .declare_fun("choice", &[Sort::Bool], Sort::Bool)
            .unwrap();
        let zero = arena
            .declare_internal_fun("choice", &[], Sort::Bool)
            .unwrap();
        let call = arena.apply(function, &[u]).unwrap();
        let zero_call = arena.apply(zero, &[]).unwrap();
        let distinct = arena.xor(u, i).unwrap();
        let same = arena.eq(call, zero_call).unwrap();
        let roots = [distinct, same];
        // Native namespaces admit these identities independently. Source-name
        // rendering alone emits two declarations with the same spelling.
        assert_eq!(
            write_script(&arena, &roots)
                .matches("(declare-const choice Bool)")
                .count(),
            2
        );
        let report =
            write_script_canonical_with_limits(&arena, &roots, ExportLimits::default()).unwrap();
        assert!(report.script.starts_with("(set-logic ALL)\n"));
        assert_eq!(report.symbols.len(), 2);
        assert_eq!(report.functions.len(), 2);
        assert_ne!(
            report.symbols[0].exported_name,
            report.symbols[1].exported_name
        );
        assert_eq!(
            report,
            write_script_canonical_with_limits(&arena, &roots, ExportLimits::default()).unwrap()
        );
        let parsed = parse_script(&report.script).unwrap();
        for bits in 0_u8..16 {
            let mut original = Assignment::new();
            original.set(user, Value::Bool(bits & 1 != 0));
            original.set(internal, Value::Bool(bits & 2 != 0));
            original.set_function(
                function,
                FuncValue::constant(vec![Sort::Bool], Sort::Bool, u128::from(bits & 4 != 0)),
            );
            original.set_function(
                zero,
                FuncValue::constant(vec![], Sort::Bool, u128::from(bits & 8 != 0)),
            );
            let mut round_trip = Assignment::new();
            for entry in &report.symbols {
                let value = if entry.symbol == user {
                    bits & 1 != 0
                } else {
                    bits & 2 != 0
                };
                round_trip.set(
                    parsed.arena.find_symbol(&entry.exported_name).unwrap(),
                    Value::Bool(value),
                );
            }
            for entry in &report.functions {
                let (params, value) = if entry.function == function {
                    (vec![Sort::Bool], bits & 4 != 0)
                } else {
                    (vec![], bits & 8 != 0)
                };
                if let Some(id) = parsed.arena.find_function(&entry.exported_name) {
                    round_trip.set_function(
                        id,
                        FuncValue::constant(params, Sort::Bool, u128::from(value)),
                    );
                } else {
                    assert!(params.is_empty());
                    round_trip.set(
                        parsed.arena.find_symbol(&entry.exported_name).unwrap(),
                        Value::Bool(value),
                    );
                }
            }
            for (&before, &after) in roots.iter().zip(&parsed.assertions) {
                assert_eq!(
                    eval(&arena, before, &original).unwrap(),
                    eval(&parsed.arena, after, &round_trip).unwrap(),
                    "assignment={bits}"
                );
            }
        }
        assert!(matches!(arena.node(u), TermNode::Symbol(_)));
    }

    #[test]
    fn canonical_sort_names_and_unused_declarations_have_exact_receipts() {
        let mut arena = TermArena::new();
        let sort = arena.declare_uninterpreted_sort("carrier with space");
        let symbol = arena
            .declare("raw | name", Sort::Uninterpreted(sort))
            .unwrap();
        let term = arena.var(symbol);
        let root = arena.eq(term, term).unwrap();
        arena.bool_var("unused").unwrap();
        arena
            .declare_fun("unused_function", &[], Sort::Bool)
            .unwrap();
        let report =
            write_script_canonical_with_limits(&arena, &[root], ExportLimits::default()).unwrap();
        assert_eq!(report.symbols.len(), 1);
        assert!(report.functions.is_empty());
        assert_eq!(report.sorts.len(), 1);
        assert_eq!(report.sorts[0].sort, sort);
        assert_eq!(report.sorts[0].source_name, "carrier with space");
        assert!(!report.script.contains("carrier with space"));
        assert!(!report.script.contains("raw | name"));
        let parsed = parse_script(&report.script).unwrap();
        let parsed_symbol = parsed
            .arena
            .find_symbol(&report.symbols[0].exported_name)
            .unwrap();
        let Sort::Uninterpreted(parsed_sort) = parsed.arena.symbol(parsed_symbol).1 else {
            panic!("carrier sort lost");
        };
        assert_eq!(
            parsed.arena.uninterpreted_sort_name(parsed_sort),
            report.sorts[0].exported_name
        );
    }
}
