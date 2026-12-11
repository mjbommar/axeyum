//! Admitted native permutation groups with complete source-bound receipt replay.
use axeyum_cas::{
    Permutation,
    permgroup::{
        AbelianCertificate, AbelianCheckError, CayleyCheckError, CayleyTableCertificate,
        CenterBuildError, CenterCertificate, CenterCheckError, ConjugacyClassCertificate,
        ConjugacyError, CosetCertificate, CosetCheckError, DerivedError,
        DerivedSubgroupCertificate, GroupBudget, GroupBuildError, GroupCheckError, GroupLimit,
        GroupLimits, GroupTableBuildError, MembershipCertificate, MembershipCheckError,
        NormalClosureCertificate, NormalClosureError, NormalityCertificate, NormalityError,
        OrbitCertificate, OrbitCheckError, OrbitStabilizerCertificate, OrderCertificate,
        PermutationGroup, QuotientOrderCertificate, SylowBuildError, SylowCertificate,
        SylowCheckError, SylowCountCertificate, SylowCountError, abelian_admitted,
    },
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

#[path = "cas_group_invariants.rs"]
mod invariant_wire;
#[path = "cas_group_iso.rs"]
mod iso_wire;
#[path = "cas_group_matrix.rs"]
mod matrix_wire;
pub(super) use matrix_wire::Request as MatrixRequest;
pub(super) fn run_matrix(request: MatrixRequest) -> Value {
    matrix_wire::run(request)
}
use invariant_wire::{DistinguishWire, InvariantsWire, distinguish_error, invariants_error};
use iso_wire::{
    ExhaustionWire, IsoWire, PresentationWire, iso_error, presentation_error, search_error,
};

const CERTIFICATE_SCHEMA: &str = "axeyum.permutation_group.v1";
type Reply<T> = Result<T, Value>;
fn invalid(detail: &str) -> Value {
    json!({"status":"invalid","detail":detail})
}
fn limited(reason: &str) -> Value {
    json!({"status":"unknown","reason":reason})
}
fn rejected(detail: impl std::fmt::Debug) -> Value {
    json!({"status":"rejected","detail":format!("{detail:?}")})
}
fn native_limit(limit: GroupLimit) -> Value {
    limited(match limit {
        GroupLimit::Degree => "group_degree_budget",
        GroupLimit::Work => "group_work_budget",
        GroupLimit::Images => "group_image_budget",
        GroupLimit::WordCodes => "group_word_budget",
        GroupLimit::Nodes => "group_node_budget",
        GroupLimit::AddressSpace => "group_address_space_limit",
    })
}
fn build_error(error: GroupBuildError) -> Value {
    match error {
        GroupBuildError::Limit(l) => native_limit(l),
        GroupBuildError::OrderOverflow => limited("group_order_overflow"),
        other => invalid(&format!("{other:?}")),
    }
}
fn order_check(result: Result<(), GroupCheckError>) -> Reply<()> {
    result.map_err(|e| match e {
        GroupCheckError::Limit(l) => native_limit(l),
        GroupCheckError::Invalid(f) => rejected(f),
    })
}
fn member_check(result: Result<(), MembershipCheckError>) -> Reply<()> {
    result.map_err(|e| match e {
        MembershipCheckError::Limit(l) => native_limit(l),
        MembershipCheckError::Invalid(f) => rejected(f),
    })
}
fn orbit_check(result: Result<(), OrbitCheckError>) -> Reply<()> {
    result.map_err(|e| match e {
        OrbitCheckError::Limit(l) => native_limit(l),
        OrbitCheckError::Invalid(f) => rejected(f),
    })
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
struct Limits {
    max_degree: u32,
    max_elements: u32,
    max_work: String,
    max_images: String,
    max_word_codes: String,
    max_nodes: String,
    max_wire_items: u32,
    max_wire_bytes: u32,
}
impl Default for Limits {
    fn default() -> Self {
        let native = GroupLimits::default();
        Self {
            max_degree: native.max_degree as u32,
            max_elements: 10_000,
            max_work: native.max_work.to_string(),
            max_images: native.max_images.to_string(),
            max_word_codes: native.max_word_codes.to_string(),
            max_nodes: native.max_nodes.to_string(),
            max_wire_items: 500_000,
            max_wire_bytes: 4_194_304,
        }
    }
}
impl Limits {
    fn native(&self) -> Reply<GroupLimits> {
        fn count(value: &str) -> Reply<u64> {
            if value.is_empty() || value.len() > 20 || !value.bytes().all(|b| b.is_ascii_digit()) {
                return Err(invalid("group counters must be u64 decimal strings"));
            }
            value
                .parse()
                .map_err(|_| invalid("group counter exceeds u64"))
        }
        Ok(GroupLimits {
            max_degree: u64::from(self.max_degree),
            max_work: count(&self.max_work)?,
            max_images: count(&self.max_images)?,
            max_word_codes: count(&self.max_word_codes)?,
            max_nodes: count(&self.max_nodes)?,
        })
    }
}
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Request {
    #[serde(default)]
    limits: Limits,
    operation: Operation,
}
#[derive(Debug, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
enum Operation {
    Capabilities {},
    Isomorphism {
        degree: u32,
        generators: Vec<Vec<u32>>,
        other_degree: u32,
        other_generators: Vec<Vec<u32>>,
    },
    Presentation {
        degree: u32,
        generators: Vec<Vec<u32>>,
        max_cosets: u32,
    },
    Invariants {
        degree: u32,
        generators: Vec<Vec<u32>>,
    },
    Distinguish {
        degree: u32,
        generators: Vec<Vec<u32>>,
        other_degree: u32,
        other_generators: Vec<Vec<u32>>,
    },
    Abelianness {
        degree: u32,
        generators: Vec<Vec<u32>>,
    },
    ConjugacyClasses {
        degree: u32,
        generators: Vec<Vec<u32>>,
    },
    DerivedSubgroup {
        degree: u32,
        generators: Vec<Vec<u32>>,
    },
    Center {
        degree: u32,
        generators: Vec<Vec<u32>>,
    },
    CayleyTable {
        degree: u32,
        generators: Vec<Vec<u32>>,
    },
    SylowSubgroup {
        degree: u32,
        generators: Vec<Vec<u32>>,
        prime: String,
    },
    SylowCount {
        degree: u32,
        generators: Vec<Vec<u32>>,
        subgroup_generators: Vec<Vec<u32>>,
        prime: String,
    },
    NormalClosure {
        degree: u32,
        generators: Vec<Vec<u32>>,
        subgroup_generators: Vec<Vec<u32>>,
    },
    Normality {
        degree: u32,
        generators: Vec<Vec<u32>>,
        subgroup_generators: Vec<Vec<u32>>,
    },
    QuotientOrder {
        degree: u32,
        generators: Vec<Vec<u32>>,
        subgroup_generators: Vec<Vec<u32>>,
    },
    Cosets {
        degree: u32,
        generators: Vec<Vec<u32>>,
        subgroup_generators: Vec<Vec<u32>>,
    },
    Order {
        degree: u32,
        generators: Vec<Vec<u32>>,
    },
    Membership {
        degree: u32,
        generators: Vec<Vec<u32>>,
        subject: Vec<u32>,
    },
    Orbit {
        degree: u32,
        generators: Vec<Vec<u32>>,
        point: u32,
    },
    Stabilizer {
        degree: u32,
        generators: Vec<Vec<u32>>,
        point: u32,
    },
    Check {
        certificate: Box<Certificate>,
    },
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Certificate {
    schema: String,
    claim: Claim,
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(
    tag = "kind",
    content = "data",
    rename_all = "snake_case",
    deny_unknown_fields
)]
enum Claim {
    Isomorphism(Box<IsoWire>),
    NonIsomorphismInvariants(Box<DistinguishWire>),
    NonIsomorphismSearch(Box<ExhaustionWire>),
    Presentation(Box<PresentationWire>),
    Invariants(Box<InvariantsWire>),
    Distinguish(Box<DistinguishWire>),
    Abelianness(AbelianWire),
    ConjugacyClasses(ConjugacyWire),
    DerivedSubgroup(DerivedSubgroupWire),
    Center(CenterWire),
    CayleyTable(CayleyWire),
    Cosets(CosetWire),
    SylowSubgroup(SylowWire),
    SylowCount(SylowCountWire),
    NormalClosure(NormalClosureWire),
    Normality(NormalityWire),
    QuotientOrder(QuotientWire),
    Order(OrderWire),
    Membership(MemberWire),
    Orbit(OrbitWire),
    OrbitStabilizer(StabilizerWire),
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Transversal {
    point: u32,
    word: Vec<u32>,
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct OrderWire {
    degree: u32,
    original_generators: Vec<Vec<u32>>,
    base: Vec<u32>,
    strong_generators: Vec<Vec<u32>>,
    strong_generator_words: Vec<Vec<String>>,
    transversals: Vec<Vec<Transversal>>,
    claimed_order: String,
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct MemberWire {
    group: OrderWire,
    subject: Vec<u32>,
    result: MemberResult,
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum MemberResult {
    Member {
        factorization: Vec<u32>,
    },
    NonMember {
        level: u32,
        prefix_factorization: Vec<u32>,
        residual_point: Option<u32>,
    },
    DegreeMismatch {
        subject_degree: u32,
        group_degree: u32,
    },
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ConjugacyWire {
    group_order: OrderWire,
    classes: Vec<Vec<Vec<u32>>>,
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct DerivedSubgroupWire {
    group_order: OrderWire,
    derived_order: OrderWire,
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct CenterWire {
    group_order: OrderWire,
    center_order: OrderWire,
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct CayleyWire {
    group_order: OrderWire,
    elements: Vec<Vec<u32>>,
    table: Vec<Vec<u32>>,
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct SylowWire {
    group_order: OrderWire,
    sylow_order: OrderWire,
    prime: String,
    exponent: u32,
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct SylowCountWire {
    group_order: OrderWire,
    sylow_order: OrderWire,
    prime: String,
    n_p: String,
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct NormalClosureWire {
    group_order: OrderWire,
    subgroup_order: OrderWire,
    closure_order: OrderWire,
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct NormalityWire {
    group_order: OrderWire,
    subgroup_order: OrderWire,
    result: NormalityResult,
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum NormalityResult {
    Normal,
    NotNormal {
        conjugating_element: Vec<u32>,
        subgroup_element: Vec<u32>,
    },
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct QuotientWire {
    normality: NormalityWire,
    quotient_order: String,
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct CosetWire {
    group_order: OrderWire,
    subgroup_order: OrderWire,
    representatives: Vec<Vec<u32>>,
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct AbelianWire {
    degree: u32,
    original_generators: Vec<Vec<u32>>,
    result: AbelianResult,
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum AbelianResult {
    Abelian,
    NonAbelian { i: u32, j: u32 },
}
impl AbelianResult {
    fn native(&self) -> AbelianCertificate {
        match *self {
            Self::Abelian => AbelianCertificate::Abelian,
            Self::NonAbelian { i, j } => AbelianCertificate::NonAbelian {
                i: i as usize,
                j: j as usize,
            },
        }
    }
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct OrbitWire {
    degree: u32,
    original_generators: Vec<Vec<u32>>,
    point: u32,
    orbit: Vec<u32>,
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct StabilizerWire {
    point: u32,
    orbit: Vec<u32>,
    group_order: OrderWire,
    stabilizer_order: OrderWire,
}

#[derive(Default)]
struct WireUsage {
    items: u64,
    bytes: u64,
}
struct WireBudget<'a> {
    limits: &'a Limits,
    usage: WireUsage,
}
fn wire_addressable(items: u64) -> bool {
    items
        <= isize::MAX as u64
            / (2 * size_of::<Value>()
                .max(size_of::<String>())
                .max(size_of::<Transversal>()) as u64)
}
impl WireBudget<'_> {
    fn charge(&mut self, items: u64, bytes: u64) -> Reply<()> {
        let next_items = self
            .usage
            .items
            .checked_add(items)
            .ok_or_else(|| limited("group_wire_item_budget"))?;
        let next_bytes = self
            .usage
            .bytes
            .checked_add(bytes)
            .ok_or_else(|| limited("group_wire_byte_budget"))?;
        if next_items > u64::from(self.limits.max_wire_items) {
            return Err(limited("group_wire_item_budget"));
        }
        if next_bytes > u64::from(self.limits.max_wire_bytes) {
            return Err(limited("group_wire_byte_budget"));
        }
        if !wire_addressable(next_items) {
            return Err(limited("group_wire_address_space_limit"));
        }
        self.usage = WireUsage {
            items: next_items,
            bytes: next_bytes,
        };
        Ok(())
    }
    fn object(&mut self) -> Reply<()> {
        self.charge(1, 512)
    }
    fn list(&mut self, len: usize) -> Reply<()> {
        self.charge(
            len as u64 + 1,
            (len as u64).saturating_mul(4).saturating_add(4),
        )
    }
    fn indices(&mut self, len: usize) -> Reply<()> {
        self.charge(
            len as u64 + 1,
            (len as u64).saturating_mul(12).saturating_add(4),
        )
    }
    fn words(&mut self, len: usize) -> Reply<()> {
        self.charge(
            len as u64 + 1,
            (len as u64).saturating_mul(24).saturating_add(4),
        )
    }
    fn degree(&self, n: usize) -> Reply<()> {
        if n > self.limits.max_degree as usize {
            return Err(limited("group_degree_budget"));
        }
        Ok(())
    }
    fn native_permutation(&mut self, images: &[u32]) -> Reply<Permutation> {
        self.degree(images.len())?;
        self.indices(images.len())?;
        Permutation::from_images(images.iter().map(|&i| i as usize).collect())
            .ok_or_else(|| invalid("permutation images must be a bijection"))
    }
    fn native_permutations(&mut self, images: &[Vec<u32>]) -> Reply<Vec<Permutation>> {
        self.list(images.len())?;
        images.iter().map(|p| self.native_permutation(p)).collect()
    }
    fn permutation(&mut self, p: &Permutation) -> Reply<Vec<u32>> {
        self.indices(p.len())?;
        (0..p.len())
            .map(|i| {
                index(
                    p.apply(i)
                        .ok_or_else(|| invalid("native permutation image missing"))?,
                )
            })
            .collect()
    }
    fn permutations(&mut self, perms: &[Permutation]) -> Reply<Vec<Vec<u32>>> {
        self.list(perms.len())?;
        perms.iter().map(|p| self.permutation(p)).collect()
    }
    fn output_indices(&mut self, points: &[usize]) -> Reply<Vec<u32>> {
        self.indices(points.len())?;
        points.iter().map(|&i| index(i)).collect()
    }
    fn input_indices(&mut self, points: &[u32]) -> Reply<Vec<usize>> {
        self.indices(points.len())?;
        Ok(points.iter().map(|&i| i as usize).collect())
    }
    fn output_set(&mut self, points: &BTreeSet<usize>) -> Reply<Vec<u32>> {
        self.indices(points.len())?;
        points.iter().map(|&i| index(i)).collect()
    }
    fn input_set(&mut self, points: &[u32]) -> Reply<BTreeSet<usize>> {
        self.indices(points.len())?;
        let set: BTreeSet<_> = points.iter().map(|&i| i as usize).collect();
        if set.len() != points.len() {
            return Err(invalid("orbit points must be distinct"));
        }
        Ok(set)
    }
    fn order(&mut self, c: &OrderCertificate) -> Reply<OrderWire> {
        self.object()?;
        let original_generators = self.permutations(&c.original_generators)?;
        let base = self.output_indices(&c.base)?;
        let strong_generators = self.permutations(&c.strong_generators)?;
        self.list(c.strong_generator_words.len())?;
        let strong_generator_words = c
            .strong_generator_words
            .iter()
            .map(|w| {
                self.words(w.len())?;
                Ok(w.iter().map(ToString::to_string).collect())
            })
            .collect::<Reply<_>>()?;
        self.list(c.transversals.len())?;
        let transversals = c
            .transversals
            .iter()
            .map(|t| {
                self.list(t.len())?;
                t.iter()
                    .map(|(&point, word)| {
                        self.object()?;
                        Ok(Transversal {
                            point: index(point)?,
                            word: self.output_indices(word)?,
                        })
                    })
                    .collect::<Reply<_>>()
            })
            .collect::<Reply<_>>()?;
        Ok(OrderWire {
            degree: index(c.degree)?,
            original_generators,
            base,
            strong_generators,
            strong_generator_words,
            transversals,
            claimed_order: c.claimed_order.to_string(),
        })
    }
    fn native_order(&mut self, c: &OrderWire) -> Reply<OrderCertificate> {
        self.degree(c.degree as usize)?;
        self.object()?;
        let original_generators = self.native_permutations(&c.original_generators)?;
        let base = self.input_indices(&c.base)?;
        let strong_generators = self.native_permutations(&c.strong_generators)?;
        self.list(c.strong_generator_words.len())?;
        let strong_generator_words = c
            .strong_generator_words
            .iter()
            .map(|w| {
                self.words(w.len())?;
                w.iter().map(|s| signed_code(s)).collect::<Reply<_>>()
            })
            .collect::<Reply<_>>()?;
        self.list(c.transversals.len())?;
        let transversals = c
            .transversals
            .iter()
            .map(|t| {
                self.list(t.len())?;
                let mut map = BTreeMap::new();
                for entry in t {
                    self.object()?;
                    let word = self.input_indices(&entry.word)?;
                    if map.insert(entry.point as usize, word).is_some() {
                        return Err(invalid("transversal points must be distinct"));
                    }
                }
                Ok(map)
            })
            .collect::<Reply<_>>()?;
        let claimed_order = order_value(&c.claimed_order)?;
        Ok(OrderCertificate {
            degree: c.degree as usize,
            original_generators,
            base,
            strong_generators,
            strong_generator_words,
            transversals,
            claimed_order,
        })
    }
    fn orbit(&mut self, c: &OrbitCertificate) -> Reply<OrbitWire> {
        self.object()?;
        Ok(OrbitWire {
            degree: index(c.degree)?,
            point: index(c.point)?,
            original_generators: self.permutations(&c.original_generators)?,
            orbit: self.output_set(&c.orbit)?,
        })
    }
    fn native_orbit(&mut self, c: &OrbitWire) -> Reply<OrbitCertificate> {
        self.degree(c.degree as usize)?;
        self.object()?;
        Ok(OrbitCertificate {
            degree: c.degree as usize,
            point: c.point as usize,
            original_generators: self.native_permutations(&c.original_generators)?,
            orbit: self.input_set(&c.orbit)?,
        })
    }
    fn stabilizer(&mut self, c: &OrbitStabilizerCertificate) -> Reply<StabilizerWire> {
        self.object()?;
        Ok(StabilizerWire {
            point: index(c.point)?,
            orbit: self.output_set(&c.orbit)?,
            group_order: self.order(&c.group_order)?,
            stabilizer_order: self.order(&c.stabilizer_order)?,
        })
    }
    fn native_stabilizer(&mut self, c: &StabilizerWire) -> Reply<OrbitStabilizerCertificate> {
        self.object()?;
        Ok(OrbitStabilizerCertificate {
            point: c.point as usize,
            orbit: self.input_set(&c.orbit)?,
            group_order: self.native_order(&c.group_order)?,
            stabilizer_order: self.native_order(&c.stabilizer_order)?,
        })
    }
}
fn conjugacy_error(error: ConjugacyError) -> Value {
    match error {
        ConjugacyError::Limit(limit) => native_limit(limit),
        ConjugacyError::ElementLimit => limited("group_element_budget"),
        ConjugacyError::DegreeMismatch => rejected("conjugacy action dimensions differ"),
        ConjugacyError::Invalid(failure) => rejected(failure),
        ConjugacyError::EnumerationMismatch => limited("native_group_enumeration_mismatch"),
    }
}
fn sylow_check_error(error: SylowCheckError) -> Value {
    match error {
        SylowCheckError::Limit(limit) => native_limit(limit),
        SylowCheckError::ElementLimit => limited("group_element_budget"),
        SylowCheckError::InvalidPrime => invalid("Sylow base must be prime"),
        SylowCheckError::Invalid(failure) => rejected(failure),
    }
}
fn sylow_build_error(error: SylowBuildError) -> Value {
    match error {
        SylowBuildError::Limit(limit) => native_limit(limit),
        SylowBuildError::Check(error) => sylow_check_error(error),
        SylowBuildError::Source(error) => build_error(error),
        SylowBuildError::EnumerationMismatch => limited("native_group_enumeration_mismatch"),
        SylowBuildError::ConstructionFailed => limited("native_sylow_construction_declined"),
    }
}
fn sylow_count_error(error: SylowCountError) -> Value {
    match error {
        SylowCountError::Limit(limit) => native_limit(limit),
        SylowCountError::ElementLimit => limited("group_element_budget"),
        SylowCountError::Premise(error) => sylow_check_error(error),
        SylowCountError::Invalid(failure) => rejected(failure),
        SylowCountError::EnumerationMismatch => limited("native_group_enumeration_mismatch"),
    }
}
fn normal_closure_error(error: NormalClosureError) -> Value {
    match error {
        NormalClosureError::Limit(limit) => native_limit(limit),
        NormalClosureError::ElementLimit => limited("group_element_budget"),
        NormalClosureError::DegreeMismatch => rejected("normal closure action dimensions differ"),
        NormalClosureError::SubgroupNotContainedInGroup => {
            rejected("source subgroup is not contained in ambient group")
        }
        NormalClosureError::Source(source) => build_error(source),
        NormalClosureError::Invalid(failure) => rejected(failure),
        NormalClosureError::EnumerationMismatch => limited("native_group_enumeration_mismatch"),
    }
}
fn normality_error(error: NormalityError) -> Value {
    match error {
        NormalityError::Limit(limit) => native_limit(limit),
        NormalityError::ElementLimit => limited("group_element_budget"),
        NormalityError::DegreeMismatch => rejected("normality action dimensions differ"),
        NormalityError::Invalid(failure) => rejected(failure),
        NormalityError::EnumerationMismatch => limited("native_group_enumeration_mismatch"),
        NormalityError::NotNormal => invalid("quotient order requires a normal subgroup"),
        NormalityError::Quotient(failure) => rejected(failure),
    }
}
fn derived_error(error: DerivedError) -> Value {
    match error {
        DerivedError::Limit(limit) => native_limit(limit),
        DerivedError::ElementLimit => limited("group_element_budget"),
        DerivedError::DegreeMismatch => rejected("derived subgroup action dimensions differ"),
        DerivedError::Source(source) => build_error(source),
        DerivedError::Invalid(failure) => rejected(failure),
        DerivedError::EnumerationMismatch => limited("native_group_enumeration_mismatch"),
    }
}
fn center_build_error(error: CenterBuildError) -> Value {
    match error {
        CenterBuildError::Limit(limit) => native_limit(limit),
        CenterBuildError::ElementLimit => limited("group_element_budget"),
        CenterBuildError::Source(source) => build_error(source),
        CenterBuildError::EnumerationMismatch => limited("native_group_enumeration_mismatch"),
    }
}
fn table_build_error(error: GroupTableBuildError) -> Value {
    match error {
        GroupTableBuildError::Limit(l) => native_limit(l),
        GroupTableBuildError::ElementLimit => limited("group_element_budget"),
        GroupTableBuildError::EnumerationMismatch => limited("native_group_enumeration_mismatch"),
        other => invalid(&format!("{other:?}")),
    }
}
fn require_square_rows(rows: &[Vec<u32>], n: usize) -> Reply<()> {
    if rows.len() != n || rows.iter().any(|row| row.len() != n) {
        return Err(rejected("table shape does not match element count"));
    }
    Ok(())
}
impl WireBudget<'_> {
    fn elements(&self, n: usize) -> Reply<()> {
        if n > self.limits.max_elements as usize {
            return Err(limited("group_element_budget"));
        }
        Ok(())
    }
    fn class_volume<T>(&self, classes: &[Vec<T>]) -> Reply<()> {
        self.elements(classes.len())?;
        let total = classes.iter().try_fold(0usize, |n, class| {
            n.checked_add(class.len())
                .ok_or_else(|| limited("group_element_budget"))
        })?;
        self.elements(total)
    }
    fn conjugacy(&mut self, c: &ConjugacyClassCertificate) -> Reply<ConjugacyWire> {
        self.class_volume(&c.classes)?;
        self.object()?;
        let group_order = self.order(&c.group_order)?;
        self.list(c.classes.len())?;
        let classes = c
            .classes
            .iter()
            .map(|class| self.permutations(class))
            .collect::<Reply<_>>()?;
        Ok(ConjugacyWire {
            group_order,
            classes,
        })
    }
    fn native_conjugacy(&mut self, c: &ConjugacyWire) -> Reply<ConjugacyClassCertificate> {
        self.class_volume(&c.classes)?;
        self.object()?;
        let group_order = self.native_order(&c.group_order)?;
        self.list(c.classes.len())?;
        let classes = c
            .classes
            .iter()
            .map(|class| self.native_permutations(class))
            .collect::<Reply<_>>()?;
        Ok(ConjugacyClassCertificate {
            group_order,
            classes,
        })
    }
    fn derived_subgroup(&mut self, c: &DerivedSubgroupCertificate) -> Reply<DerivedSubgroupWire> {
        self.object()?;
        Ok(DerivedSubgroupWire {
            group_order: self.order(&c.group_order)?,
            derived_order: self.order(&c.derived_order)?,
        })
    }
    fn native_derived_subgroup(
        &mut self,
        c: &DerivedSubgroupWire,
    ) -> Reply<DerivedSubgroupCertificate> {
        self.object()?;
        Ok(DerivedSubgroupCertificate {
            group_order: self.native_order(&c.group_order)?,
            derived_order: self.native_order(&c.derived_order)?,
        })
    }
    fn center(&mut self, c: &CenterCertificate) -> Reply<CenterWire> {
        self.object()?;
        Ok(CenterWire {
            group_order: self.order(&c.group_order)?,
            center_order: self.order(&c.center_order)?,
        })
    }
    fn native_center(&mut self, c: &CenterWire) -> Reply<CenterCertificate> {
        self.object()?;
        Ok(CenterCertificate {
            group_order: self.native_order(&c.group_order)?,
            center_order: self.native_order(&c.center_order)?,
        })
    }
    fn cayley(&mut self, c: &CayleyTableCertificate) -> Reply<CayleyWire> {
        self.elements(c.elements.len())?;
        self.object()?;
        let group_order = self.order(&c.group_order)?;
        let elements = self.permutations(&c.elements)?;
        self.list(c.table.len())?;
        let table = c
            .table
            .iter()
            .map(|row| self.output_indices(row))
            .collect::<Reply<_>>()?;
        Ok(CayleyWire {
            group_order,
            elements,
            table,
        })
    }
    fn native_cayley(&mut self, c: &CayleyWire) -> Reply<CayleyTableCertificate> {
        self.elements(c.elements.len())?;
        self.object()?;
        self.list(c.table.len())?;
        require_square_rows(&c.table, c.elements.len())?;
        let group_order = self.native_order(&c.group_order)?;
        let elements = self.native_permutations(&c.elements)?;
        let table = c
            .table
            .iter()
            .map(|row| self.input_indices(row))
            .collect::<Reply<_>>()?;
        Ok(CayleyTableCertificate {
            group_order,
            elements,
            table,
        })
    }
    fn sylow(&mut self, c: &SylowCertificate) -> Reply<SylowWire> {
        self.object()?;
        self.charge(2, 56)?;
        Ok(SylowWire {
            group_order: self.order(&c.group_order)?,
            sylow_order: self.order(&c.sylow_order)?,
            prime: c.prime.to_string(),
            exponent: c.exponent,
        })
    }
    fn native_sylow(&mut self, c: &SylowWire) -> Reply<SylowCertificate> {
        self.object()?;
        self.charge(2, 56)?;
        Ok(SylowCertificate {
            group_order: self.native_order(&c.group_order)?,
            sylow_order: self.native_order(&c.sylow_order)?,
            prime: prime_value(&c.prime)?,
            exponent: c.exponent,
        })
    }
    fn sylow_count(&mut self, c: &SylowCountCertificate) -> Reply<SylowCountWire> {
        self.object()?;
        self.charge(2, 80)?;
        Ok(SylowCountWire {
            group_order: self.order(&c.group_order)?,
            sylow_order: self.order(&c.sylow_order)?,
            prime: c.prime.to_string(),
            n_p: c.n_p.to_string(),
        })
    }
    fn native_sylow_count(&mut self, c: &SylowCountWire) -> Reply<SylowCountCertificate> {
        self.object()?;
        self.charge(2, 80)?;
        Ok(SylowCountCertificate {
            group_order: self.native_order(&c.group_order)?,
            sylow_order: self.native_order(&c.sylow_order)?,
            prime: prime_value(&c.prime)?,
            n_p: order_value(&c.n_p)?,
        })
    }
    fn normal_closure(&mut self, c: &NormalClosureCertificate) -> Reply<NormalClosureWire> {
        self.object()?;
        Ok(NormalClosureWire {
            group_order: self.order(&c.group_order)?,
            subgroup_order: self.order(&c.subgroup_order)?,
            closure_order: self.order(&c.closure_order)?,
        })
    }
    fn native_normal_closure(&mut self, c: &NormalClosureWire) -> Reply<NormalClosureCertificate> {
        self.object()?;
        Ok(NormalClosureCertificate {
            group_order: self.native_order(&c.group_order)?,
            subgroup_order: self.native_order(&c.subgroup_order)?,
            closure_order: self.native_order(&c.closure_order)?,
        })
    }
    fn normality(&mut self, c: &NormalityCertificate) -> Reply<NormalityWire> {
        self.object()?;
        let (g, h) = match c {
            NormalityCertificate::Normal {
                group_order,
                subgroup_order,
            }
            | NormalityCertificate::NotNormal {
                group_order,
                subgroup_order,
                ..
            } => (group_order, subgroup_order),
        };
        let group_order = self.order(g)?;
        let subgroup_order = self.order(h)?;
        self.object()?;
        let result = match c {
            NormalityCertificate::Normal { .. } => NormalityResult::Normal,
            NormalityCertificate::NotNormal {
                conjugating_element,
                subgroup_element,
                ..
            } => NormalityResult::NotNormal {
                conjugating_element: self.permutation(conjugating_element)?,
                subgroup_element: self.permutation(subgroup_element)?,
            },
        };
        Ok(NormalityWire {
            group_order,
            subgroup_order,
            result,
        })
    }
    fn native_normality(&mut self, c: &NormalityWire) -> Reply<NormalityCertificate> {
        self.object()?;
        let group_order = self.native_order(&c.group_order)?;
        let subgroup_order = self.native_order(&c.subgroup_order)?;
        self.object()?;
        Ok(match &c.result {
            NormalityResult::Normal => NormalityCertificate::Normal {
                group_order,
                subgroup_order,
            },
            NormalityResult::NotNormal {
                conjugating_element,
                subgroup_element,
            } => NormalityCertificate::NotNormal {
                group_order,
                subgroup_order,
                conjugating_element: self.native_permutation(conjugating_element)?,
                subgroup_element: self.native_permutation(subgroup_element)?,
            },
        })
    }
    fn quotient(&mut self, c: &QuotientOrderCertificate) -> Reply<QuotientWire> {
        self.object()?;
        let normality = self.normality(&c.normality)?;
        self.charge(1, 40)?;
        Ok(QuotientWire {
            normality,
            quotient_order: c.quotient_order.to_string(),
        })
    }
    fn native_quotient(&mut self, c: &QuotientWire) -> Reply<QuotientOrderCertificate> {
        self.object()?;
        let normality = self.native_normality(&c.normality)?;
        self.charge(1, 40)?;
        Ok(QuotientOrderCertificate {
            normality,
            quotient_order: order_value(&c.quotient_order)?,
        })
    }
    fn cosets(&mut self, c: &CosetCertificate) -> Reply<CosetWire> {
        self.elements(c.representatives.len())?;
        self.object()?;
        Ok(CosetWire {
            group_order: self.order(&c.group_order)?,
            subgroup_order: self.order(&c.subgroup_order)?,
            representatives: self.permutations(&c.representatives)?,
        })
    }
    fn native_cosets(&mut self, c: &CosetWire) -> Reply<CosetCertificate> {
        self.elements(c.representatives.len())?;
        self.object()?;
        Ok(CosetCertificate {
            group_order: self.native_order(&c.group_order)?,
            subgroup_order: self.native_order(&c.subgroup_order)?,
            representatives: self.native_permutations(&c.representatives)?,
        })
    }
}
fn signed_code(value: &str) -> Reply<i64> {
    if value.len() > 20 {
        return Err(invalid("signed word code exceeds i64 width"));
    }
    value
        .parse()
        .map_err(|_| invalid("invalid signed word code"))
}
fn prime_value(value: &str) -> Reply<u128> {
    if value.is_empty()
        || value.len() > 39
        || !value.bytes().all(|byte| byte.is_ascii_digit())
        || (value.len() > 1 && value.starts_with('0'))
    {
        return Err(invalid("prime must be a canonical u128 decimal string"));
    }
    order_value(value)
}
fn order_value(value: &str) -> Reply<u128> {
    if value.len() > 39 {
        return Err(invalid("group order exceeds u128 width"));
    }
    value
        .parse()
        .map_err(|_| invalid("invalid u128 group order"))
}
fn index(n: usize) -> Reply<u32> {
    u32::try_from(n).map_err(|_| limited("group_wire_index_width"))
}

impl WireBudget<'_> {
    fn member(
        &mut self,
        group: &OrderCertificate,
        subject: &Permutation,
        result: &MembershipCertificate,
    ) -> Reply<MemberWire> {
        self.object()?;
        bind_subject(subject, result)?;
        let result = match result {
            MembershipCertificate::Member { factorization, .. } => MemberResult::Member {
                factorization: self.output_indices(factorization)?,
            },
            MembershipCertificate::NonMember {
                level,
                prefix_factorization,
                residual_point,
                ..
            } => MemberResult::NonMember {
                level: index(*level)?,
                prefix_factorization: self.output_indices(prefix_factorization)?,
                residual_point: if *level == group.base.len() {
                    None
                } else {
                    Some(index(*residual_point)?)
                },
            },
            MembershipCertificate::DegreeMismatch {
                subject_degree,
                group_degree,
            } => MemberResult::DegreeMismatch {
                subject_degree: index(*subject_degree)?,
                group_degree: index(*group_degree)?,
            },
        };
        Ok(MemberWire {
            group: self.order(group)?,
            subject: self.permutation(subject)?,
            result,
        })
    }
    fn native_member(
        &mut self,
        c: &MemberWire,
    ) -> Reply<(OrderCertificate, MembershipCertificate)> {
        self.object()?;
        let group = self.native_order(&c.group)?;
        let subject = self.native_permutation(&c.subject)?;
        let result = match &c.result {
            MemberResult::Member { factorization } => MembershipCertificate::Member {
                subject,
                factorization: self.input_indices(factorization)?,
            },
            MemberResult::NonMember {
                level,
                prefix_factorization,
                residual_point,
            } => MembershipCertificate::NonMember {
                subject,
                level: *level as usize,
                prefix_factorization: self.input_indices(prefix_factorization)?,
                residual_point: decode_residual_point(
                    *level as usize,
                    group.base.len(),
                    *residual_point,
                )?,
            },
            MemberResult::DegreeMismatch {
                subject_degree,
                group_degree,
            } => {
                require_equal_degree(*subject_degree as usize, subject.len())?;
                MembershipCertificate::DegreeMismatch {
                    subject_degree: *subject_degree as usize,
                    group_degree: *group_degree as usize,
                }
            }
        };
        Ok((group, result))
    }
    fn measure_matrix(&mut self, perms: &[Vec<u32>]) -> Reply<()> {
        self.list(perms.len())?;
        for p in perms {
            self.indices(p.len())?;
        }
        Ok(())
    }
    fn measure_order(&mut self, c: &OrderWire) -> Reply<()> {
        self.object()?;
        self.measure_matrix(&c.original_generators)?;
        self.indices(c.base.len())?;
        self.measure_matrix(&c.strong_generators)?;
        self.list(c.strong_generator_words.len())?;
        for word in &c.strong_generator_words {
            self.words(word.len())?;
        }
        self.list(c.transversals.len())?;
        for t in &c.transversals {
            self.list(t.len())?;
            for entry in t {
                self.object()?;
                self.indices(entry.word.len())?;
            }
        }
        Ok(())
    }
    fn measure_normality(&mut self, c: &NormalityWire) -> Reply<()> {
        self.object()?;
        self.measure_order(&c.group_order)?;
        self.measure_order(&c.subgroup_order)?;
        self.object()?;
        if let NormalityResult::NotNormal {
            conjugating_element,
            subgroup_element,
        } = &c.result
        {
            self.indices(conjugating_element.len())?;
            self.indices(subgroup_element.len())?;
        }
        Ok(())
    }
    fn measure_certificate(&mut self, c: &Certificate) -> Reply<()> {
        self.object()?;
        match &c.claim {
            Claim::Isomorphism(c) => self.measure_iso(c)?,
            Claim::NonIsomorphismInvariants(c) => self.measure_distinguish(c)?,
            Claim::NonIsomorphismSearch(c) => self.measure_exhaustion(c)?,
            Claim::Presentation(c) => self.measure_presentation(c)?,
            Claim::Invariants(c) => self.measure_invariants(c)?,
            Claim::Distinguish(c) => self.measure_distinguish(c)?,
            Claim::Abelianness(a) => {
                self.object()?;
                self.measure_matrix(&a.original_generators)?;
                self.object()?;
            }
            Claim::ConjugacyClasses(c) => {
                self.class_volume(&c.classes)?;
                self.object()?;
                self.measure_order(&c.group_order)?;
                self.list(c.classes.len())?;
                for class in &c.classes {
                    self.measure_matrix(class)?;
                }
            }
            Claim::DerivedSubgroup(c) => {
                self.object()?;
                self.measure_order(&c.group_order)?;
                self.measure_order(&c.derived_order)?;
            }
            Claim::Center(c) => {
                self.object()?;
                self.measure_order(&c.group_order)?;
                self.measure_order(&c.center_order)?;
            }
            Claim::CayleyTable(c) => {
                self.object()?;
                self.measure_order(&c.group_order)?;
                self.measure_matrix(&c.elements)?;
                self.measure_matrix(&c.table)?;
            }
            Claim::SylowSubgroup(c) => {
                self.object()?;
                self.charge(2, 56)?;
                self.measure_order(&c.group_order)?;
                self.measure_order(&c.sylow_order)?;
            }
            Claim::SylowCount(c) => {
                self.object()?;
                self.charge(2, 80)?;
                self.measure_order(&c.group_order)?;
                self.measure_order(&c.sylow_order)?;
            }
            Claim::NormalClosure(c) => {
                self.object()?;
                self.measure_order(&c.group_order)?;
                self.measure_order(&c.subgroup_order)?;
                self.measure_order(&c.closure_order)?;
            }
            Claim::Normality(c) => self.measure_normality(c)?,
            Claim::QuotientOrder(c) => {
                self.object()?;
                self.measure_normality(&c.normality)?;
                self.charge(1, 40)?;
            }
            Claim::Cosets(c) => {
                self.object()?;
                self.measure_order(&c.group_order)?;
                self.measure_order(&c.subgroup_order)?;
                self.measure_matrix(&c.representatives)?;
            }
            Claim::Order(o) => self.measure_order(o)?,
            Claim::Membership(m) => {
                self.object()?;
                self.measure_order(&m.group)?;
                self.indices(m.subject.len())?;
                match &m.result {
                    MemberResult::Member { factorization } => self.indices(factorization.len())?,
                    MemberResult::NonMember {
                        prefix_factorization,
                        ..
                    } => self.indices(prefix_factorization.len())?,
                    MemberResult::DegreeMismatch { .. } => {}
                }
            }
            Claim::Orbit(o) => {
                self.object()?;
                self.measure_matrix(&o.original_generators)?;
                self.indices(o.orbit.len())?;
            }
            Claim::OrbitStabilizer(s) => {
                self.object()?;
                self.measure_order(&s.group_order)?;
                self.measure_order(&s.stabilizer_order)?;
                self.indices(s.orbit.len())?;
            }
        }
        Ok(())
    }
}
fn decode_residual_point(level: usize, base_len: usize, point: Option<u32>) -> Reply<usize> {
    match (level == base_len, point) {
        (true, None) => Ok(usize::MAX),
        (false, Some(point)) => Ok(point as usize),
        _ => Err(invalid("terminal nonmembership uses null residual_point")),
    }
}
fn require_equal_degree(declared: usize, actual: usize) -> Reply<()> {
    if declared != actual {
        return Err(rejected(
            "membership subject degree does not match its explicit source",
        ));
    }
    Ok(())
}
fn require_equal_subject(actual: &Permutation, expected: &Permutation) -> Reply<()> {
    if actual != expected {
        return Err(rejected("membership receipt names a different subject"));
    }
    Ok(())
}
fn bind_subject(expected: &Permutation, result: &MembershipCertificate) -> Reply<()> {
    match result {
        MembershipCertificate::Member { subject, .. }
        | MembershipCertificate::NonMember { subject, .. } => {
            require_equal_subject(subject, expected)?;
        }
        MembershipCertificate::DegreeMismatch { subject_degree, .. } => {
            require_equal_degree(*subject_degree, expected.len())?
        }
    }
    Ok(())
}
#[derive(Serialize, PartialEq, Eq)]
struct Statement<'a> {
    kind: &'static str,
    degree: u32,
    original_generators: &'a [Vec<u32>],
    subject: Option<&'a [u32]>,
    point: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    prime: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    subgroup_generators: Option<&'a [Vec<u32>]>,
    #[serde(skip_serializing_if = "Option::is_none")]
    other_degree: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    other_generators: Option<&'a [Vec<u32>]>,
    #[serde(skip_serializing_if = "Option::is_none")]
    max_cosets: Option<u32>,
}
impl NormalityWire {
    fn statement(&self, kind: &'static str) -> Statement<'_> {
        Statement {
            kind,
            degree: self.group_order.degree,
            original_generators: &self.group_order.original_generators,
            subject: None,
            point: None,
            prime: None,
            subgroup_generators: Some(&self.subgroup_order.original_generators),
            other_degree: None,
            other_generators: None,
            max_cosets: None,
        }
    }
}
impl Claim {
    fn statement(&self) -> Statement<'_> {
        match self {
            Self::Isomorphism(c) => c.statement(),
            Self::NonIsomorphismInvariants(c) => {
                let mut statement = c.statement();
                statement.kind = "isomorphism";
                statement
            }
            Self::NonIsomorphismSearch(c) => c.statement(),
            Self::Presentation(c) => c.statement(),
            Self::Invariants(c) => c.statement(),
            Self::Distinguish(c) => c.statement(),
            Self::Abelianness(a) => Statement {
                kind: "abelianness",
                degree: a.degree,
                original_generators: &a.original_generators,
                subject: None,
                point: None,
                prime: None,
                subgroup_generators: None,
                other_degree: None,
                other_generators: None,
                max_cosets: None,
            },
            Self::ConjugacyClasses(c) => Statement {
                kind: "conjugacy_classes",
                degree: c.group_order.degree,
                original_generators: &c.group_order.original_generators,
                subject: None,
                point: None,
                prime: None,
                subgroup_generators: None,
                other_degree: None,
                other_generators: None,
                max_cosets: None,
            },
            Self::DerivedSubgroup(c) => Statement {
                kind: "derived_subgroup",
                degree: c.group_order.degree,
                original_generators: &c.group_order.original_generators,
                subject: None,
                point: None,
                prime: None,
                subgroup_generators: None,
                other_degree: None,
                other_generators: None,
                max_cosets: None,
            },
            Self::Center(c) => Statement {
                kind: "center",
                degree: c.group_order.degree,
                original_generators: &c.group_order.original_generators,
                subject: None,
                point: None,
                prime: None,
                subgroup_generators: None,
                other_degree: None,
                other_generators: None,
                max_cosets: None,
            },
            Self::CayleyTable(c) => Statement {
                kind: "cayley_table",
                degree: c.group_order.degree,
                original_generators: &c.group_order.original_generators,
                subject: None,
                point: None,
                prime: None,
                subgroup_generators: None,
                other_degree: None,
                other_generators: None,
                max_cosets: None,
            },
            Self::SylowSubgroup(c) => Statement {
                kind: "sylow_subgroup",
                degree: c.group_order.degree,
                original_generators: &c.group_order.original_generators,
                subject: None,
                point: None,
                prime: Some(&c.prime),
                subgroup_generators: None,
                other_degree: None,
                other_generators: None,
                max_cosets: None,
            },
            Self::SylowCount(c) => Statement {
                kind: "sylow_count",
                degree: c.group_order.degree,
                original_generators: &c.group_order.original_generators,
                subject: None,
                point: None,
                prime: Some(&c.prime),
                subgroup_generators: Some(&c.sylow_order.original_generators),
                other_degree: None,
                other_generators: None,
                max_cosets: None,
            },
            Self::NormalClosure(c) => Statement {
                kind: "normal_closure",
                degree: c.group_order.degree,
                original_generators: &c.group_order.original_generators,
                subject: None,
                point: None,
                prime: None,
                subgroup_generators: Some(&c.subgroup_order.original_generators),
                other_degree: None,
                other_generators: None,
                max_cosets: None,
            },
            Self::Normality(c) => c.statement("normality"),
            Self::QuotientOrder(c) => c.normality.statement("quotient_order"),
            Self::Cosets(c) => Statement {
                kind: "cosets",
                degree: c.group_order.degree,
                original_generators: &c.group_order.original_generators,
                subject: None,
                point: None,
                prime: None,
                subgroup_generators: Some(&c.subgroup_order.original_generators),
                other_degree: None,
                other_generators: None,
                max_cosets: None,
            },
            Self::Order(o) => Statement {
                kind: "order",
                degree: o.degree,
                original_generators: &o.original_generators,
                subject: None,
                point: None,
                prime: None,
                subgroup_generators: None,
                other_degree: None,
                other_generators: None,
                max_cosets: None,
            },
            Self::Membership(m) => Statement {
                kind: "membership",
                degree: m.group.degree,
                original_generators: &m.group.original_generators,
                subject: Some(&m.subject),
                point: None,
                prime: None,
                subgroup_generators: None,
                other_degree: None,
                other_generators: None,
                max_cosets: None,
            },
            Self::Orbit(o) => Statement {
                kind: "orbit",
                degree: o.degree,
                original_generators: &o.original_generators,
                subject: None,
                point: Some(o.point),
                prime: None,
                subgroup_generators: None,
                other_degree: None,
                other_generators: None,
                max_cosets: None,
            },
            Self::OrbitStabilizer(s) => Statement {
                kind: "orbit_stabilizer",
                degree: s.group_order.degree,
                original_generators: &s.group_order.original_generators,
                subject: None,
                point: Some(s.point),
                prime: None,
                subgroup_generators: None,
                other_degree: None,
                other_generators: None,
                max_cosets: None,
            },
        }
    }
    fn summary(&self) -> Value {
        match self {
            Self::Isomorphism(c) => c.summary(),
            Self::NonIsomorphismInvariants(c) => {
                let mut summary = c.summary();
                summary["result"] = json!("not_isomorphic");
                summary["reason"] = json!("invariant_difference");
                summary
            }
            Self::NonIsomorphismSearch(c) => c.summary(),
            Self::Presentation(c) => c.summary(),
            Self::Invariants(c) => c.summary(),
            Self::Distinguish(c) => c.summary(),
            Self::Abelianness(a) => {
                json!({"claim":"abelianness","abelian":matches!(a.result, AbelianResult::Abelian)})
            }
            Self::ConjugacyClasses(c) => {
                json!({"claim":"conjugacy_classes","group_order":c.group_order.claimed_order,"class_count":c.classes.len().to_string()})
            }
            Self::DerivedSubgroup(c) => {
                json!({"claim":"derived_subgroup","group_order":c.group_order.claimed_order,"derived_order":c.derived_order.claimed_order})
            }
            Self::Center(c) => {
                json!({"claim":"center","group_order":c.group_order.claimed_order,"center_order":c.center_order.claimed_order})
            }
            Self::CayleyTable(c) => {
                json!({"claim":"cayley_table","order":c.group_order.claimed_order})
            }
            Self::SylowSubgroup(c) => {
                json!({"claim":"sylow_subgroup","prime":c.prime,"exponent":c.exponent,"group_order":c.group_order.claimed_order,"sylow_order":c.sylow_order.claimed_order})
            }
            Self::SylowCount(c) => {
                json!({"claim":"sylow_count","prime":c.prime,"n_p":c.n_p,"group_order":c.group_order.claimed_order,"sylow_order":c.sylow_order.claimed_order})
            }
            Self::NormalClosure(c) => {
                json!({"claim":"normal_closure","group_order":c.group_order.claimed_order,"subgroup_order":c.subgroup_order.claimed_order,"closure_order":c.closure_order.claimed_order})
            }
            Self::Normality(c) => {
                json!({"claim":"normality","normal":matches!(c.result, NormalityResult::Normal),"group_order":c.group_order.claimed_order,"subgroup_order":c.subgroup_order.claimed_order})
            }
            Self::QuotientOrder(c) => {
                json!({"claim":"quotient_order","quotient_order":c.quotient_order,"group_order":c.normality.group_order.claimed_order,"subgroup_order":c.normality.subgroup_order.claimed_order})
            }
            Self::Cosets(c) => {
                json!({"claim":"cosets","group_order":c.group_order.claimed_order,"subgroup_order":c.subgroup_order.claimed_order,"coset_count":c.representatives.len().to_string()})
            }
            Self::Order(o) => json!({"claim":"group_order","order":o.claimed_order}),
            Self::Membership(m) => {
                json!({"claim":match m.result {MemberResult::Member {..}=>"member",MemberResult::NonMember {..}=>"non_member",MemberResult::DegreeMismatch {..}=>"degree_mismatch"}})
            }
            Self::Orbit(o) => {
                json!({"claim":"orbit","point":o.point,"orbit_size":o.orbit.len().to_string()})
            }
            Self::OrbitStabilizer(s) => {
                json!({"claim":"orbit_stabilizer","point":s.point,"group_order":s.group_order.claimed_order,"stabilizer_order":s.stabilizer_order.claimed_order,"orbit_size":s.orbit.len().to_string()})
            }
        }
    }
}
fn statement_digest(c: &Certificate, wire: &mut WireBudget<'_>) -> Reply<String> {
    let s = c.claim.statement();
    wire.object()?;
    wire.measure_matrix(s.original_generators)?;
    if let Some(other) = s.other_generators {
        wire.measure_matrix(other)?;
    }
    if let Some(subgroup) = s.subgroup_generators {
        wire.measure_matrix(subgroup)?;
    }
    if let Some(subject) = s.subject {
        wire.indices(subject.len())?;
    }
    let bytes = serde_json::to_vec(&s).map_err(|_| invalid("statement serialization failed"))?;
    Ok(crate::byte_digest(&bytes))
}
fn require_schema(schema: &str) -> Reply<()> {
    if schema != CERTIFICATE_SCHEMA {
        return Err(invalid("unsupported permutation-group certificate schema"));
    }
    Ok(())
}
fn check_certificate(
    c: &Certificate,
    wire: &mut WireBudget<'_>,
    native: &mut GroupBudget,
) -> Reply<()> {
    require_schema(&c.schema)?;
    match &c.claim {
        Claim::Isomorphism(c) => wire
            .native_iso(c)?
            .verify_admitted(native)
            .map_err(iso_error),
        Claim::NonIsomorphismInvariants(c) => {
            let receipt = wire.native_distinguish(c)?;
            if receipt.difference.is_none() {
                return Err(rejected(
                    "invariant agreement supplies no non-isomorphism conclusion",
                ));
            }
            receipt
                .verify_admitted(wire.limits.max_elements as usize, native)
                .map_err(distinguish_error)
        }
        Claim::NonIsomorphismSearch(c) => wire
            .native_exhaustion(c)?
            .verify_admitted(wire.limits.max_elements as usize, native)
            .map_err(search_error),
        Claim::Presentation(c) => wire
            .native_presentation(c)?
            .verify_admitted(c.max_cosets(), native)
            .map_err(presentation_error),
        Claim::Invariants(c) => {
            let ceiling = wire.limits.max_elements as usize;
            wire.native_invariants(c)?
                .verify_admitted(ceiling, native)
                .map_err(invariants_error)
        }
        Claim::Distinguish(c) => {
            let ceiling = wire.limits.max_elements as usize;
            wire.native_distinguish(c)?
                .verify_admitted(ceiling, native)
                .map_err(distinguish_error)
        }
        Claim::Abelianness(a) => {
            wire.degree(a.degree as usize)?;
            wire.object()?;
            let generators = wire.native_permutations(&a.original_generators)?;
            a.result
                .native()
                .verify_admitted(&generators, a.degree as usize, native)
                .map_err(|e| match e {
                    AbelianCheckError::Limit(limit) => native_limit(limit),
                    other => rejected(other),
                })
        }
        Claim::ConjugacyClasses(c) => {
            let ceiling = wire.limits.max_elements as usize;
            wire.native_conjugacy(c)?
                .verify_admitted(ceiling, native)
                .map_err(conjugacy_error)
        }
        Claim::DerivedSubgroup(c) => {
            let ceiling = wire.limits.max_elements as usize;
            wire.native_derived_subgroup(c)?
                .verify_admitted(ceiling, native)
                .map_err(derived_error)
        }
        Claim::Center(c) => {
            let ceiling = wire.limits.max_elements as usize;
            wire.native_center(c)?
                .verify_admitted(ceiling, native)
                .map_err(|error| match error {
                    CenterCheckError::Limit(limit) => native_limit(limit),
                    CenterCheckError::ElementLimit => limited("group_element_budget"),
                    CenterCheckError::DegreeMismatch => rejected("center action dimensions differ"),
                    CenterCheckError::Invalid(failure) => rejected(failure),
                })
        }
        Claim::CayleyTable(c) => {
            let ceiling = wire.limits.max_elements as usize;
            let receipt = wire.native_cayley(c)?;
            receipt
                .verify_admitted(ceiling, native)
                .map_err(|e| match e {
                    CayleyCheckError::Limit(l) => native_limit(l),
                    CayleyCheckError::ElementLimit => limited("group_element_budget"),
                    CayleyCheckError::Invalid(f) => rejected(f),
                })
        }
        Claim::SylowSubgroup(c) => {
            let ceiling = wire.limits.max_elements as usize;
            wire.native_sylow(c)?
                .verify_admitted(ceiling, native)
                .map_err(sylow_check_error)
        }
        Claim::SylowCount(c) => {
            let ceiling = wire.limits.max_elements as usize;
            wire.native_sylow_count(c)?
                .verify_admitted(ceiling, native)
                .map_err(sylow_count_error)
        }

        Claim::NormalClosure(c) => {
            let ceiling = wire.limits.max_elements as usize;
            wire.native_normal_closure(c)?
                .verify_admitted(ceiling, native)
                .map_err(normal_closure_error)
        }
        Claim::Normality(c) => {
            let ceiling = wire.limits.max_elements as usize;
            wire.native_normality(c)?
                .verify_admitted(ceiling, native)
                .map_err(normality_error)
        }
        Claim::QuotientOrder(c) => {
            let ceiling = wire.limits.max_elements as usize;
            wire.native_quotient(c)?
                .verify_admitted(ceiling, native)
                .map_err(normality_error)
        }
        Claim::Cosets(c) => {
            let ceiling = wire.limits.max_elements as usize;
            let receipt = wire.native_cosets(c)?;
            receipt
                .verify_admitted(ceiling, native)
                .map_err(|e| match e {
                    CosetCheckError::Limit(l) => native_limit(l),
                    CosetCheckError::ElementLimit => limited("group_element_budget"),
                    CosetCheckError::Invalid(f) => rejected(f),
                })
        }
        Claim::Order(o) => order_check(wire.native_order(o)?.verify_admitted(native)),
        Claim::Membership(m) => {
            let (group, result) = wire.native_member(m)?;
            order_check(group.verify_admitted(native))?;
            member_check(result.verify_admitted(&group, native))
        }
        Claim::Orbit(o) => orbit_check(wire.native_orbit(o)?.verify_admitted(native)),
        Claim::OrbitStabilizer(s) => {
            orbit_check(wire.native_stabilizer(s)?.verify_admitted(native))
        }
    }
}
fn finish_certificate(c: &Certificate, produced: bool, wire: &mut WireBudget<'_>) -> Reply<Value> {
    let mut response = c.claim.summary();
    response["status"] = json!(if produced { "certified" } else { "verified" });
    response["assurance"] = json!("native_group_receipt_rechecked");
    response["source_sha256"] = json!(statement_digest(c, wire)?);
    wire.measure_certificate(c)?;
    let bytes = serde_json::to_vec(c).map_err(|_| invalid("certificate serialization failed"))?;
    response["certificate_sha256"] = json!(crate::byte_digest(&bytes));
    if produced {
        wire.measure_certificate(c)?;
        response["certificate"] =
            serde_json::to_value(c).map_err(|_| invalid("certificate projection failed"))?;
    }
    Ok(response)
}
fn group(
    degree: u32,
    generators: &[Vec<u32>],
    wire: &mut WireBudget<'_>,
    native: &mut GroupBudget,
) -> Reply<PermutationGroup> {
    wire.degree(degree as usize)?;
    let generators = wire.native_permutations(generators)?;
    let group = PermutationGroup::from_generators_admitted(generators, degree as usize, native)
        .map_err(build_error)?;
    Ok(group)
}
fn require_statement(actual: &Statement<'_>, expected: &Statement<'_>) -> Reply<()> {
    if actual != expected {
        return Err(rejected(
            "encoded receipt names a different source statement",
        ));
    }
    Ok(())
}
fn measure_statement(statement: &Statement<'_>, wire: &mut WireBudget<'_>) -> Reply<()> {
    wire.object()?;
    wire.measure_matrix(statement.original_generators)?;
    if let Some(other) = statement.other_generators {
        wire.measure_matrix(other)?;
    }
    if let Some(subgroup) = statement.subgroup_generators {
        wire.measure_matrix(subgroup)?;
    }
    if let Some(prime) = statement.prime {
        wire.charge(1, prime.len() as u64)?;
    }
    if statement.max_cosets.is_some() {
        wire.charge(1, 16)?;
    }
    if let Some(subject) = statement.subject {
        wire.indices(subject.len())?;
    }
    Ok(())
}
fn run_operation(
    operation: &Operation,
    wire: &mut WireBudget<'_>,
    native: &mut GroupBudget,
) -> Reply<Value> {
    let (claim, expected) = match operation {
        Operation::Capabilities {} => {
            return Ok(
                json!({"status":"ok","operations":["capabilities","isomorphism","presentation","order","membership","orbit","stabilizer","abelianness","cayley_table","cosets","center","conjugacy_classes","derived_subgroup","normality","quotient_order","normal_closure","sylow_subgroup","sylow_count","invariants","distinguish","check"],"default_limits":Limits::default(),"certificate_schema":CERTIFICATE_SCHEMA,"points":"zero-based","orders":"u128 decimal strings; overflow is unknown","signed_word_codes":"i64 decimal strings","orbit_scope":"standalone; no group order required","admission_scope":"cumulative native work and codec payload; not heap or time quotas"}),
            );
        }
        Operation::Check { certificate } => {
            check_certificate(certificate, wire, native)?;
            return finish_certificate(certificate, false, wire);
        }
        Operation::Isomorphism {
            degree,
            generators,
            other_degree,
            other_generators,
        } => {
            use axeyum_cas::permgroup::{
                IsomorphismDecision, IsomorphismUnknownReason, NonIsomorphismReason,
                isomorphism_admitted,
            };
            let left = group(*degree, generators, wire, native)?;
            let right = group(*other_degree, other_generators, wire, native)?;
            let decision =
                isomorphism_admitted(&left, &right, wire.limits.max_elements as usize, native)
                    .map_err(search_error)?;
            let claim = match decision {
                IsomorphismDecision::Isomorphic(receipt) => {
                    Claim::Isomorphism(Box::new(wire.iso(&receipt)?))
                }
                IsomorphismDecision::NotIsomorphic(reason) => match *reason {
                    NonIsomorphismReason::Invariants(receipt) => {
                        Claim::NonIsomorphismInvariants(Box::new(wire.distinguish(&receipt)?))
                    }
                    NonIsomorphismReason::ExhaustedSearch(receipt) => {
                        Claim::NonIsomorphismSearch(Box::new(wire.exhaustion(&receipt)?))
                    }
                },
                IsomorphismDecision::Unknown(IsomorphismUnknownReason::TooLarge {
                    bound,
                    left_order,
                    right_order,
                }) => {
                    wire.object()?;
                    wire.charge(3, 144)?;
                    return Ok(
                        json!({"status":"unknown","reason":"native_isomorphism_ceiling",
                        "bound":bound.to_string(), "left_order":left_order.to_string(), "right_order":right_order.to_string()}),
                    );
                }
            };
            wire.object()?;
            (
                claim,
                Statement {
                    kind: "isomorphism",
                    degree: *degree,
                    original_generators: generators,
                    subject: None,
                    point: None,
                    prime: None,
                    subgroup_generators: None,
                    other_degree: Some(*other_degree),
                    other_generators: Some(other_generators),
                    max_cosets: None,
                },
            )
        }
        Operation::Presentation {
            degree,
            generators,
            max_cosets,
        } => {
            let source = group(*degree, generators, wire, native)?;
            let receipt = source
                .presentation_admitted(*max_cosets as usize, native)
                .map_err(presentation_error)?;
            wire.object()?;
            (
                Claim::Presentation(Box::new(wire.presentation(&receipt, *max_cosets)?)),
                Statement {
                    kind: "presentation",
                    degree: *degree,
                    original_generators: generators,
                    subject: None,
                    point: None,
                    prime: None,
                    subgroup_generators: None,
                    other_degree: None,
                    other_generators: None,
                    max_cosets: Some(*max_cosets),
                },
            )
        }
        Operation::Invariants { degree, generators } => {
            let source = group(*degree, generators, wire, native)?;
            let receipt = source
                .invariants_admitted(wire.limits.max_elements as usize, native)
                .map_err(invariants_error)?;
            wire.object()?;
            (
                Claim::Invariants(Box::new(wire.invariants(&receipt)?)),
                Statement {
                    kind: "invariants",
                    degree: *degree,
                    original_generators: generators,
                    subject: None,
                    point: None,
                    prime: None,
                    subgroup_generators: None,
                    other_degree: None,
                    other_generators: None,
                    max_cosets: None,
                },
            )
        }
        Operation::Distinguish {
            degree,
            generators,
            other_degree,
            other_generators,
        } => {
            let left = group(*degree, generators, wire, native)?;
            let right = group(*other_degree, other_generators, wire, native)?;
            let receipt = axeyum_cas::permgroup::distinguish_admitted(
                &left,
                &right,
                wire.limits.max_elements as usize,
                native,
            )
            .map_err(distinguish_error)?;
            wire.object()?;
            (
                Claim::Distinguish(Box::new(wire.distinguish(&receipt)?)),
                Statement {
                    kind: "distinguish",
                    degree: *degree,
                    original_generators: generators,
                    subject: None,
                    point: None,
                    prime: None,
                    subgroup_generators: None,
                    other_degree: Some(*other_degree),
                    other_generators: Some(other_generators),
                    max_cosets: None,
                },
            )
        }
        Operation::Abelianness { degree, generators } => {
            wire.degree(*degree as usize)?;
            let source = wire.native_permutations(generators)?;
            let receipt =
                abelian_admitted(&source, *degree as usize, native).map_err(build_error)?;
            wire.object()?;
            wire.object()?;
            let result = match receipt {
                AbelianCertificate::Abelian => AbelianResult::Abelian,
                AbelianCertificate::NonAbelian { i, j } => AbelianResult::NonAbelian {
                    i: index(i)?,
                    j: index(j)?,
                },
            };
            (
                Claim::Abelianness(AbelianWire {
                    degree: *degree,
                    original_generators: wire.permutations(&source)?,
                    result,
                }),
                Statement {
                    kind: "abelianness",
                    degree: *degree,
                    original_generators: generators,
                    subject: None,
                    point: None,
                    prime: None,
                    subgroup_generators: None,
                    other_degree: None,
                    other_generators: None,
                    max_cosets: None,
                },
            )
        }
        Operation::ConjugacyClasses { degree, generators } => {
            let ambient = group(*degree, generators, wire, native)?;
            let receipt = ambient
                .conjugacy_classes_admitted(wire.limits.max_elements as usize, native)
                .map_err(conjugacy_error)?;
            (
                Claim::ConjugacyClasses(wire.conjugacy(&receipt)?),
                Statement {
                    kind: "conjugacy_classes",
                    degree: *degree,
                    original_generators: generators,
                    subject: None,
                    point: None,
                    prime: None,
                    subgroup_generators: None,
                    other_degree: None,
                    other_generators: None,
                    max_cosets: None,
                },
            )
        }
        Operation::DerivedSubgroup { degree, generators } => {
            let ambient = group(*degree, generators, wire, native)?;
            let (_, receipt) = ambient
                .derived_subgroup_admitted(wire.limits.max_elements as usize, native)
                .map_err(derived_error)?;
            (
                Claim::DerivedSubgroup(wire.derived_subgroup(&receipt)?),
                Statement {
                    kind: "derived_subgroup",
                    degree: *degree,
                    original_generators: generators,
                    subject: None,
                    point: None,
                    prime: None,
                    subgroup_generators: None,
                    other_degree: None,
                    other_generators: None,
                    max_cosets: None,
                },
            )
        }
        Operation::Center { degree, generators } => {
            let ambient = group(*degree, generators, wire, native)?;
            let (_, receipt) = ambient
                .center_admitted(wire.limits.max_elements as usize, native)
                .map_err(center_build_error)?;
            (
                Claim::Center(wire.center(&receipt)?),
                Statement {
                    kind: "center",
                    degree: *degree,
                    original_generators: generators,
                    subject: None,
                    point: None,
                    prime: None,
                    subgroup_generators: None,
                    other_degree: None,
                    other_generators: None,
                    max_cosets: None,
                },
            )
        }
        Operation::CayleyTable { degree, generators } => {
            let group = group(*degree, generators, wire, native)?;
            let receipt = group
                .cayley_table_admitted(wire.limits.max_elements as usize, native)
                .map_err(table_build_error)?;
            (
                Claim::CayleyTable(wire.cayley(&receipt)?),
                Statement {
                    kind: "cayley_table",
                    degree: *degree,
                    original_generators: generators,
                    subject: None,
                    point: None,
                    prime: None,
                    subgroup_generators: None,
                    other_degree: None,
                    other_generators: None,
                    max_cosets: None,
                },
            )
        }
        Operation::SylowSubgroup {
            degree,
            generators,
            prime,
        } => {
            wire.charge(1, prime.len() as u64)?;
            let p = prime_value(prime)?;
            let ambient = group(*degree, generators, wire, native)?;
            let (_, receipt) = ambient
                .sylow_subgroup_admitted(p, wire.limits.max_elements as usize, native)
                .map_err(sylow_build_error)?;
            (
                Claim::SylowSubgroup(wire.sylow(&receipt)?),
                Statement {
                    kind: "sylow_subgroup",
                    degree: *degree,
                    original_generators: generators,
                    subject: None,
                    point: None,
                    prime: Some(prime),
                    subgroup_generators: None,
                    other_degree: None,
                    other_generators: None,
                    max_cosets: None,
                },
            )
        }
        Operation::SylowCount {
            degree,
            generators,
            subgroup_generators,
            prime,
        } => {
            wire.charge(1, prime.len() as u64)?;
            let p = prime_value(prime)?;
            let ambient = group(*degree, generators, wire, native)?;
            let subgroup = group(*degree, subgroup_generators, wire, native)?;
            let receipt = ambient
                .sylow_count_admitted(&subgroup, p, wire.limits.max_elements as usize, native)
                .map_err(sylow_count_error)?;
            (
                Claim::SylowCount(wire.sylow_count(&receipt)?),
                Statement {
                    kind: "sylow_count",
                    degree: *degree,
                    original_generators: generators,
                    subject: None,
                    point: None,
                    prime: Some(prime),
                    subgroup_generators: Some(subgroup_generators),
                    other_degree: None,
                    other_generators: None,
                    max_cosets: None,
                },
            )
        }
        Operation::NormalClosure {
            degree,
            generators,
            subgroup_generators,
        } => {
            let ambient = group(*degree, generators, wire, native)?;
            let subgroup = group(*degree, subgroup_generators, wire, native)?;
            let (_, receipt) = ambient
                .normal_closure_admitted(&subgroup, wire.limits.max_elements as usize, native)
                .map_err(normal_closure_error)?;
            (
                Claim::NormalClosure(wire.normal_closure(&receipt)?),
                Statement {
                    kind: "normal_closure",
                    degree: *degree,
                    original_generators: generators,
                    subject: None,
                    point: None,
                    prime: None,
                    subgroup_generators: Some(subgroup_generators),
                    other_degree: None,
                    other_generators: None,
                    max_cosets: None,
                },
            )
        }
        Operation::Normality {
            degree,
            generators,
            subgroup_generators,
        } => {
            let ambient = group(*degree, generators, wire, native)?;
            let subgroup = group(*degree, subgroup_generators, wire, native)?;
            let receipt = ambient
                .is_normal_admitted(&subgroup, wire.limits.max_elements as usize, native)
                .map_err(normality_error)?;
            (
                Claim::Normality(wire.normality(&receipt)?),
                Statement {
                    kind: "normality",
                    degree: *degree,
                    original_generators: generators,
                    subject: None,
                    point: None,
                    prime: None,
                    subgroup_generators: Some(subgroup_generators),
                    other_degree: None,
                    other_generators: None,
                    max_cosets: None,
                },
            )
        }
        Operation::QuotientOrder {
            degree,
            generators,
            subgroup_generators,
        } => {
            let ambient = group(*degree, generators, wire, native)?;
            let subgroup = group(*degree, subgroup_generators, wire, native)?;
            let receipt = ambient
                .quotient_order_admitted(&subgroup, wire.limits.max_elements as usize, native)
                .map_err(normality_error)?;
            (
                Claim::QuotientOrder(wire.quotient(&receipt)?),
                Statement {
                    kind: "quotient_order",
                    degree: *degree,
                    original_generators: generators,
                    subject: None,
                    point: None,
                    prime: None,
                    subgroup_generators: Some(subgroup_generators),
                    other_degree: None,
                    other_generators: None,
                    max_cosets: None,
                },
            )
        }
        Operation::Cosets {
            degree,
            generators,
            subgroup_generators,
        } => {
            let ambient = group(*degree, generators, wire, native)?;
            let subgroup = group(*degree, subgroup_generators, wire, native)?;
            let receipt = ambient
                .cosets_admitted(&subgroup, wire.limits.max_elements as usize, native)
                .map_err(table_build_error)?;
            (
                Claim::Cosets(wire.cosets(&receipt)?),
                Statement {
                    kind: "cosets",
                    degree: *degree,
                    original_generators: generators,
                    subject: None,
                    point: None,
                    prime: None,
                    subgroup_generators: Some(subgroup_generators),
                    other_degree: None,
                    other_generators: None,
                    max_cosets: None,
                },
            )
        }
        Operation::Order { degree, generators } => {
            let g = group(*degree, generators, wire, native)?;
            (
                Claim::Order(wire.order(g.order_certificate())?),
                Statement {
                    kind: "order",
                    degree: *degree,
                    original_generators: generators,
                    subject: None,
                    point: None,
                    prime: None,
                    subgroup_generators: None,
                    other_degree: None,
                    other_generators: None,
                    max_cosets: None,
                },
            )
        }
        Operation::Membership {
            degree,
            generators,
            subject,
        } => {
            let g = group(*degree, generators, wire, native)?;
            let native_subject = wire.native_permutation(subject)?;
            let receipt = g
                .contains_admitted(&native_subject, native)
                .map_err(native_limit)?;
            (
                Claim::Membership(wire.member(g.order_certificate(), &native_subject, &receipt)?),
                Statement {
                    kind: "membership",
                    degree: *degree,
                    original_generators: generators,
                    subject: Some(subject),
                    point: None,
                    prime: None,
                    subgroup_generators: None,
                    other_degree: None,
                    other_generators: None,
                    max_cosets: None,
                },
            )
        }
        Operation::Orbit {
            degree,
            generators,
            point,
        } => {
            wire.degree(*degree as usize)?;
            let native_generators = wire.native_permutations(generators)?;
            let receipt = OrbitCertificate::produce_admitted(
                native_generators,
                *degree as usize,
                *point as usize,
                native,
            )
            .map_err(build_error)?;
            (
                Claim::Orbit(wire.orbit(&receipt)?),
                Statement {
                    kind: "orbit",
                    degree: *degree,
                    original_generators: generators,
                    subject: None,
                    point: Some(*point),
                    prime: None,
                    subgroup_generators: None,
                    other_degree: None,
                    other_generators: None,
                    max_cosets: None,
                },
            )
        }
        Operation::Stabilizer {
            degree,
            generators,
            point,
        } => {
            let g = group(*degree, generators, wire, native)?;
            let (_, receipt) = g
                .orbit_stabilizer_admitted(*point as usize, native)
                .map_err(build_error)?;
            (
                Claim::OrbitStabilizer(wire.stabilizer(&receipt)?),
                Statement {
                    kind: "orbit_stabilizer",
                    degree: *degree,
                    original_generators: generators,
                    subject: None,
                    point: Some(*point),
                    prime: None,
                    subgroup_generators: None,
                    other_degree: None,
                    other_generators: None,
                    max_cosets: None,
                },
            )
        }
    };
    let certificate = Certificate {
        schema: CERTIFICATE_SCHEMA.into(),
        claim,
    };
    let actual = certificate.claim.statement();
    measure_statement(&expected, wire)?;
    measure_statement(&actual, wire)?;
    require_statement(&actual, &expected)?;
    check_certificate(&certificate, wire, native)?;
    finish_certificate(&certificate, true, wire)
}
pub(super) fn run(request: Request) -> Value {
    let limits = request.limits;
    let native_limits = match limits.native() {
        Ok(l) => l,
        Err(e) => return e,
    };
    let mut native = GroupBudget::new(native_limits);
    let mut wire = WireBudget {
        limits: &limits,
        usage: WireUsage::default(),
    };
    let mut response =
        run_operation(&request.operation, &mut wire, &mut native).unwrap_or_else(|e| e);
    let usage = native.usage();
    response["effective_limits"] = json!(limits);
    response["native_usage"] = json!({"work":usage.work.to_string(),"images":usage.images.to_string(),"word_codes":usage.word_codes.to_string(),"nodes":usage.nodes.to_string()});
    response["wire_usage"] =
        json!({"items":wire.usage.items.to_string(),"bytes":wire.usage.bytes.to_string()});
    response
}

#[cfg(test)]
mod tests {
    use super::*;
    fn generators(n: u32) -> Vec<Vec<u32>> {
        if n < 2 {
            return vec![];
        }
        let cycle = (0..n).map(|i| (i + 1) % n).collect();
        let mut swap: Vec<_> = (0..n).collect();
        swap.swap(0, 1);
        vec![cycle, swap]
    }
    fn call(operation: Value, limits: Value) -> Value {
        serde_json::from_str(&crate::cas_json(
            &json!({"op":"permutation_group","request":{"operation":operation,"limits":limits}})
                .to_string(),
        ))
        .unwrap()
    }
    fn order_operation(n: u32) -> Value {
        json!({"op":"order","degree":n,"generators":generators(n)})
    }
    fn receipt(operation: Value) -> Value {
        let r = call(operation, json!({}));
        assert_eq!(r["status"], "certified", "{r}");
        r
    }
    fn replay(r: &Value, limits: Value) -> Value {
        call(json!({"op":"check","certificate":r["certificate"]}), limits)
    }
    fn native_generators(n: u32) -> Vec<Permutation> {
        generators(n)
            .into_iter()
            .map(|v| Permutation::from_images(v.into_iter().map(|p| p as usize).collect()).unwrap())
            .collect()
    }
    #[test]
    fn group_order_round_trips_and_keeps_original_source() {
        for n in [0, 1, 3, 4, 8] {
            let r = receipt(order_operation(n));
            assert_eq!(
                r["order"],
                (1..=u128::from(n)).product::<u128>().to_string()
            );
            assert_eq!(
                r["certificate"]["claim"]["data"]["original_generators"],
                json!(generators(n))
            );
            let checked = replay(&r, json!({}));
            assert_eq!(checked["status"], "verified", "{checked}");
            assert_eq!(checked["source_sha256"], r["source_sha256"]);
            assert_eq!(checked["certificate_sha256"], r["certificate_sha256"]);
        }
        let first = receipt(order_operation(3));
        let mut source = generators(3);
        source.reverse();
        source.push(source[0].clone());
        let second = receipt(json!({"op":"order","degree":3,"generators":source}));
        assert_eq!(first["order"], second["order"]);
        assert_ne!(first["source_sha256"], second["source_sha256"]);
        assert_eq!(
            second["certificate"]["claim"]["data"]["original_generators"],
            json!(source)
        );
    }
    #[test]
    fn membership_preserves_member_nonmember_and_degree_distinctions() {
        for (subject, claim) in [
            (vec![1, 2, 0], "member"),
            (vec![1, 0, 2], "non_member"),
            (vec![], "degree_mismatch"),
        ] {
            let r = receipt(
                json!({"op":"membership","degree":3,"generators":[[1,2,0]],"subject":subject}),
            );
            assert_eq!(r["claim"], claim);
            assert_eq!(r["certificate"]["claim"]["data"]["subject"], json!(subject));
            if claim == "non_member" {
                assert!(r["certificate"]["claim"]["data"]["result"]["residual_point"].is_null());
            }
            let checked = replay(&r, json!({}));
            assert_eq!(checked["status"], "verified", "{checked}");
            assert_eq!(checked["claim"], claim);
            assert_eq!(checked["source_sha256"], r["source_sha256"]);
        }
    }
    #[test]
    fn standalone_orbits_and_stabilizers_replay() {
        let orbit =
            receipt(json!({"op":"orbit","degree":35,"generators":generators(35),"point":0}));
        assert_eq!(orbit["orbit_size"], "35");
        assert!(
            orbit["certificate"]["claim"]["data"]
                .get("claimed_order")
                .is_none()
        );
        assert_eq!(replay(&orbit, json!({}))["status"], "verified");
        let r = receipt(json!({"op":"stabilizer","degree":4,"generators":generators(4),"point":0}));
        assert_eq!(r["group_order"], "24");
        assert_eq!(r["stabilizer_order"], "6");
        assert_eq!(r["orbit_size"], "4");
        let checked = replay(&r, json!({}));
        assert_eq!(checked["status"], "verified", "{checked}");
        assert_eq!(checked["certificate_sha256"], r["certificate_sha256"]);
    }
    #[test]
    fn native_and_wire_profiles_decline_without_claims() {
        for (limits, reason) in [
            (json!({"max_degree":0}), "group_degree_budget"),
            (json!({"max_work":"0"}), "group_work_budget"),
            (json!({"max_images":"0"}), "group_image_budget"),
            (json!({"max_word_codes":"0"}), "group_word_budget"),
            (json!({"max_nodes":"0"}), "group_node_budget"),
            (json!({"max_wire_items":0}), "group_wire_item_budget"),
            (json!({"max_wire_bytes":0}), "group_wire_byte_budget"),
        ] {
            let r = call(order_operation(3), limits);
            assert_eq!(r["status"], "unknown", "{r}");
            assert_eq!(r["reason"], reason);
            assert!(r.get("claim").is_none());
            assert!(r.get("certificate").is_none());
        }
        let r = call(order_operation(3), json!({"max_wire_bytes":1024}));
        assert_eq!(r["reason"], "group_wire_byte_budget");
        assert!(
            r["native_usage"]["work"]
                .as_str()
                .unwrap()
                .parse::<u64>()
                .unwrap()
                > 0
        );
        assert!(r.get("certificate").is_none());
    }
    #[test]
    fn each_check_route_spends_verification_budget() {
        let operations = [
            order_operation(3),
            json!({"op":"membership","degree":3,"generators":[[1,2,0]],"subject":[1,0,2]}),
            json!({"op":"orbit","degree":3,"generators":[[1,2,0]],"point":0}),
            json!({"op":"stabilizer","degree":3,"generators":generators(3),"point":0}),
        ];
        for op in operations {
            let r = receipt(op);
            let work = if r["certificate"]["claim"]["kind"] == "membership" {
                let g = PermutationGroup::from_generators(
                    vec![Permutation::from_cycles(&[vec![0, 1, 2]], 3).unwrap()],
                    3,
                )
                .unwrap();
                let mut b = GroupBudget::new(GroupLimits::default());
                g.order_certificate().verify_admitted(&mut b).unwrap();
                b.usage().work
            } else {
                0
            };
            let checked = replay(&r, json!({"max_work":work.to_string()}));
            assert_eq!(checked["status"], "unknown", "{checked}");
            assert_eq!(checked["reason"], "group_work_budget");
            assert!(checked.get("claim").is_none());
        }
    }
    #[test]
    fn producer_order_replay_uses_the_shared_budget() {
        let mut b = GroupBudget::new(GroupLimits::default());
        PermutationGroup::from_generators_admitted(native_generators(3), 3, &mut b).unwrap();
        let r = call(
            order_operation(3),
            json!({"max_work":b.usage().work.to_string()}),
        );
        assert_eq!(r["reason"], "group_work_budget");
        assert!(r.get("certificate").is_none());
    }
    #[test]
    fn producer_membership_replay_uses_the_shared_budget() {
        let mut b = GroupBudget::new(GroupLimits::default());
        let g =
            PermutationGroup::from_generators_admitted(native_generators(3), 3, &mut b).unwrap();
        g.order_certificate().verify_admitted(&mut b).unwrap();
        let subject = Permutation::identity(3);
        g.contains_admitted(&subject, &mut b).unwrap();
        let r = call(
            json!({"op":"membership","degree":3,"generators":generators(3),"subject":[0,1,2]}),
            json!({"max_work":b.usage().work.to_string()}),
        );
        assert_eq!(r["reason"], "group_work_budget");
        assert!(r.get("certificate").is_none());
    }
    #[test]
    fn producer_orbit_replay_uses_the_shared_budget() {
        let mut b = GroupBudget::new(GroupLimits::default());
        OrbitCertificate::produce_admitted(native_generators(3), 3, 0, &mut b).unwrap();
        let r = call(
            json!({"op":"orbit","degree":3,"generators":generators(3),"point":0}),
            json!({"max_work":b.usage().work.to_string()}),
        );
        assert_eq!(r["reason"], "group_work_budget");
        assert!(r.get("certificate").is_none());
    }
    #[test]
    fn producer_stabilizer_replay_uses_the_shared_budget() {
        let mut b = GroupBudget::new(GroupLimits::default());
        let g =
            PermutationGroup::from_generators_admitted(native_generators(3), 3, &mut b).unwrap();
        g.order_certificate().verify_admitted(&mut b).unwrap();
        g.orbit_stabilizer_admitted(0, &mut b).unwrap();
        let r = call(
            json!({"op":"stabilizer","degree":3,"generators":generators(3),"point":0}),
            json!({"max_work":b.usage().work.to_string()}),
        );
        assert_eq!(r["reason"], "group_work_budget");
        assert!(r.get("certificate").is_none());
    }
    #[test]
    fn input_profiles_and_action_seed_classes_are_explicit() {
        for limits in [
            json!({"typo":1}),
            json!({"max_work":1}),
            json!({"max_wire_items":"1"}),
        ] {
            assert_eq!(call(order_operation(3), limits)["status"], "error");
        }
        for limits in [
            json!({"max_work":"-1"}),
            json!({"max_work":"18446744073709551616"}),
        ] {
            assert_eq!(call(order_operation(3), limits)["status"], "invalid");
        }
        for degree in [0, 1, 3] {
            assert_eq!(
                call(
                    json!({"op":"orbit","degree":degree,"generators":[],"point":degree}),
                    json!({})
                )["status"],
                "invalid"
            );
        }
        assert_eq!(
            call(
                json!({"op":"order","degree":3,"generators":[[0,0,2]]}),
                json!({})
            )["status"],
            "invalid"
        );
        for max_work in ["+1".to_owned(), format!("{}1", "0".repeat(20))] {
            assert_eq!(
                call(order_operation(3), json!({"max_work":max_work}))["status"],
                "invalid"
            );
        }
        let capabilities = call(json!({"op":"capabilities"}), json!({}));
        assert_eq!(capabilities["status"], "ok");
        assert_eq!(capabilities["certificate_schema"], CERTIFICATE_SCHEMA);
    }
    #[test]
    fn scalar_codec_boundaries_do_not_allocate_large_vectors() {
        assert_eq!(signed_code(&i64::MIN.to_string()).unwrap(), i64::MIN);
        assert_eq!(signed_code(&i64::MAX.to_string()).unwrap(), i64::MAX);
        assert!(signed_code(&format!("{}1", "0".repeat(20))).is_err());
        assert_eq!(order_value(&u128::MAX.to_string()).unwrap(), u128::MAX);
        assert!(order_value(&format!("{}1", "0".repeat(39))).is_err());
        require_schema(CERTIFICATE_SCHEMA).unwrap();
        assert!(require_schema("unknown").is_err());
        assert!(!wire_addressable(u64::MAX));
        assert!(wire_addressable(0));
        assert_eq!(decode_residual_point(2, 2, None).unwrap(), usize::MAX);
        assert_eq!(decode_residual_point(1, 2, Some(7)).unwrap(), 7);
        assert!(decode_residual_point(1, 2, None).is_err());
        assert!(decode_residual_point(2, 2, Some(7)).is_err());
        let limits = Limits::default();
        let mut wire = WireBudget {
            limits: &limits,
            usage: WireUsage::default(),
        };
        let before = (wire.usage.items, wire.usage.bytes);
        assert!(wire.charge(u64::MAX, 0).is_err());
        assert_eq!((wire.usage.items, wire.usage.bytes), before);
    }
    #[test]
    fn subject_binding_compares_actual_permutations_and_degrees() {
        let identity = Permutation::identity(3);
        let cycle = Permutation::from_cycles(&[vec![0, 1, 2]], 3).unwrap();
        assert!(require_equal_subject(&identity, &cycle).is_err());
        require_equal_subject(&identity, &identity).unwrap();
        assert!(require_equal_degree(identity.len(), 4).is_err());
        require_equal_degree(identity.len(), 3).unwrap();
        let generators = generators(3);
        let source = Statement {
            kind: "orbit",
            degree: 3,
            original_generators: &generators,
            subject: None,
            point: Some(0),
            prime: None,
            subgroup_generators: None,
            other_degree: None,
            other_generators: None,
            max_cosets: None,
        };
        let other = Statement {
            kind: "orbit",
            degree: 3,
            original_generators: &generators,
            subject: None,
            point: Some(1),
            prime: None,
            subgroup_generators: None,
            other_degree: None,
            other_generators: None,
            max_cosets: None,
        };
        assert!(require_statement(&source, &other).is_err());
        require_statement(&source, &source).unwrap();
    }
    #[test]
    fn degree_profile_also_bounds_converted_subjects() {
        let r = call(
            json!({"op":"membership","degree":0,"generators":[],"subject":[0,1,2]}),
            json!({"max_degree":0}),
        );
        assert_eq!(r["reason"], "group_degree_budget");
        assert!(r.get("certificate").is_none());
    }
    #[test]
    fn direct_abelianness_round_trips_without_order_or_native_products() {
        for (degree, generators, abelian) in [
            (0, json!([]), true),
            (1, json!([[0]]), true),
            (3, json!([[1, 2, 0], [2, 0, 1]]), true),
            (3, json!([[1, 0, 2], [0, 2, 1]]), false),
            (
                129,
                json!([
                    (0..129).collect::<Vec<u32>>(),
                    (0..129).map(|i| (i + 1) % 129).collect::<Vec<u32>>()
                ]),
                true,
            ),
        ] {
            let operation = json!({"op":"abelianness","degree":degree,"generators":generators});
            let r = receipt(operation);
            assert_eq!(r["abelian"], abelian);
            assert_eq!(
                r["certificate"]["claim"]["data"]["original_generators"],
                generators
            );
            assert!(r.get("order").is_none());
            for counter in ["images", "word_codes", "nodes"] {
                assert_eq!(r["native_usage"][counter], "0");
            }
            let checked = replay(&r, json!({}));
            assert_eq!(checked["status"], "verified");
            assert_eq!(checked["abelian"], abelian);
            assert_eq!(checked["source_sha256"], r["source_sha256"]);
            assert_eq!(checked["certificate_sha256"], r["certificate_sha256"]);
        }
    }
    #[test]
    fn direct_abelianness_admits_publication_and_imported_replay() {
        let operation = json!({"op":"abelianness","degree":0,"generators":[]});
        let r = call(operation.clone(), json!({"max_work":"1"}));
        assert_eq!(r["status"], "unknown");
        assert!(r.get("certificate").is_none());
        let valid = receipt(operation);
        let r = replay(&valid, json!({"max_work":"0"}));
        assert_eq!(r["reason"], "group_work_budget");
        assert!(r.get("certificate").is_none());
        let r = call(
            json!({"op":"abelianness","degree":3,"generators":[[1,0,2],[0,2,1]]}),
            json!({"max_images":"0","max_nodes":"0","max_word_codes":"0"}),
        );
        assert_eq!(r["status"], "certified");
        assert_eq!(r["abelian"], false);
    }
    #[test]
    fn direct_abelianness_preserves_source_and_rejects_inconsistent_actions() {
        let a = receipt(json!({"op":"abelianness","degree":3,"generators":[[1,0,2],[0,2,1]]}));
        let b =
            receipt(json!({"op":"abelianness","degree":3,"generators":[[0,2,1],[1,0,2],[1,0,2]]}));
        assert_eq!(a["abelian"], b["abelian"]);
        assert_ne!(a["source_sha256"], b["source_sha256"]);
        let r = call(
            json!({"op":"abelianness","degree":3,"generators":[[0],[0,1,2]]}),
            json!({}),
        );
        assert_eq!(r["status"], "invalid");
        assert!(r.get("certificate").is_none());
    }
    #[test]
    fn cayley_tables_are_projected_decoded_and_rechecked() {
        for (n, size) in [(0, 1), (1, 1), (3, 6), (4, 24), (5, 120)] {
            let r = receipt(json!({"op":"cayley_table","degree":n,"generators":generators(n)}));
            assert_eq!(r["order"], size.to_string());
            let table = r["certificate"]["claim"]["data"]["table"]
                .as_array()
                .unwrap();
            assert_eq!(table.len(), size);
            assert!(
                table
                    .iter()
                    .all(|row| row.as_array().unwrap().len() == size)
            );
            let checked = replay(&r, json!({}));
            assert_eq!(checked["status"], "verified");
            assert_eq!(checked["source_sha256"], r["source_sha256"]);
            assert_eq!(checked["certificate_sha256"], r["certificate_sha256"]);
        }
    }
    #[test]
    fn cyclic_table_above_legacy_bound_crosses_the_wire() {
        let n = 129u32;
        let source = vec![(0..n).map(|i| (i + 1) % n).collect::<Vec<_>>()];
        let r = receipt(json!({"op":"cayley_table","degree":n,"generators":source}));
        assert_eq!(r["order"], "129");
        assert_eq!(
            r["certificate"]["claim"]["data"]["elements"]
                .as_array()
                .unwrap()
                .len(),
            129
        );
        assert_eq!(replay(&r, json!({}))["status"], "verified");
    }
    #[test]
    fn cosets_bind_both_ordered_generator_sources() {
        let source = generators(4);
        let subgroup = json!([[0, 2, 1, 3], [0, 1, 3, 2]]);
        let r = receipt(
            json!({"op":"cosets","degree":4,"generators":source,"subgroup_generators":subgroup}),
        );
        assert_eq!(r["group_order"], "24");
        assert_eq!(r["subgroup_order"], "6");
        assert_eq!(r["coset_count"], "4");
        assert_eq!(
            r["certificate"]["claim"]["data"]["group_order"]["original_generators"],
            json!(source)
        );
        assert_eq!(
            r["certificate"]["claim"]["data"]["subgroup_order"]["original_generators"],
            subgroup
        );
        let checked = replay(&r, json!({}));
        assert_eq!(checked["status"], "verified");
        assert_eq!(checked["source_sha256"], r["source_sha256"]);
        assert_eq!(checked["certificate_sha256"], r["certificate_sha256"]);
        let other =
            receipt(json!({"op":"cosets","degree":4,"generators":source,"subgroup_generators":[]}));
        assert_eq!(other["coset_count"], "24");
        assert_ne!(other["source_sha256"], r["source_sha256"]);
        let duplicate = receipt(
            json!({"op":"cosets","degree":4,"generators":source,"subgroup_generators":[[0,1,3,2],[0,2,1,3],[0,2,1,3]]}),
        );
        assert_eq!(duplicate["coset_count"], "4");
        assert_ne!(duplicate["source_sha256"], r["source_sha256"]);
    }
    #[test]
    fn table_and_coset_refusals_publish_no_claim() {
        for op in [
            json!({"op":"cayley_table","degree":3,"generators":generators(3)}),
            json!({"op":"cosets","degree":3,"generators":generators(3),"subgroup_generators":[]}),
        ] {
            for limits in [
                json!({"max_elements":5}),
                json!({"max_work":"0"}),
                json!({"max_wire_items":0}),
                json!({"max_wire_bytes":0}),
            ] {
                let r = call(op.clone(), limits);
                assert_eq!(r["status"], "unknown");
                assert!(r.get("certificate").is_none());
                assert!(r.get("claim").is_none());
            }
            let valid = receipt(op);
            assert_eq!(
                replay(&valid, json!({"max_elements":0}))["reason"],
                "group_element_budget"
            );
            assert_eq!(
                replay(&valid, json!({"max_work":"0"}))["reason"],
                "group_work_budget"
            );
        }
        let nonnested = call(
            json!({"op":"cosets","degree":3,"generators":[[1,0,2]],"subgroup_generators":[[0,2,1]]}),
            json!({}),
        );
        assert_eq!(nonnested["status"], "invalid");
        assert!(nonnested.get("certificate").is_none());
    }
    #[test]
    fn legacy_empty_order_source_and_receipt_hashes_remain_unchanged() {
        let r = receipt(order_operation(0));
        assert_eq!(
            r["source_sha256"],
            "eddfbfb60496f5e86c6ec79e6c2106220f58a67a0dd53cfbdc2e8e81192f4951"
        );
        assert_eq!(
            r["certificate_sha256"],
            "0f657e35a480870b8871883631199091006e4fe9390ffea6427f35374231cd52"
        );
        let r = call(order_operation(8), json!({"max_elements":0}));
        assert_eq!(r["status"], "certified");
        assert_eq!(r["order"], "40320");
    }
    #[test]
    fn matrix_shape_and_two_source_statements_are_explicit() {
        require_square_rows(&[vec![0]], 1).unwrap();
        require_square_rows(&[], 0).unwrap();
        assert!(require_square_rows(&[vec![]], 1).is_err());
        let source = generators(3);
        let empty: Vec<Vec<u32>> = vec![];
        let a = Statement {
            kind: "cosets",
            degree: 3,
            original_generators: &source,
            subject: None,
            point: None,
            prime: None,
            subgroup_generators: Some(&empty),
            other_degree: None,
            other_generators: None,
            max_cosets: None,
        };
        let b = Statement {
            kind: "cosets",
            degree: 3,
            original_generators: &source,
            subject: None,
            point: None,
            prime: None,
            subgroup_generators: Some(&source),
            other_degree: None,
            other_generators: None,
            max_cosets: None,
        };
        assert!(require_statement(&a, &b).is_err());
        require_statement(&a, &a).unwrap();
    }
    #[test]
    fn table_and_coset_publication_spends_native_replay_budget() {
        for cosets in [false, true] {
            let mut measured = GroupBudget::new(GroupLimits::default());
            let ambient =
                PermutationGroup::from_generators_admitted(native_generators(3), 3, &mut measured)
                    .unwrap();
            let operation = if cosets {
                let subgroup =
                    PermutationGroup::from_generators_admitted(vec![], 3, &mut measured).unwrap();
                ambient
                    .cosets_admitted(&subgroup, 10_000, &mut measured)
                    .unwrap();
                json!({"op":"cosets","degree":3,"generators":generators(3),"subgroup_generators":[]})
            } else {
                ambient
                    .cayley_table_admitted(10_000, &mut measured)
                    .unwrap();
                json!({"op":"cayley_table","degree":3,"generators":generators(3)})
            };
            let r = call(
                operation,
                json!({"max_work":measured.usage().work.to_string()}),
            );
            assert_eq!(r["reason"], "group_work_budget", "{r}");
            assert!(r.get("certificate").is_none());
            assert!(r.get("claim").is_none());
        }
    }
    #[test]
    fn derived_subgroup_receipts_cross_the_wire_and_bind_the_source() {
        for n in 0..=4 {
            let r = receipt(json!({"op":"derived_subgroup","degree":n,"generators":generators(n)}));
            assert_eq!(
                r["derived_order"],
                match n {
                    0..=2 => "1",
                    3 => "3",
                    _ => "12",
                }
            );
            assert_eq!(
                r["certificate"]["claim"]["data"]["group_order"]["original_generators"],
                json!(generators(n))
            );
            let checked = replay(&r, json!({}));
            assert_eq!(checked["status"], "verified");
            assert_eq!(checked["source_sha256"], r["source_sha256"]);
            assert_eq!(checked["certificate_sha256"], r["certificate_sha256"]);
        }
        let cyclic =
            receipt(json!({"op":"derived_subgroup","degree":7,"generators":[[1,2,3,4,5,6,0]]}));
        assert_eq!(cyclic["derived_order"], "1");
        assert_eq!(replay(&cyclic, json!({}))["status"], "verified");
        let original =
            receipt(json!({"op":"derived_subgroup","degree":3,"generators":generators(3)}));
        let mut reordered = generators(3);
        reordered.reverse();
        reordered.push(reordered[0].clone());
        let changed = receipt(json!({"op":"derived_subgroup","degree":3,"generators":reordered}));
        assert_eq!(changed["derived_order"], original["derived_order"]);
        assert_ne!(changed["source_sha256"], original["source_sha256"]);
    }
    #[test]
    fn derived_subgroup_refusals_and_imports_spend_admission_without_claims() {
        let operation = json!({"op":"derived_subgroup","degree":3,"generators":generators(3)});
        let valid = receipt(operation.clone());
        for limits in [
            json!({"max_elements":5}),
            json!({"max_work":"0"}),
            json!({"max_nodes":"0"}),
            json!({"max_wire_items":0}),
            json!({"max_wire_bytes":0}),
        ] {
            let r = call(operation.clone(), limits);
            assert_eq!(r["status"], "unknown", "{r}");
            assert!(r.get("certificate").is_none());
            assert!(r.get("claim").is_none());
        }
        assert_eq!(
            replay(&valid, json!({"max_elements":0}))["reason"],
            "group_element_budget"
        );
        assert_eq!(
            replay(&valid, json!({"max_work":"0"}))["reason"],
            "group_work_budget"
        );
        let invalid = call(
            json!({"op":"derived_subgroup","degree":3,"generators":[[0]]}),
            json!({}),
        );
        assert_eq!(invalid["status"], "invalid");
        assert!(invalid.get("certificate").is_none());
    }
    #[test]
    fn derived_subgroup_publication_spends_independently_measured_replay_budget() {
        let mut measured = GroupBudget::new(GroupLimits::default());
        let group =
            PermutationGroup::from_generators_admitted(native_generators(3), 3, &mut measured)
                .unwrap();
        group
            .derived_subgroup_admitted(10_000, &mut measured)
            .unwrap();
        let r = call(
            json!({"op":"derived_subgroup","degree":3,"generators":generators(3)}),
            json!({"max_work":measured.usage().work.to_string()}),
        );
        assert_eq!(r["reason"], "group_work_budget", "{r}");
        assert!(r.get("certificate").is_none());
        assert!(r.get("claim").is_none());
    }
    #[test]
    fn center_receipts_cross_the_wire_and_bind_the_source() {
        for n in 0..=5 {
            let r = receipt(json!({"op":"center","degree":n,"generators":generators(n)}));
            assert_eq!(r["center_order"], if n == 2 { "2" } else { "1" });
            assert_eq!(
                r["certificate"]["claim"]["data"]["group_order"]["original_generators"],
                json!(generators(n))
            );
            let checked = replay(&r, json!({}));
            assert_eq!(checked["status"], "verified");
            assert_eq!(checked["source_sha256"], r["source_sha256"]);
            assert_eq!(checked["certificate_sha256"], r["certificate_sha256"]);
        }
        let cyclic = receipt(json!({"op":"center","degree":7,"generators":[[1,2,3,4,5,6,0]]}));
        assert_eq!(cyclic["center_order"], "7");
        assert_eq!(replay(&cyclic, json!({}))["status"], "verified");
        let original = receipt(json!({"op":"center","degree":3,"generators":generators(3)}));
        let mut reordered = generators(3);
        reordered.reverse();
        reordered.push(reordered[0].clone());
        let changed = receipt(json!({"op":"center","degree":3,"generators":reordered}));
        assert_eq!(changed["center_order"], original["center_order"]);
        assert_ne!(changed["source_sha256"], original["source_sha256"]);
    }
    #[test]
    fn center_refusals_and_imports_spend_admission_without_claims() {
        let operation = json!({"op":"center","degree":3,"generators":generators(3)});
        let valid = receipt(operation.clone());
        for limits in [
            json!({"max_elements":5}),
            json!({"max_work":"0"}),
            json!({"max_nodes":"0"}),
            json!({"max_wire_items":0}),
            json!({"max_wire_bytes":0}),
        ] {
            let r = call(operation.clone(), limits);
            assert_eq!(r["status"], "unknown", "{r}");
            assert!(r.get("certificate").is_none());
            assert!(r.get("claim").is_none());
        }
        assert_eq!(
            replay(&valid, json!({"max_elements":0}))["reason"],
            "group_element_budget"
        );
        assert_eq!(
            replay(&valid, json!({"max_work":"0"}))["reason"],
            "group_work_budget"
        );
        let invalid = call(
            json!({"op":"center","degree":3,"generators":[[0]]}),
            json!({}),
        );
        assert_eq!(invalid["status"], "invalid");
        assert!(invalid.get("certificate").is_none());
    }
    #[test]
    fn center_publication_spends_independently_measured_replay_budget() {
        let mut measured = GroupBudget::new(GroupLimits::default());
        let group =
            PermutationGroup::from_generators_admitted(native_generators(3), 3, &mut measured)
                .unwrap();
        group.center_admitted(10_000, &mut measured).unwrap();
        let r = call(
            json!({"op":"center","degree":3,"generators":generators(3)}),
            json!({"max_work":measured.usage().work.to_string()}),
        );
        assert_eq!(r["reason"], "group_work_budget", "{r}");
        assert!(r.get("certificate").is_none());
        assert!(r.get("claim").is_none());
    }
    #[test]
    fn conjugacy_receipts_bind_complete_source_and_replay() {
        for (n, count) in [(0, 1), (1, 1), (2, 2), (3, 3), (4, 5), (5, 7)] {
            let r =
                receipt(json!({"op":"conjugacy_classes","degree":n,"generators":generators(n)}));
            assert_eq!(r["class_count"], count.to_string());
            assert_eq!(
                r["certificate"]["claim"]["data"]["group_order"]["original_generators"],
                json!(generators(n))
            );
            let checked = replay(&r, json!({}));
            assert_eq!(checked["status"], "verified");
            assert_eq!(checked["source_sha256"], r["source_sha256"]);
            assert_eq!(checked["certificate_sha256"], r["certificate_sha256"]);
        }
        let original =
            receipt(json!({"op":"conjugacy_classes","degree":3,"generators":generators(3)}));
        let mut reordered = generators(3);
        reordered.reverse();
        reordered.push(reordered[0].clone());
        let changed = receipt(json!({"op":"conjugacy_classes","degree":3,"generators":reordered}));
        assert_eq!(changed["class_count"], original["class_count"]);
        assert_ne!(changed["source_sha256"], original["source_sha256"]);
    }
    #[test]
    fn conjugacy_refusals_publish_no_claim_and_imports_share_limits() {
        let operation = json!({"op":"conjugacy_classes","degree":3,"generators":generators(3)});
        let valid = receipt(operation.clone());
        for limits in [
            json!({"max_elements":5}),
            json!({"max_work":"0"}),
            json!({"max_nodes":"0"}),
            json!({"max_wire_items":0}),
            json!({"max_wire_bytes":0}),
        ] {
            let r = call(operation.clone(), limits);
            assert_eq!(r["status"], "unknown", "{r}");
            assert!(r.get("certificate").is_none());
            assert!(r.get("claim").is_none());
        }
        assert_eq!(
            replay(&valid, json!({"max_elements":0}))["reason"],
            "group_element_budget"
        );
        assert_eq!(
            replay(&valid, json!({"max_work":"0"}))["reason"],
            "group_work_budget"
        );
        let invalid = call(
            json!({"op":"conjugacy_classes","degree":3,"generators":[[0]]}),
            json!({}),
        );
        assert_eq!(invalid["status"], "invalid");
        assert!(invalid.get("certificate").is_none());
    }
    #[test]
    fn conjugacy_publication_replays_after_wire_conversion() {
        let mut measured = GroupBudget::new(GroupLimits::default());
        let group =
            PermutationGroup::from_generators_admitted(native_generators(3), 3, &mut measured)
                .unwrap();
        group
            .conjugacy_classes_admitted(10_000, &mut measured)
            .unwrap();
        let r = call(
            json!({"op":"conjugacy_classes","degree":3,"generators":generators(3)}),
            json!({"max_work":measured.usage().work.to_string()}),
        );
        assert_eq!(r["reason"], "group_work_budget", "{r}");
        assert!(r.get("certificate").is_none());
        assert!(r.get("claim").is_none());
    }
    #[test]
    fn conjugacy_volume_counts_all_members_across_classes() {
        let limits = Limits {
            max_elements: 3,
            ..Limits::default()
        };
        let wire = WireBudget {
            limits: &limits,
            usage: WireUsage::default(),
        };
        assert_eq!(
            wire.class_volume(&[vec![0u8, 1], vec![2, 3]]),
            Err(limited("group_element_budget"))
        );
        wire.class_volume(&[vec![0u8, 1], vec![2]]).unwrap();
    }
    #[test]
    fn normality_and_quotient_receipts_cross_the_wire_and_bind_both_sources() {
        for degree in 0..=4 {
            for op in ["normality", "quotient_order"] {
                let r = receipt(
                    json!({"op":op,"degree":degree,"generators":generators(degree),"subgroup_generators":[]}),
                );
                if op == "normality" {
                    assert_eq!(r["normal"], true);
                } else {
                    assert_eq!(
                        r["quotient_order"],
                        (1..=u128::from(degree)).product::<u128>().to_string()
                    );
                }
                let checked = replay(&r, json!({}));
                assert_eq!(checked["status"], "verified");
                assert_eq!(checked["source_sha256"], r["source_sha256"]);
                assert_eq!(checked["certificate_sha256"], r["certificate_sha256"]);
            }
        }
        for (subgroup, normal) in [(json!([[1, 2, 0]]), true), (json!([[1, 0, 2]]), false)] {
            let r = receipt(
                json!({"op":"normality","degree":3,"generators":generators(3),"subgroup_generators":subgroup}),
            );
            assert_eq!(r["normal"], normal);
            assert_eq!(replay(&r, json!({}))["status"], "verified");
        }
        for op in ["normality", "quotient_order"] {
            let r = receipt(
                json!({"op":op,"degree":3,"generators":generators(3),"subgroup_generators":[[1,2,0]]}),
            );
            let mut reordered = generators(3);
            reordered.reverse();
            let changed = receipt(
                json!({"op":op,"degree":3,"generators":reordered,"subgroup_generators":[[1,2,0],[1,2,0]]}),
            );
            assert_ne!(r["source_sha256"], changed["source_sha256"]);
            assert_eq!(replay(&changed, json!({}))["status"], "verified");
        }
    }
    #[test]
    fn normality_and_quotient_refusals_and_imports_return_no_claim() {
        for op in ["normality", "quotient_order"] {
            let operation = json!({"op":op,"degree":3,"generators":generators(3),"subgroup_generators":[[1,2,0]]});
            let valid = receipt(operation.clone());
            for limits in [
                json!({"max_elements":5}),
                json!({"max_work":"0"}),
                json!({"max_nodes":"0"}),
                json!({"max_wire_items":0}),
                json!({"max_wire_bytes":0}),
            ] {
                let r = call(operation.clone(), limits);
                assert_eq!(r["status"], "unknown", "{r}");
                assert!(r.get("certificate").is_none());
                assert!(r.get("claim").is_none());
            }
            for limits in [
                json!({"max_elements":0}),
                json!({"max_work":"0"}),
                json!({"max_wire_items":0}),
            ] {
                let r = replay(&valid, limits);
                assert_eq!(r["status"], "unknown", "{r}");
                assert!(r.get("certificate").is_none());
                assert!(r.get("claim").is_none());
            }
            let outside = call(
                json!({"op":op,"degree":3,"generators":[[1,0,2]],"subgroup_generators":[[1,2,0]]}),
                json!({}),
            );
            assert_eq!(outside["status"], "rejected", "{outside}");
            assert!(outside.get("certificate").is_none());
        }
        let non_normal = call(
            json!({"op":"quotient_order","degree":3,"generators":generators(3),"subgroup_generators":[[1,0,2]]}),
            json!({}),
        );
        assert_eq!(non_normal["status"], "invalid");
        assert!(non_normal.get("certificate").is_none());
    }
    #[test]
    fn normality_and_quotient_publication_spend_independent_replay_budget() {
        for op in ["normality", "quotient_order"] {
            let mut measured = GroupBudget::new(GroupLimits::default());
            let ambient =
                PermutationGroup::from_generators_admitted(native_generators(3), 3, &mut measured)
                    .unwrap();
            let subgroup = PermutationGroup::from_generators_admitted(
                vec![Permutation::from_images(vec![1, 2, 0]).unwrap()],
                3,
                &mut measured,
            )
            .unwrap();
            if op == "normality" {
                ambient
                    .is_normal_admitted(&subgroup, 10_000, &mut measured)
                    .unwrap();
            } else {
                ambient
                    .quotient_order_admitted(&subgroup, 10_000, &mut measured)
                    .unwrap();
            }
            let r = call(
                json!({"op":op,"degree":3,"generators":generators(3),"subgroup_generators":[[1,2,0]]}),
                json!({"max_work":measured.usage().work.to_string()}),
            );
            assert_eq!(r["reason"], "group_work_budget", "{r}");
            assert!(r.get("certificate").is_none());
            assert!(r.get("claim").is_none());
        }
    }
    #[test]
    fn normal_closure_receipts_cross_the_wire_and_bind_both_sources() {
        for n in 0..=4 {
            let r = receipt(
                json!({"op":"normal_closure","degree":n,"generators":generators(n),"subgroup_generators":[]}),
            );
            assert_eq!(r["closure_order"], "1");
            assert_eq!(replay(&r, json!({}))["status"], "verified");
        }
        for (subgroup, expected) in [(json!([[1, 0, 2]]), "6"), (json!([[1, 2, 0]]), "3")] {
            let r = receipt(
                json!({"op":"normal_closure","degree":3,"generators":generators(3),"subgroup_generators":subgroup}),
            );
            assert_eq!(r["closure_order"], expected);
            assert_eq!(
                r["certificate"]["claim"]["data"]["group_order"]["original_generators"],
                json!(generators(3))
            );
            assert_eq!(
                r["certificate"]["claim"]["data"]["subgroup_order"]["original_generators"],
                subgroup
            );
            let checked = replay(&r, json!({}));
            assert_eq!(checked["status"], "verified");
            assert_eq!(checked["source_sha256"], r["source_sha256"]);
            assert_eq!(checked["certificate_sha256"], r["certificate_sha256"]);
        }
        let r = receipt(
            json!({"op":"normal_closure","degree":3,"generators":generators(3),"subgroup_generators":[[1,0,2]]}),
        );
        let changed = receipt(
            json!({"op":"normal_closure","degree":3,"generators":generators(3).into_iter().rev().collect::<Vec<_>>(),"subgroup_generators":[[1,0,2],[1,0,2]]}),
        );
        assert_eq!(changed["closure_order"], r["closure_order"]);
        assert_ne!(changed["source_sha256"], r["source_sha256"]);
        assert_eq!(replay(&changed, json!({}))["status"], "verified");
    }
    #[test]
    fn normal_closure_refusals_and_imports_spend_admission_without_claims() {
        let operation = json!({"op":"normal_closure","degree":3,"generators":generators(3),"subgroup_generators":[[1,0,2]]});
        let valid = receipt(operation.clone());
        for limits in [
            json!({"max_elements":5}),
            json!({"max_work":"0"}),
            json!({"max_nodes":"0"}),
            json!({"max_wire_items":0}),
            json!({"max_wire_bytes":0}),
        ] {
            let r = call(operation.clone(), limits);
            assert_eq!(r["status"], "unknown", "{r}");
            assert!(r.get("certificate").is_none());
            assert!(r.get("claim").is_none());
        }
        for limits in [
            json!({"max_elements":0}),
            json!({"max_work":"0"}),
            json!({"max_wire_items":0}),
        ] {
            let r = replay(&valid, limits);
            assert_eq!(r["status"], "unknown", "{r}");
            assert!(r.get("certificate").is_none());
            assert!(r.get("claim").is_none());
        }
        let outside = call(
            json!({"op":"normal_closure","degree":3,"generators":[[1,0,2]],"subgroup_generators":[[1,2,0]]}),
            json!({}),
        );
        assert_eq!(outside["status"], "rejected");
        assert!(outside.get("certificate").is_none());
    }
    #[test]
    fn normal_closure_publication_spends_independently_measured_replay_budget() {
        let mut measured = GroupBudget::new(GroupLimits::default());
        let ambient =
            PermutationGroup::from_generators_admitted(native_generators(3), 3, &mut measured)
                .unwrap();
        let subgroup = PermutationGroup::from_generators_admitted(
            vec![Permutation::from_images(vec![1, 0, 2]).unwrap()],
            3,
            &mut measured,
        )
        .unwrap();
        ambient
            .normal_closure_admitted(&subgroup, 10_000, &mut measured)
            .unwrap();
        let r = call(
            json!({"op":"normal_closure","degree":3,"generators":generators(3),"subgroup_generators":[[1,0,2]]}),
            json!({"max_work":measured.usage().work.to_string()}),
        );
        assert_eq!(r["reason"], "group_work_budget", "{r}");
        assert!(r.get("certificate").is_none());
        assert!(r.get("claim").is_none());
    }
    #[test]
    fn sylow_receipts_bind_prime_and_ordered_sources() {
        let mut prime_sources = Vec::new();
        for (degree, prime, order, count) in [
            (3, "2", "2", "3"),
            (3, "3", "3", "1"),
            (4, "2", "8", "3"),
            (4, "3", "3", "4"),
        ] {
            let subgroup = receipt(
                json!({"op":"sylow_subgroup","degree":degree,"generators":generators(degree),"prime":prime}),
            );
            assert_eq!(subgroup["sylow_order"], order);
            assert_eq!(subgroup["prime"], prime);
            let checked = replay(&subgroup, json!({}));
            assert_eq!(checked["status"], "verified");
            assert_eq!(checked["source_sha256"], subgroup["source_sha256"]);
            assert_eq!(
                checked["certificate_sha256"],
                subgroup["certificate_sha256"]
            );
            if degree == 3 {
                prime_sources.push(subgroup["source_sha256"].clone());
            }
            let subgroup_generators =
                subgroup["certificate"]["claim"]["data"]["sylow_order"]["original_generators"]
                    .clone();
            let counted = receipt(
                json!({"op":"sylow_count","degree":degree,"generators":generators(degree),"subgroup_generators":subgroup_generators,"prime":prime}),
            );
            assert_eq!(counted["n_p"], count);
            let replayed = replay(&counted, json!({}));
            assert_eq!(replayed["status"], "verified");
            assert_eq!(replayed["source_sha256"], counted["source_sha256"]);
            assert_eq!(
                replayed["certificate_sha256"],
                counted["certificate_sha256"]
            );
        }
        assert_ne!(prime_sources[0], prime_sources[1]);
        let original = receipt(
            json!({"op":"sylow_count","degree":3,"generators":generators(3),"subgroup_generators":[[1,0,2]],"prime":"2"}),
        );
        let reordered = receipt(
            json!({"op":"sylow_count","degree":3,"generators":generators(3).into_iter().rev().collect::<Vec<_>>(),"subgroup_generators":[[1,0,2],[1,0,2]],"prime":"2"}),
        );
        assert_eq!(original["n_p"], reordered["n_p"]);
        assert_ne!(original["source_sha256"], reordered["source_sha256"]);
    }
    #[test]
    fn sylow_refusals_and_imports_spend_admission_without_claims() {
        for operation in [
            json!({"op":"sylow_subgroup","degree":3,"generators":generators(3),"prime":"2"}),
            json!({"op":"sylow_count","degree":3,"generators":generators(3),"subgroup_generators":[[1,0,2]],"prime":"2"}),
        ] {
            let valid = receipt(operation.clone());
            for limits in [
                json!({"max_elements":1}),
                json!({"max_work":"0"}),
                json!({"max_nodes":"0"}),
                json!({"max_wire_items":0}),
                json!({"max_wire_bytes":0}),
            ] {
                let refused = call(operation.clone(), limits);
                assert_eq!(refused["status"], "unknown", "{refused}");
                assert!(refused.get("certificate").is_none());
                assert!(refused.get("claim").is_none());
            }
            for limits in [
                json!({"max_elements":1}),
                json!({"max_work":"0"}),
                json!({"max_wire_items":0}),
            ] {
                let refused = replay(&valid, limits);
                assert_eq!(refused["status"], "unknown", "{refused}");
                assert!(refused.get("certificate").is_none());
                assert!(refused.get("claim").is_none());
            }
        }
        let ordinary_non_sylow = call(
            json!({"op":"sylow_count","degree":3,"generators":generators(3),"subgroup_generators":generators(3),"prime":"2"}),
            json!({}),
        );
        assert_eq!(ordinary_non_sylow["status"], "rejected");
        assert!(ordinary_non_sylow.get("certificate").is_none());
    }
    #[test]
    fn sylow_publication_spends_independently_measured_replay_budget() {
        for count in [false, true] {
            let mut measured = GroupBudget::new(GroupLimits::default());
            let ambient =
                PermutationGroup::from_generators_admitted(native_generators(3), 3, &mut measured)
                    .unwrap();
            let operation = if count {
                let subgroup = PermutationGroup::from_generators_admitted(
                    vec![Permutation::from_images(vec![1, 0, 2]).unwrap()],
                    3,
                    &mut measured,
                )
                .unwrap();
                ambient
                    .sylow_count_admitted(&subgroup, 2, 10_000, &mut measured)
                    .unwrap();
                json!({"op":"sylow_count","degree":3,"generators":generators(3),"subgroup_generators":[[1,0,2]],"prime":"2"})
            } else {
                ambient
                    .sylow_subgroup_admitted(2, 10_000, &mut measured)
                    .unwrap();
                json!({"op":"sylow_subgroup","degree":3,"generators":generators(3),"prime":"2"})
            };
            let refused = call(
                operation,
                json!({"max_work":measured.usage().work.to_string()}),
            );
            assert_eq!(refused["reason"], "group_work_budget", "{refused}");
            assert!(refused.get("certificate").is_none());
            assert!(refused.get("claim").is_none());
        }
    }
    fn invariant_operation() -> Value {
        json!({"op":"invariants","degree":3,"generators":generators(3)})
    }
    fn cyclic_six() -> Vec<Vec<u32>> {
        vec![(0..6).map(|point| (point + 1) % 6).collect()]
    }
    fn distinction_operation() -> Value {
        json!({"op":"distinguish","degree":6,"generators":cyclic_six(),"other_degree":3,"other_generators":generators(3)})
    }
    #[test]
    fn invariant_genuine_receipts_bind_independent_sources() {
        let invariant = receipt(invariant_operation());
        assert_eq!(invariant["invariants"]["order"], "6");
        assert_eq!(invariant["invariants"]["abelian"], false);
        assert_eq!(invariant["invariants"]["center_order"], "1");
        assert_eq!(invariant["invariants"]["derived_order"], "3");
        assert_eq!(
            invariant["invariants"]["element_order_counts"],
            json!([{"order":"1","count":1},{"order":"2","count":3},{"order":"3","count":2}])
        );
        assert_eq!(
            invariant["invariants"]["conjugacy_class_sizes"],
            json!(["1", "2", "3"])
        );
        let imported = replay(&invariant, json!({}));
        assert_eq!(imported["status"], "verified");
        assert_eq!(imported["source_sha256"], invariant["source_sha256"]);
        assert_eq!(
            imported["certificate_sha256"],
            invariant["certificate_sha256"]
        );
        let distinction = receipt(distinction_operation());
        assert_eq!(distinction["comparison"], "distinguished");
        assert_eq!(distinction["difference"], "abelian");
        assert_eq!(
            distinction["certificate"]["claim"]["data"]["left"]["group_order"]["degree"],
            6
        );
        assert_eq!(
            distinction["certificate"]["claim"]["data"]["right"]["group_order"]["degree"],
            3
        );
        assert_eq!(replay(&distinction, json!({}))["status"], "verified");
        let swapped = receipt(
            json!({"op":"distinguish","degree":3,"generators":generators(3),"other_degree":6,"other_generators":cyclic_six()}),
        );
        assert_ne!(distinction["source_sha256"], swapped["source_sha256"]);
        let agreement = receipt(
            json!({"op":"distinguish","degree":3,"generators":generators(3),"other_degree":3,"other_generators":[[2,1,0],[0,2,1]]}),
        );
        assert_eq!(agreement["comparison"], "invariant_agreement");
        assert!(agreement["difference"].is_null());
        assert!(agreement.get("isomorphic").is_none());
        assert_eq!(replay(&agreement, json!({}))["status"], "verified");
    }
    #[test]
    fn invariant_source_hash_preserves_order_and_multiplicity() {
        let original = receipt(invariant_operation());
        let mut reversed = generators(3);
        reversed.reverse();
        let reversed = receipt(json!({"op":"invariants","degree":3,"generators":reversed}));
        let mut repeated = generators(3);
        repeated.push(repeated[0].clone());
        let repeated = receipt(json!({"op":"invariants","degree":3,"generators":repeated}));
        for result in [&reversed, &repeated] {
            assert_eq!(result["invariants"], original["invariants"]);
            assert_ne!(result["source_sha256"], original["source_sha256"]);
            assert_eq!(replay(result, json!({}))["status"], "verified");
        }
    }
    #[test]
    fn invariant_resource_refusals_and_imports_keep_claims_absent() {
        for operation in [invariant_operation(), distinction_operation()] {
            let genuine = receipt(operation.clone());
            for limits in [
                json!({"max_work":"0"}),
                json!({"max_images":"0"}),
                json!({"max_word_codes":"0"}),
                json!({"max_nodes":"0"}),
                json!({"max_elements":0}),
                json!({"max_wire_items":0}),
                json!({"max_wire_bytes":0}),
            ] {
                for result in [
                    call(operation.clone(), limits.clone()),
                    replay(&genuine, limits),
                ] {
                    assert_eq!(result["status"], "unknown", "{result}");
                    assert!(result.get("claim").is_none(), "{result}");
                    assert!(result.get("certificate").is_none(), "{result}");
                }
            }
            assert_eq!(replay(&genuine, json!({}))["status"], "verified");
        }
    }
    #[test]
    fn invariant_publication_requires_native_replay() {
        for distinguish in [false, true] {
            let limits = Limits::default();
            let mut native = GroupBudget::new(limits.native().unwrap());
            let mut wire = WireBudget {
                limits: &limits,
                usage: WireUsage::default(),
            };
            let operation = if distinguish {
                let left = group(6, &cyclic_six(), &mut wire, &mut native).unwrap();
                let right = group(3, &generators(3), &mut wire, &mut native).unwrap();
                axeyum_cas::permgroup::distinguish_admitted(
                    &left,
                    &right,
                    limits.max_elements as usize,
                    &mut native,
                )
                .unwrap();
                distinction_operation()
            } else {
                let source = group(3, &generators(3), &mut wire, &mut native).unwrap();
                source
                    .invariants_admitted(limits.max_elements as usize, &mut native)
                    .unwrap();
                invariant_operation()
            };
            let result = call(
                operation.clone(),
                json!({"max_work":native.usage().work.to_string()}),
            );
            assert_eq!(result["status"], "unknown", "{result}");
            assert_eq!(result["reason"], "group_work_budget", "{result}");
            assert!(result.get("certificate").is_none());
            assert!(result.get("claim").is_none());
            assert_eq!(receipt(operation)["status"], "certified");
        }
    }
    fn iso_operation() -> Value {
        let other: Vec<Vec<u32>> = generators(3)
            .into_iter()
            .map(|mut images| {
                images.push(3);
                images
            })
            .collect();
        json!({"op":"isomorphism","degree":3,"generators":generators(3),
            "other_degree":4,"other_generators":other})
    }
    fn presentation_operation(max_cosets: u32) -> Value {
        json!({"op":"presentation","degree":3,"generators":generators(3),"max_cosets":max_cosets})
    }
    #[test]
    fn iso_genuine_positive_and_invariant_negative_round_trip() {
        let positive = receipt(iso_operation());
        assert_eq!(positive["result"], "isomorphic");
        let data = &positive["certificate"]["claim"]["data"];
        assert_eq!(data["left"]["degree"], 3);
        assert_eq!(data["right"]["degree"], 4);
        assert_eq!(data["image_order"]["claimed_order"], "6");
        assert_eq!(
            data["generator_images"].as_array().unwrap().len(),
            data["left"]["strong_generators"].as_array().unwrap().len()
        );
        let negative = receipt(
            json!({"op":"isomorphism","degree":6,"generators":cyclic_six(),
            "other_degree":3,"other_generators":generators(3)}),
        );
        assert_eq!(negative["result"], "not_isomorphic");
        assert_eq!(negative["reason"], "invariant_difference");
        for genuine in [positive, negative] {
            let checked = replay(&genuine, json!({}));
            assert_eq!(checked["status"], "verified", "{checked}");
            assert_eq!(checked["source_sha256"], genuine["source_sha256"]);
            assert_eq!(checked["certificate_sha256"], genuine["certificate_sha256"]);
        }
    }
    #[test]
    fn iso_native_ceiling_is_unknown_without_receipt() {
        let result = call(
            json!({"op":"isomorphism","degree":8,"generators":generators(8),
            "other_degree":8,"other_generators":generators(8)}),
            json!({}),
        );
        assert_eq!(result["status"], "unknown", "{result}");
        assert_eq!(result["reason"], "native_isomorphism_ceiling");
        assert_eq!(result["left_order"], "40320");
        assert!(result.get("certificate").is_none());
        assert!(result.get("claim").is_none());
    }
    #[test]
    fn presentation_genuine_completed_and_declined_scopes_round_trip() {
        let completed = receipt(presentation_operation(64));
        assert_eq!(completed["enumeration"], "completed");
        assert_eq!(completed["presented_order"], "6");
        let declined = receipt(presentation_operation(1));
        assert_eq!(declined["enumeration"], "declined");
        assert_eq!(declined["bound"], 1);
        assert!(declined.get("presented_order").is_none());
        let larger = receipt(presentation_operation(65));
        assert_ne!(completed["source_sha256"], larger["source_sha256"]);
        for genuine in [completed, declined] {
            let checked = replay(&genuine, json!({}));
            assert_eq!(checked["status"], "verified", "{checked}");
            assert_eq!(checked["certificate_sha256"], genuine["certificate_sha256"]);
            assert_eq!(checked["source_sha256"], genuine["source_sha256"]);
        }
    }
    #[test]
    fn iso_presentation_resource_refusals_never_publish_receipts() {
        for operation in [
            iso_operation(),
            presentation_operation(64),
            presentation_operation(1),
        ] {
            let genuine = receipt(operation.clone());
            for limits in [
                json!({"max_work":"0"}),
                json!({"max_images":"0"}),
                json!({"max_word_codes":"0"}),
                json!({"max_nodes":"0"}),
                json!({"max_wire_items":0}),
                json!({"max_wire_bytes":0}),
            ] {
                for result in [
                    call(operation.clone(), limits.clone()),
                    replay(&genuine, limits),
                ] {
                    assert_eq!(result["status"], "unknown", "{result}");
                    assert!(result.get("certificate").is_none());
                    assert!(result.get("claim").is_none());
                }
            }
        }
    }
    #[test]
    fn iso_presentation_publication_requires_additional_native_replay() {
        for operation in [
            iso_operation(),
            presentation_operation(64),
            presentation_operation(1),
        ] {
            let limits = Limits::default();
            let mut native = GroupBudget::new(limits.native().unwrap());
            let mut wire = WireBudget {
                limits: &limits,
                usage: WireUsage::default(),
            };
            let source = group(3, &generators(3), &mut wire, &mut native).unwrap();
            if operation["op"] == "isomorphism" {
                let other: Vec<Vec<u32>> = generators(3)
                    .into_iter()
                    .map(|mut images| {
                        images.push(3);
                        images
                    })
                    .collect();
                let target = group(4, &other, &mut wire, &mut native).unwrap();
                axeyum_cas::permgroup::isomorphism_admitted(
                    &source,
                    &target,
                    limits.max_elements as usize,
                    &mut native,
                )
                .unwrap();
            } else {
                source
                    .presentation_admitted(
                        operation["max_cosets"].as_u64().unwrap() as usize,
                        &mut native,
                    )
                    .unwrap();
            }
            let result = call(
                operation.clone(),
                json!({"max_work":native.usage().work.to_string()}),
            );
            assert_eq!(result["status"], "unknown", "{result}");
            assert_eq!(result["reason"], "group_work_budget");
            assert!(result.get("certificate").is_none());
            assert_eq!(receipt(operation)["status"], "certified");
        }
    }
    fn extension_images(parameters: [u32; 6]) -> Vec<Vec<u32>> {
        let action = [
            [parameters[0], parameters[1]],
            [parameters[2], parameters[3]],
        ];
        let translation = [parameters[4], parameters[5]];
        let first = (0..32)
            .map(|encoded| ((encoded % 4 + 1) % 4) + 4 * ((encoded % 16) / 4) + 16 * (encoded / 16))
            .collect();
        let second = (0..32)
            .map(|encoded| encoded % 4 + 4 * (((encoded % 16) / 4 + 1) % 4) + 16 * (encoded / 16))
            .collect();
        let third = (0..32)
            .map(|encoded| {
                let (first_coordinate, second_coordinate, parity) =
                    (encoded % 4, (encoded % 16) / 4, encoded / 16);
                (action[0][0] * first_coordinate
                    + action[0][1] * second_coordinate
                    + if parity == 1 { translation[0] } else { 0 })
                    % 4
                    + 4 * ((action[1][0] * first_coordinate
                        + action[1][1] * second_coordinate
                        + if parity == 1 { translation[1] } else { 0 })
                        % 4)
                    + 16 * (1 - parity)
            })
            .collect();
        vec![first, second, third]
    }

    #[test]
    fn iso_genuine_exhaustion_receipt_replays_complete_negative() {
        let genuine = receipt(json!({"op":"isomorphism","degree":32,
            "generators":extension_images([1,0,0,3,1,0]),"other_degree":32,
            "other_generators":extension_images([1,0,2,1,0,1])}));
        assert_eq!(genuine["result"], "not_isomorphic");
        assert_eq!(genuine["reason"], "exhausted_search");
        assert_eq!(
            genuine["certificate"]["claim"]["kind"],
            "non_isomorphism_search"
        );
        let checked = replay(&genuine, json!({}));
        assert_eq!(checked["status"], "verified", "{checked}");
        assert_eq!(checked["certificate_sha256"], genuine["certificate_sha256"]);
        let refused = replay(&genuine, json!({"max_elements":0}));
        assert_eq!(refused["status"], "unknown", "{refused}");
        assert!(refused.get("certificate").is_none());
    }
}
