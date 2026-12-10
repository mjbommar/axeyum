//! Admitted native permutation groups with complete source-bound receipt replay.
use axeyum_cas::{
    Permutation,
    permgroup::{
        AbelianCertificate, AbelianCheckError, CayleyCheckError, CayleyTableCertificate,
        CosetCertificate, CosetCheckError, GroupBudget, GroupBuildError, GroupCheckError,
        GroupLimit, GroupLimits, GroupTableBuildError, MembershipCertificate, MembershipCheckError,
        OrbitCertificate, OrbitCheckError, OrbitStabilizerCertificate, OrderCertificate,
        PermutationGroup, abelian_admitted,
    },
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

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
    Abelianness {
        degree: u32,
        generators: Vec<Vec<u32>>,
    },
    CayleyTable {
        degree: u32,
        generators: Vec<Vec<u32>>,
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
    Abelianness(AbelianWire),
    CayleyTable(CayleyWire),
    Cosets(CosetWire),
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
struct CayleyWire {
    group_order: OrderWire,
    elements: Vec<Vec<u32>>,
    table: Vec<Vec<u32>>,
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
    fn measure_certificate(&mut self, c: &Certificate) -> Reply<()> {
        self.object()?;
        match &c.claim {
            Claim::Abelianness(a) => {
                self.object()?;
                self.measure_matrix(&a.original_generators)?;
                self.object()?;
            }
            Claim::CayleyTable(c) => {
                self.object()?;
                self.measure_order(&c.group_order)?;
                self.measure_matrix(&c.elements)?;
                self.measure_matrix(&c.table)?;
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
    subgroup_generators: Option<&'a [Vec<u32>]>,
}
impl Claim {
    fn statement(&self) -> Statement<'_> {
        match self {
            Self::Abelianness(a) => Statement {
                kind: "abelianness",
                degree: a.degree,
                original_generators: &a.original_generators,
                subject: None,
                point: None,
                subgroup_generators: None,
            },
            Self::CayleyTable(c) => Statement {
                kind: "cayley_table",
                degree: c.group_order.degree,
                original_generators: &c.group_order.original_generators,
                subject: None,
                point: None,
                subgroup_generators: None,
            },
            Self::Cosets(c) => Statement {
                kind: "cosets",
                degree: c.group_order.degree,
                original_generators: &c.group_order.original_generators,
                subject: None,
                point: None,
                subgroup_generators: Some(&c.subgroup_order.original_generators),
            },
            Self::Order(o) => Statement {
                kind: "order",
                degree: o.degree,
                original_generators: &o.original_generators,
                subject: None,
                point: None,
                subgroup_generators: None,
            },
            Self::Membership(m) => Statement {
                kind: "membership",
                degree: m.group.degree,
                original_generators: &m.group.original_generators,
                subject: Some(&m.subject),
                point: None,
                subgroup_generators: None,
            },
            Self::Orbit(o) => Statement {
                kind: "orbit",
                degree: o.degree,
                original_generators: &o.original_generators,
                subject: None,
                point: Some(o.point),
                subgroup_generators: None,
            },
            Self::OrbitStabilizer(s) => Statement {
                kind: "orbit_stabilizer",
                degree: s.group_order.degree,
                original_generators: &s.group_order.original_generators,
                subject: None,
                point: Some(s.point),
                subgroup_generators: None,
            },
        }
    }
    fn summary(&self) -> Value {
        match self {
            Self::Abelianness(a) => {
                json!({"claim":"abelianness","abelian":matches!(a.result, AbelianResult::Abelian)})
            }
            Self::CayleyTable(c) => {
                json!({"claim":"cayley_table","order":c.group_order.claimed_order})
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
    if let Some(subgroup) = statement.subgroup_generators {
        wire.measure_matrix(subgroup)?;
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
                json!({"status":"ok","operations":["capabilities","order","membership","orbit","stabilizer","abelianness","cayley_table","cosets","check"],"default_limits":Limits::default(),"certificate_schema":CERTIFICATE_SCHEMA,"points":"zero-based","orders":"u128 decimal strings; overflow is unknown","signed_word_codes":"i64 decimal strings","orbit_scope":"standalone; no group order required","admission_scope":"cumulative native work and codec payload; not heap or time quotas"}),
            );
        }
        Operation::Check { certificate } => {
            check_certificate(certificate, wire, native)?;
            return finish_certificate(certificate, false, wire);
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
                    subgroup_generators: None,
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
                    subgroup_generators: None,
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
                    subgroup_generators: Some(subgroup_generators),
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
                    subgroup_generators: None,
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
                    subgroup_generators: None,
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
                    subgroup_generators: None,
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
                    subgroup_generators: None,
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
            subgroup_generators: None,
        };
        let other = Statement {
            kind: "orbit",
            degree: 3,
            original_generators: &generators,
            subject: None,
            point: Some(1),
            subgroup_generators: None,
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
            subgroup_generators: Some(&empty),
        };
        let b = Statement {
            kind: "cosets",
            degree: 3,
            original_generators: &source,
            subject: None,
            point: None,
            subgroup_generators: Some(&source),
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
}
