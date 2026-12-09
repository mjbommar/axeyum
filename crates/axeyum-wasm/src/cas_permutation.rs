//! Exact native permutations with explicit degree and point-work admission.
use axeyum_cas::Permutation;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

#[derive(Debug, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
struct Limits {
    max_degree: u32,
    max_point_work: String,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            max_degree: 65_536,
            max_point_work: "1048576".into(),
        }
    }
}
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Request {
    #[serde(default)]
    limits: Limits,
    operation: Operation,
}
macro_rules! operations {
    ($( $name:ident => $wire:literal { $( $field:ident : $ty:ty ),* } ),* $(,)?) => {
        #[derive(Debug, Deserialize)]
        #[serde(tag = "op", deny_unknown_fields)]
        enum Operation { $( #[serde(rename=$wire)] $name { $( $field: $ty ),* } ),* }
        const OPERATIONS: &[&str] = &[ $( $wire ),* ];
    };
}
operations! {
    Capabilities => "capabilities" {},
    Identity => "identity" { degree: u32 },
    FromCycles => "from_cycles" { degree: u32, cycles: Vec<Vec<u32>> },
    Compose => "compose" { left: Vec<u32>, right: Vec<u32> },
    Inverse => "inverse" { input: Vec<u32> },
    Cycles => "cycles" { input: Vec<u32> },
    Order => "order" { input: Vec<u32> },
    Sign => "sign" { input: Vec<u32> },
    Apply => "apply" { input: Vec<u32>, points: Vec<u32> },
    Power => "power" { input: Vec<u32>, exponent: String },
}
type Reply<T> = Result<T, Value>;
fn invalid(detail: &str) -> Value {
    json!({"status":"invalid", "detail":detail})
}
fn limited(reason: &str) -> Value {
    json!({"status":"unknown", "reason":reason})
}
// Vec allocations may not exceed isize::MAX bytes. Include JSON projection
// and nested cycle storage, not just the smaller native image slot.
fn addressable(degree: usize) -> Reply<()> {
    let slot = size_of::<Value>()
        .max(size_of::<Vec<usize>>())
        .max(size_of::<usize>());
    if degree > isize::MAX as usize / slot {
        return Err(limited("permutation_address_space_limit"));
    }
    Ok(())
}
struct Budget<'a> {
    limits: &'a Limits,
    work: u64,
}
impl Budget<'_> {
    fn degree(&self, degree: usize) -> Reply<()> {
        if degree > self.limits.max_degree as usize {
            return Err(limited("permutation_degree_budget"));
        }
        addressable(degree)
    }
    // One nominal point visit per point of each native primitive, input
    // validation and image projection. This is not a literal CPU/heap count.
    fn charge(&mut self, work: usize) -> Reply<()> {
        self.work = self
            .work
            .checked_sub(work as u64)
            .ok_or_else(|| limited("permutation_point_work_budget"))?;
        Ok(())
    }
    fn native(&mut self, images: Vec<u32>) -> Reply<Permutation> {
        self.degree(images.len())?;
        self.charge(images.len())?;
        Permutation::from_images(images.into_iter().map(|i| i as usize).collect())
            .ok_or_else(|| invalid("images must be a bijection of 0..degree"))
    }
    fn identity(&mut self, degree: usize) -> Reply<Permutation> {
        self.degree(degree)?;
        self.charge(degree)?;
        Ok(Permutation::identity(degree))
    }
    fn compose(&mut self, left: &Permutation, right: &Permutation) -> Reply<Permutation> {
        self.charge(left.len())?;
        left.compose(right)
            .ok_or_else(|| invalid("permutation degrees differ"))
    }
    fn images(&mut self, permutation: &Permutation) -> Reply<Value> {
        self.charge(permutation.len())?;
        let images: Option<Vec<_>> = (0..permutation.len())
            .map(|i| permutation.apply(i))
            .collect();
        Ok(
            json!({"status":"computed", "images":images.ok_or_else(|| invalid("native image projection failed"))?}),
        )
    }
    fn run(&mut self, operation: Operation) -> Reply<Value> {
        Ok(match operation {
            Operation::Capabilities {} => json!({"status":"ok", "operations":OPERATIONS,
                "default_limits":Limits::default(),"composition":"left after right", "points":"zero-based",
                "order":"u128 decimal string; overflow is unknown", "power_exponent":"u64 decimal string",
                "point_work_scope":"sum of degrees per native primitive, validation and projection, plus explicit cycle/point input visits; not a heap/time cap"}),
            Operation::Identity { degree } => {
                let result = self.identity(degree as usize)?;
                self.images(&result)?
            }
            Operation::FromCycles { degree, cycles } => {
                self.degree(degree as usize)?;
                self.charge(degree as usize)?;
                self.charge(cycles.len())?;
                for cycle in &cycles {
                    self.charge(cycle.len())?;
                }
                let cycles: Vec<Vec<_>> = cycles
                    .into_iter()
                    .map(|c| c.into_iter().map(|p| p as usize).collect())
                    .collect();
                let result =
                    Permutation::from_cycles(&cycles, degree as usize).ok_or_else(|| {
                        invalid("cycles must be disjoint and every point below degree")
                    })?;
                self.images(&result)?
            }
            Operation::Compose { left, right } => {
                let left = self.native(left)?;
                let right = self.native(right)?;
                let result = self.compose(&left, &right)?;
                self.images(&result)?
            }
            Operation::Inverse { input } => {
                let input = self.native(input)?;
                self.charge(input.len())?;
                self.images(&input.inverse())?
            }
            Operation::Cycles { input } => {
                let input = self.native(input)?;
                self.charge(input.len())?;
                json!({"status":"computed", "cycles":input.cycles()})
            }
            Operation::Order { input } => {
                let input = self.native(input)?;
                self.charge(input.len())?;
                let order = input
                    .order()
                    .ok_or_else(|| limited("permutation_order_overflow"))?;
                json!({"status":"computed", "order":order.to_string()})
            }
            Operation::Sign { input } => {
                let input = self.native(input)?;
                self.charge(input.len())?;
                json!({"status":"computed", "sign":input.sign()})
            }
            Operation::Apply { input, points } => {
                let input = self.native(input)?;
                self.charge(points.len())?;
                let values: Option<Vec<_>> = points
                    .into_iter()
                    .map(|p| input.apply(p as usize))
                    .collect();
                json!({"status":"computed", "values":values.ok_or_else(|| invalid("point is outside permutation degree"))?})
            }
            Operation::Power { input, exponent } => {
                let mut exp = exponent
                    .parse::<u64>()
                    .map_err(|_| invalid("exponent must be a u64 decimal string"))?;
                let mut base = self.native(input)?;
                let mut result = self.identity(base.len())?;
                while exp != 0 {
                    if exp & 1 != 0 {
                        result = self.compose(&result, &base)?;
                    }
                    exp >>= 1;
                    if exp != 0 {
                        base = self.compose(&base, &base)?;
                    }
                }
                self.images(&result)?
            }
        })
    }
}
pub(super) fn run(request: Request) -> Value {
    let Request { limits, operation } = request;
    let result = match limits.max_point_work.parse::<u64>() {
        Ok(work) => Budget {
            limits: &limits,
            work,
        }
        .run(operation),
        Err(_) => {
            Err(json!({"status":"error", "detail":"max_point_work must be a u64 decimal string"}))
        }
    };
    let mut result = result.unwrap_or_else(|result| result);
    result["effective_limits"] = json!(limits);
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    fn call(operation: Value, limits: Value) -> Value {
        let request = json!({"op":"permutation","request":{"operation":operation,"limits":limits}});
        serde_json::from_str(&super::super::cas_json(&request.to_string())).unwrap()
    }
    #[test]
    fn native_composition_powers_cycles_and_inverses() {
        let p = json!([1, 2, 0]);
        let q = json!([1, 0, 2]);
        assert_eq!(
            call(json!({"op":"compose","left":p,"right":q}), json!({}))["images"],
            json!([2, 1, 0])
        );
        assert_eq!(
            call(json!({"op":"compose","left":q,"right":p}), json!({}))["images"],
            json!([0, 2, 1])
        );
        assert_eq!(
            call(
                json!({"op":"power","input":p,"exponent":"18446744073709551615"}),
                json!({})
            )["images"],
            json!([0, 1, 2])
        );
        assert_eq!(
            call(json!({"op":"inverse","input":p}), json!({}))["images"],
            json!([2, 0, 1])
        );
        assert_eq!(
            call(json!({"op":"cycles","input":p}), json!({}))["cycles"],
            json!([[0, 1, 2]])
        );
        assert_eq!(
            call(json!({"op":"order","input":p}), json!({}))["order"],
            "3"
        );
        assert_eq!(call(json!({"op":"sign","input":q}), json!({}))["sign"], -1);
        assert_eq!(
            call(json!({"op":"apply","input":p,"points":[2,0]}), json!({}))["values"],
            json!([0, 1])
        );
    }
    #[test]
    fn admission_has_small_positive_controls() {
        let operation = json!({"op":"identity","degree":3});
        assert_eq!(
            call(operation.clone(), json!({"max_degree":2}))["reason"],
            "permutation_degree_budget"
        );
        assert_eq!(
            call(operation.clone(), json!({"max_point_work":"5"}))["reason"],
            "permutation_point_work_budget"
        );
        assert_eq!(
            call(operation, json!({"max_degree":3,"max_point_work":"6"}))["images"],
            json!([0, 1, 2])
        );
        assert_eq!(
            call(json!({"op":"identity","degree":u32::MAX}), json!({}))["reason"],
            "permutation_degree_budget"
        );
        assert_eq!(
            call(
                json!({"op":"capabilities"}),
                json!({"max_point_work":"bad"})
            )["status"],
            "error"
        );
        assert_eq!(
            call(
                json!({"op":"capabilities"}),
                json!({"max_point_work":"18446744073709551615"})
            )["effective_limits"]["max_point_work"],
            "18446744073709551615"
        );
    }
    #[test]
    fn invalid_and_degenerate_inputs_preserve_native_semantics() {
        for operation in [
            json!({"op":"inverse","input":[0,0]}),
            json!({"op":"inverse","input":[1]}),
            json!({"op":"compose","left":[],"right":[0]}),
            json!({"op":"apply","input":[],"points":[0]}),
            json!({"op":"from_cycles","degree":2,"cycles":[[0],[0]]}),
        ] {
            assert_eq!(call(operation, json!({}))["status"], "invalid");
        }
        assert_eq!(
            call(
                json!({"op":"identity","degree":0}),
                json!({"max_degree":0,"max_point_work":"0"})
            )["images"],
            json!([])
        );
        assert_eq!(
            call(json!({"op":"order","input":[]}), json!({}))["order"],
            "1"
        );
        assert_eq!(
            call(
                json!({"op":"from_cycles","degree":3,"cycles":[[],[0,2]]}),
                json!({})
            )["images"],
            json!([2, 1, 0])
        );
        assert_eq!(
            call(
                json!({"op":"power","input":[0],"exponent":"18446744073709551616"}),
                json!({})
            )["status"],
            "invalid"
        );
    }
    #[test]
    fn target_vector_address_overflow_is_declined() {
        assert!(addressable(0).is_ok());
        assert_eq!(
            addressable(usize::MAX).unwrap_err()["reason"],
            "permutation_address_space_limit"
        );
    }
    #[test]
    fn native_order_overflow_is_a_decline() {
        let primes = [
            2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
            89, 97, 101, 103,
        ];
        let mut images = Vec::new();
        for n in primes {
            let start = images.len() as u32;
            images.extend((0..n).map(|i| start + (i + 1) % n));
        }
        assert_eq!(
            call(json!({"op":"order","input":images}), json!({}))["reason"],
            "permutation_order_overflow"
        );
    }
}
