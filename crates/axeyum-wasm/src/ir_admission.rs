//! Explicit, bounded construction accounts shared by terms and query replay.
use super::*;
#[derive(Clone, Copy, PartialEq, Eq, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
pub(super) struct ConstructionLimits {
    pub(super) native_nodes: u64,
    pub(super) depth: u32,
    pub(super) cumulative_bits: u64,
    pub(super) work: u64,
}
impl Default for ConstructionLimits {
    fn default() -> Self {
        Self {
            native_nodes: MAX_NATIVE_NODES,
            depth: MAX_DEPTH,
            cumulative_bits: MAX_BITS,
            work: MAX_WORK,
        }
    }
}
impl ConstructionLimits {
    const CEILINGS: Self = Self {
        native_nodes: 131_072,
        depth: 4096,
        cumulative_bits: 67_108_864,
        work: 10_000_000_000,
    };
    pub(super) fn validate(self) -> Result<(), Failure> {
        if self.native_nodes > Self::CEILINGS.native_nodes
            || self.depth > Self::CEILINGS.depth
            || self.cumulative_bits > Self::CEILINGS.cumulative_bits
            || self.work > Self::CEILINGS.work
        {
            return Err(input("construction limits exceed supported ceilings"));
        }
        Ok(())
    }
    pub(super) fn capabilities() -> Value {
        json!({"defaults":Self::default(),"ceilings":Self::CEILINGS,
            "semantics":"logical preconstruction accounts; independent numeric evaluation and search limits still apply"})
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn call(value: Value, query: bool) -> Value {
        serde_json::from_str(&if query {
            query_json(&value.to_string())
        } else {
            ir_json(&value.to_string())
        })
        .unwrap()
    }
    #[test]
    fn explicit_depth_accounts_apply_to_direct_build_and_original_replay() {
        let mut nodes = vec![json!({"op":"bool","value":true})];
        for index in 0..150 {
            nodes.push(json!({"op":"unary","kind":"not","arg":index}));
        }
        let default = call(json!({"op":"build","nodes":nodes}), false);
        assert_eq!(default["reason"], "ir_depth_limit");
        let admitted = call(
            json!({"op":"build","nodes":nodes,"limits":{"depth":200}}),
            false,
        );
        assert_eq!(admitted["status"], "ok", "{admitted}");
        let source =
            json!({"nodes":nodes,"construction_limits":{"depth":200},"assertions":[{"node":150}]});
        let replay = call(json!({"op":"replay","source":source,"bindings":[]}), true);
        assert_eq!(replay["status"], "verified", "{replay}");
    }
    #[test]
    fn construction_accounts_can_refuse_and_cannot_exceed_hard_ceilings() {
        for (limits, status, reason) in [
            (
                json!({"native_nodes":0}),
                "unknown",
                Some("ir_native_node_limit"),
            ),
            (
                json!({"cumulative_bits":0}),
                "unknown",
                Some("ir_cumulative_bit_limit"),
            ),
            (json!({"work":0}), "unknown", Some("ir_work_limit")),
            (json!({"depth":4097}), "error", None),
            (json!({"native_nodes":131073}), "error", None),
            (json!({"cumulative_bits":67108865}), "error", None),
            (json!({"work":10000000001_u64}), "error", None),
        ] {
            let result = call(
                json!({"op":"build","nodes":[{"op":"bool","value":true}],"limits":limits}),
                false,
            );
            assert_eq!(result["status"], status, "{result}");
            if let Some(reason) = reason {
                assert_eq!(result["reason"], reason);
            }
        }
    }
}
