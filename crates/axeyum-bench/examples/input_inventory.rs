//! Read SMT-LIB paths from stdin and emit one JSON record per file.
//! Lexical command counts include commands after exit. No solving occurs.
use std::collections::{BTreeMap, HashSet};
use std::fmt::Write;
use std::io;
use std::process::ExitCode;

use axeyum_ir::{Op, Sort, TermNode};
use axeyum_smtlib::{Script, ScriptCommand, SmtError, parse_script, read_all};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

// Exhaustive matches give a compilation error on inventory drift. Payloads
// (e.g. widths and symbol IDs) never enter the categorical coverage key.
macro_rules! variant {
    ($item:expr, $kind:ident, $($name:ident),+ $(,)?) => {
        match $item { $($kind::$name { .. } => stringify!($name),)+ }
    };
}

fn op_name(op: Op) -> &'static str {
    variant!(
        op,
        Op,
        Apply,
        BoolAnd,
        BoolImplies,
        BoolNot,
        BoolOr,
        BoolXor,
        Bv2Nat,
        BvAdd,
        BvAnd,
        BvAshr,
        BvComp,
        BvLshr,
        BvMul,
        BvNand,
        BvNeg,
        BvNor,
        BvNot,
        BvOr,
        BvSdiv,
        BvSge,
        BvSgt,
        BvShl,
        BvSle,
        BvSlt,
        BvSmod,
        BvSrem,
        BvSub,
        BvUdiv,
        BvUge,
        BvUgt,
        BvUle,
        BvUlt,
        BvUrem,
        BvXnor,
        BvXor,
        Concat,
        ConstArray,
        DtConstruct,
        DtSelect,
        DtTest,
        Eq,
        Exists,
        Extract,
        Forall,
        FpFromBits,
        Int2Bv,
        IntAbs,
        IntAdd,
        IntDiv,
        IntGe,
        IntGt,
        IntLe,
        IntLt,
        IntMod,
        IntMul,
        IntNeg,
        IntPow2,
        IntSub,
        IntToReal,
        Ite,
        RealAdd,
        RealDiv,
        RealGe,
        RealGt,
        RealIsInt,
        RealLe,
        RealLt,
        RealMul,
        RealNeg,
        RealSub,
        RealToInt,
        RotateLeft,
        RotateRight,
        RoundingModeFromBits,
        Select,
        SeqConcat,
        SeqEmpty,
        SeqLen,
        SeqUnit,
        SignExt,
        Store,
        ZeroExt
    )
}

/// Count distinct reachable nodes once per file and root command kind.
/// These are translated terms. No claim of executing a check or supporting
/// the source-level operator follows from an IR node.
fn typed_coverage(script: &Script) -> Value {
    let mut stack = Vec::new();
    for command in &script.commands {
        match command {
            ScriptCommand::Assert(root) => stack.push(("assert", *root)),
            ScriptCommand::CheckSatAssuming(roots) => {
                stack.extend(roots.iter().map(|&t| ("check-sat-assuming", t)));
            }
            ScriptCommand::GetValue(roots) => {
                stack.extend(roots.iter().map(|(_, t)| ("get-value", *t)));
            }
            ScriptCommand::Push(_)
            | ScriptCommand::Pop(_)
            | ScriptCommand::CheckSat
            | ScriptCommand::ResetAssertions
            | ScriptCommand::GetAssertions
            | ScriptCommand::SetLogic(_)
            | ScriptCommand::SetOption { .. }
            | ScriptCommand::GetModel
            | ScriptCommand::GetUnsatCore
            | ScriptCommand::GetProof
            | ScriptCommand::Echo(_)
            | ScriptCommand::Accepted
            | ScriptCommand::GetOption(_)
            | ScriptCommand::UnansweredOutput(_) => {}
        }
    }
    for &(root, maximize) in &script.objectives {
        stack.push((if maximize { "maximize" } else { "minimize" }, root));
    }
    let mut seen = HashSet::new();
    let mut counts = BTreeMap::new();
    while let Some((command, term)) = stack.pop() {
        if !seen.insert((command, term)) {
            continue;
        }
        let sort = variant!(
            script.arena.sort_of(term),
            Sort,
            Array,
            BitVec,
            Bool,
            Datatype,
            Float,
            Int,
            Real,
            RoundingMode,
            Seq,
            Uninterpreted
        );
        let node = script.arena.node(term);
        let operator = if let TermNode::App { op, args } = node {
            stack.extend(args.iter().map(|&child| (command, child)));
            op_name(*op)
        } else {
            variant!(
                node,
                TermNode,
                App,
                BoolConst,
                BvConst,
                IntConst,
                RealConst,
                Symbol,
                WideBvConst,
                WideIntConst
            )
        };
        *counts.entry((command, sort, operator)).or_insert(0_usize) += 1;
    }
    json!(
        counts
            .into_iter()
            .map(|((command, sort, operator), n)| (command, sort, operator, n))
            .collect::<Vec<_>>()
    )
}

fn inventory(text: &str, reader_only: bool, coverage: bool) -> Value {
    let mut logics = Vec::new();
    let mut commands = BTreeMap::new();
    let mut invalid_commands = 0;
    let forms = match read_all(text) {
        Ok(forms) => forms,
        Err(e) => return json!({"parse":"reader_error","error":e.to_string()}),
    };
    for form in &forms {
        let Some((head, args)) = form.list().and_then(<[_]>::split_first) else {
            invalid_commands += 1;
            continue;
        };
        let Some(command) = head.atom() else {
            invalid_commands += 1;
            continue;
        };
        *commands.entry(command).or_insert(0_usize) += 1;
        if command == "set-logic" {
            logics.push(match args {
                [logic] => logic.atom(),
                _ => None,
            });
        }
    }
    let mut row = json!({"commands":commands,"logics":logics,"invalid_commands":invalid_commands});
    drop(forms);
    if reader_only {
        row["parse"] = json!("reader_only");
        return row;
    }
    match parse_script(text) {
        Ok(script) => {
            row["parse"] = json!(if script.word_only_fallback.is_some() {
                "word_only"
            } else {
                "typed"
            });
            if coverage && script.word_only_fallback.is_none() {
                row["typed_coverage"] = typed_coverage(&script);
            }
            row["parser_logic"] = json!(script.logic);
            row["parser_checks"] = json!(script.check_sats);
            row["declared_status"] = json!(script.status);
        }
        Err(e) => {
            row["parse"] = json!(match &e {
                SmtError::Syntax(_) => "syntax",
                SmtError::Unsupported(_) => "unsupported",
                SmtError::Ir(_) => "term_error",
                SmtError::DeadlineExceeded(_) => "deadline",
                SmtError::ResourceLimit(_) => "resource_limit",
            });
            row["error"] = json!(e.to_string());
        }
    }
    row
}

fn main() -> Result<ExitCode, Box<dyn std::error::Error>> {
    let (reader_only, coverage) = match std::env::args().skip(1).collect::<Vec<_>>().as_slice() {
        [] => (false, false),
        [flag] if flag == "--reader-only" => (true, false),
        [flag] if flag == "--coverage" => (false, true),
        _ => return Err("usage: input_inventory [--reader-only|--coverage] < paths.txt".into()),
    };
    let mut count = 0;
    let mut unreadable = 0;
    for line in io::stdin().lines() {
        let path = line?;
        let mut row = match std::fs::read_to_string(&path) {
            Ok(text) => {
                let mut digest = String::with_capacity(64);
                for byte in Sha256::digest(text.as_bytes()) {
                    write!(digest, "{byte:02x}")?;
                }
                let mut row = inventory(&text, reader_only, coverage);
                row["sha256"] = json!(digest);
                row["bytes"] = json!(text.len());
                row
            }
            Err(e) => {
                unreadable += 1;
                json!({"parse":"unreadable","error":e.to_string()})
            }
        };
        row["path"] = json!(path);
        println!("{row}");
        count += 1;
    }
    eprintln!("{count} attempted, {unreadable} unreadable");
    Ok(if count > 0 && unreadable == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn count_shared_nodes_once_per_command_class() {
        let row = inventory(
            "(set-logic QF_UF)(declare-const a Bool)(assert a)(assert (and a a))
             (check-sat-assuming (a))(get-value (a))",
            false,
            true,
        );
        assert_eq!(
            row["typed_coverage"],
            json!([
                ["assert", "Bool", "BoolAnd", 1],
                ["assert", "Bool", "Symbol", 1],
                ["check-sat-assuming", "Bool", "Symbol", 1],
                ["get-value", "Bool", "Symbol", 1]
            ])
        );
        assert!(
            inventory("(assert missing)", false, true)
                .get("typed_coverage")
                .is_none()
        );
    }
}
