//! Read SMT-LIB paths from stdin and emit one JSON record per file.
//! Lexical command counts include commands after exit. No solving occurs.
use std::collections::BTreeMap;
use std::fmt::Write;
use std::io;
use std::process::ExitCode;

use axeyum_smtlib::{SmtError, parse_script, read_all};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

fn inventory(text: &str, reader_only: bool) -> Value {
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
    let reader_only = match std::env::args().skip(1).collect::<Vec<_>>().as_slice() {
        [] => false,
        [flag] if flag == "--reader-only" => true,
        _ => return Err("usage: input_inventory [--reader-only] < paths.txt".into()),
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
                let mut row = inventory(&text, reader_only);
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
