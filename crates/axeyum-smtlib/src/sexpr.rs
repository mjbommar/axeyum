//! Iterative s-expression tokenizer and reader.
//!
//! Both passes are loop-based with explicit stacks, so adversarially deep
//! benchmark files cannot overflow the call stack (hard rule).

use crate::SmtError;
use std::time::Instant;

/// A parsed s-expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SExpr {
    /// An atomic token: symbol, keyword, numeral, `#x`/`#b` literal, or
    /// `"string"` (kept verbatim including quotes).
    Atom(String),
    /// A parenthesized list.
    List(Vec<SExpr>),
}

impl SExpr {
    /// The atom's text, or `None` for lists.
    pub fn atom(&self) -> Option<&str> {
        match self {
            SExpr::Atom(s) => Some(s),
            SExpr::List(_) => None,
        }
    }

    /// The list's items, or `None` for atoms.
    pub fn list(&self) -> Option<&[SExpr]> {
        match self {
            SExpr::Atom(_) => None,
            SExpr::List(items) => Some(items),
        }
    }

    /// Every node of this tree in pre-order (`self` first, then each child's
    /// subtree left to right).
    ///
    /// This exists so that "does the script mention X anywhere" scans — of
    /// which the front door runs several on *every* parsed script — can be
    /// written without native recursion. A recursive scan's depth is the
    /// source's nesting depth, which a benchmark file controls directly: a
    /// left-associated `(and (and (and …)))` or `(bvadd (bvadd …))` spine
    /// overflowed the stack and **aborted** the process, so no first-class
    /// `unknown` could be reported and a harness read the exit as a crash
    /// (the failure mode fixed in `fcc8760d`). The reader itself has always
    /// been iterative for exactly this reason; the scans over its output must
    /// be too.
    pub fn descendants(&self) -> Descendants<'_> {
        Descendants {
            pending: std::slice::from_ref(self),
            siblings: Vec::new(),
        }
    }

    /// This tree rendered back to s-expression text, one space between siblings.
    ///
    /// Round-trips through [`read_all`] up to whitespace: atoms are
    /// stored verbatim (including a string literal's quotes), so nothing is
    /// re-escaped on the way out.
    ///
    /// This exists for `(get-value (t …))`, whose SMT-LIB response echoes each
    /// *requested term as written* beside its value. Rendering the parsed
    /// [`TermId`](axeyum_ir::TermId) instead would print the IR's spelling of
    /// it — a declared `String` is a packed bit-vector by ADR-0029, so
    /// `(str.len s)` would come back as bit-vector arithmetic over a symbol the
    /// user never wrote, and a consumer diffing our output against another
    /// solver's would see a difference that is not a disagreement.
    ///
    /// Iterative for the same reason the reader is (see the module docs): the
    /// nesting depth is chosen by the input file.
    pub fn to_text(&self) -> String {
        enum Step<'a> {
            Node(&'a SExpr),
            Literal(&'a str),
        }
        let mut out = String::new();
        let mut stack = vec![Step::Node(self)];
        while let Some(step) = stack.pop() {
            match step {
                Step::Literal(text) => out.push_str(text),
                Step::Node(SExpr::Atom(text)) => out.push_str(text),
                Step::Node(SExpr::List(items)) => {
                    out.push('(');
                    stack.push(Step::Literal(")"));
                    for (i, item) in items.iter().enumerate().rev() {
                        stack.push(Step::Node(item));
                        if i > 0 {
                            stack.push(Step::Literal(" "));
                        }
                    }
                }
            }
        }
        out
    }
}

/// Pre-order iterator over an [`SExpr`] tree; see [`SExpr::descendants`].
#[derive(Debug, Clone)]
pub struct Descendants<'a> {
    pending: &'a [SExpr],
    siblings: Vec<&'a [SExpr]>,
}

impl<'a> Iterator for Descendants<'a> {
    type Item = &'a SExpr;

    fn next(&mut self) -> Option<&'a SExpr> {
        if self.pending.is_empty() {
            self.pending = self.siblings.pop()?;
        }
        let (node, rest) = self.pending.split_first()?;
        self.pending = rest;
        if let SExpr::List(items) = node
            && !items.is_empty()
        {
            // Keep a cursor into the sibling list. A short-circuiting scan
            // can now inspect the first child without copying the rest.
            if !rest.is_empty() {
                self.siblings.push(rest);
            }
            self.pending = items;
        }
        Some(node)
    }
}

/// Whether a quoted symbol's inner text must keep its pipes to stay
/// distinguishable from a non-symbol token.
///
/// True exactly when the text could not be the body of a *simple* symbol:
/// empty, or starting with a character no simple symbol may start with — an
/// ASCII digit (numeral / decimal), `#` (`#x`/`#b`/`#f` literal), `"` (string),
/// or `:` (keyword). See the call site for why the distinction is load-bearing.
fn needs_quoting(inner: &str) -> bool {
    match inner.as_bytes().first() {
        None => true,
        Some(&b) => b.is_ascii_digit() || matches!(b, b'#' | b'"' | b':'),
    }
}

/// Reads every top-level s-expression in `input`.
///
/// # Errors
///
/// Returns [`SmtError::Syntax`] on unbalanced parentheses, unterminated
/// strings/quoted symbols, or stray closing parens.
pub fn read_all(input: &str) -> Result<Vec<SExpr>, SmtError> {
    read_all_with_depth(input, None).map(|(forms, _)| forms)
}

/// Maximum source nesting is measured at list opens, after lexical classification.
pub(crate) fn read_all_with_depth(
    input: &str,
    deadline: Option<Instant>,
) -> Result<(Vec<SExpr>, usize), SmtError> {
    let Some(deadline) = deadline else {
        return read_all_with_poll(input, |_| Ok(()));
    };
    let mut next_poll = 0_usize;
    read_all_with_poll(input, |offset| {
        if offset >= next_poll {
            if Instant::now() >= deadline {
                return Err(SmtError::DeadlineExceeded("s-expression reader".to_owned()));
            }
            next_poll = offset.saturating_add(4096);
        }
        Ok(())
    })
}

// Keep token decoding and the iterative list stack in one traversal.
#[allow(clippy::too_many_lines)]
fn read_all_with_poll(
    input: &str,
    mut poll: impl FnMut(usize) -> Result<(), SmtError>,
) -> Result<(Vec<SExpr>, usize), SmtError> {
    poll(0)?;
    let mut max_depth = 0;
    let mut top = Vec::new();
    // Stack of open lists; pushes/pops instead of recursion.
    let mut stack: Vec<Vec<SExpr>> = Vec::new();
    let bytes = input.as_bytes();
    let mut i = 0usize;
    let n = bytes.len();

    let emit = |stack: &mut Vec<Vec<SExpr>>, top: &mut Vec<SExpr>, e: SExpr| {
        crate::ingest_stats::record_emitted(&e);
        if let Some(open) = stack.last_mut() {
            open.push(e);
        } else {
            top.push(e);
        }
    };

    while i < n {
        poll(i)?;
        let c = bytes[i];
        match c {
            b' ' | b'\t' | b'\r' | b'\n' => i += 1,
            b';' => {
                while i < n && !matches!(bytes[i], b'\r' | b'\n') {
                    poll(i)?;
                    i += 1;
                }
            }
            b'(' => {
                stack.push(Vec::new());
                max_depth = max_depth.max(stack.len());
                crate::ingest_stats::record_depth(stack.len());
                i += 1;
            }
            b')' => {
                let done = stack
                    .pop()
                    .ok_or_else(|| SmtError::Syntax(format!("stray ')' at byte {i}")))?;
                emit(&mut stack, &mut top, SExpr::List(done));
                i += 1;
            }
            b'"' => {
                let start = i;
                i += 1;
                loop {
                    if i >= n {
                        return Err(SmtError::Syntax(format!(
                            "unterminated string at byte {start}"
                        )));
                    }
                    poll(i)?;
                    if bytes[i] == b'"' {
                        // SMT-LIB escapes a quote by doubling it.
                        if i + 1 < n && bytes[i + 1] == b'"' {
                            i += 2;
                            continue;
                        }
                        i += 1;
                        break;
                    }
                    i += 1;
                }
                emit(
                    &mut stack,
                    &mut top,
                    SExpr::Atom(input[start..i].to_owned()),
                );
            }
            b'|' => {
                let start = i;
                i += 1;
                while i < n && bytes[i] != b'|' {
                    poll(i)?;
                    i += 1;
                }
                if i >= n {
                    return Err(SmtError::Syntax(format!(
                        "unterminated quoted symbol at byte {start}"
                    )));
                }
                i += 1;
                let inner = &input[start + 1..i - 1];
                // Normally the pipes are stripped: SMT-LIB says `|x|` and `x`
                // denote the SAME symbol whenever the inner text is a valid
                // *simple* symbol, and every downstream consumer keys on the
                // bare name.
                //
                // That equivalence does NOT hold when the inner text could not
                // have been lexed as a simple symbol at all — a numeral, a
                // decimal, a `#x`/`#b`/`#f` literal, a string, a keyword, or the
                // empty symbol. There the unquoted token is a *literal*, never a
                // symbol reference, so collapsing `|1633|` to `1633` makes a
                // declared symbol capture every occurrence of the numeral 1633.
                // Real cost: `QF_LIA/2019-cmodelsdiff` and `2019-ezsmt` declare
                // `(declare-fun |1633| () Bool)` and then assert
                // `(>= 1633 |lr2355|)`; the numeral resolved to the Bool symbol
                // and the whole file was rejected with
                // `sort mismatch: expected Int, found Bool`.
                //
                // For those tokens the pipes are KEPT, so the atom text is
                // unreachable from any unquoted token and declaration/use still
                // agree (both go through this branch). Behaviour for every
                // quotable-but-simple symbol is byte-identical to before.
                let atom = if needs_quoting(inner) {
                    input[start..i].to_owned()
                } else {
                    inner.to_owned()
                };
                emit(&mut stack, &mut top, SExpr::Atom(atom));
            }
            _ => {
                let start = i;
                while i < n
                    && !matches!(bytes[i], b' ' | b'\t' | b'\r' | b'\n' | b'(' | b')' | b';')
                {
                    poll(i)?;
                    i += 1;
                }
                emit(
                    &mut stack,
                    &mut top,
                    SExpr::Atom(input[start..i].to_owned()),
                );
            }
        }
    }
    if !stack.is_empty() {
        return Err(SmtError::Syntax(
            "unbalanced '(' at end of input".to_owned(),
        ));
    }
    crate::ingest_stats::record_top_level_forms(top.len() as u64);
    Ok((top, max_depth))
}

impl Drop for SExpr {
    /// Dismantles the tree with an explicit worklist.
    ///
    /// The compiler's generated drop glue for `SExpr::List(Vec<SExpr>)` is
    /// *recursive*: its depth is the source's nesting depth, so simply dropping
    /// a parsed script with a left-associated `(and (and (and …)))` or
    /// `(not (not (not …)))` spine overflowed the stack and **aborted** the
    /// process — after the query had already been decided. No amount of care in
    /// the walking code prevents that, because no walking code is involved.
    fn drop(&mut self) {
        let SExpr::List(items) = self else { return };
        if items.is_empty() {
            return;
        }
        let mut pending = Vec::new();
        let mut current = std::mem::take(items).into_iter();
        loop {
            if let Some(mut node) = current.next() {
                if let SExpr::List(children) = &mut node
                    && !children.is_empty()
                {
                    // Retain the existing list allocations. Descending into
                    // a last child does not need a frame for its parent.
                    let next = std::mem::take(children).into_iter();
                    if !current.as_slice().is_empty() {
                        pending.push(current);
                    }
                    current = next;
                }
            } else if let Some(next) = pending.pop() {
                current = next;
            } else {
                break;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{SExpr, SmtError, read_all, read_all_with_poll};

    #[test]
    fn reading_can_cancel_inside_long_lexemes() {
        let body = "x".repeat(8192);
        for source in [
            format!(";{body}\n(assert true)"),
            format!("\"{body}\""),
            format!("|{body}|"),
            body,
        ] {
            let result = read_all_with_poll(&source, |offset| {
                if offset == 4096 {
                    return Err(SmtError::DeadlineExceeded("test poll".to_owned()));
                }
                Ok(())
            });
            assert!(matches!(result, Err(SmtError::DeadlineExceeded(_))));
        }
    }

    #[test]
    fn comment_ends_at_either_line_break() {
        let expected = read_all("(assert false)(check-sat)").unwrap();
        for end in ["\r", "\n", "\r\n"] {
            let input = format!("; comment{end}(assert false) ; next{end}(check-sat)");
            assert_eq!(read_all(&input).unwrap(), expected);
        }
    }

    /// Builds `(not (not (not … a)))` nested `depth` deep.
    fn nested(depth: usize) -> SExpr {
        let mut e = SExpr::Atom("a".to_owned());
        for _ in 0..depth {
            e = SExpr::List(vec![SExpr::Atom("not".to_owned()), e]);
        }
        e
    }

    /// Dropping a deeply nested tree must not blow the stack.
    ///
    /// The compiler's drop glue for `List(Vec<SExpr>)` is recursive, so before
    /// [`SExpr`]'s manual [`Drop`] a parsed script with a deep spine aborted the
    /// process *after* the query had been decided. The depth is far past what
    /// any recursive frame survives on the harness's thread stack, so a
    /// regression aborts the test binary rather than failing quietly.
    #[test]
    fn dropping_a_deeply_nested_tree_does_not_overflow() {
        const DEPTH: usize = 200_000;
        drop(nested(DEPTH));
    }

    #[test]
    fn dropping_a_deep_tree_with_pending_siblings_does_not_recurse() {
        let mut tree = SExpr::Atom("a".to_owned());
        for _ in 0..200_000 {
            tree = SExpr::List(vec![tree, SExpr::Atom("sibling".to_owned())]);
        }
        drop(tree);
    }

    /// The reader is iterative, so the same depth survives parsing — and the
    /// tree it returns is dropped iteratively too.
    #[test]
    fn reading_and_dropping_deeply_nested_source_does_not_overflow() {
        const DEPTH: usize = 200_000;
        let text = format!("{}a{}", "(not ".repeat(DEPTH), ")".repeat(DEPTH));
        let read = read_all(&text).expect("balanced source");
        assert_eq!(read.len(), 1);
        // Compared structurally rather than with `==`: the derived `PartialEq`
        // is itself recursive, so it would overflow on a tree this deep.
        assert_eq!(read[0].descendants().count(), 2 * DEPTH + 1);
    }

    /// `descendants` visits the whole tree, in pre-order, without recursing.
    #[test]
    fn descendants_is_preorder_and_iterative() {
        let flat = SExpr::List(vec![
            SExpr::Atom("f".to_owned()),
            SExpr::List(vec![
                SExpr::Atom("g".to_owned()),
                SExpr::Atom("x".to_owned()),
            ]),
            SExpr::Atom("y".to_owned()),
        ]);
        let atoms: Vec<&str> = flat.descendants().filter_map(SExpr::atom).collect();
        assert_eq!(atoms, vec!["f", "g", "x", "y"]);

        let deep = nested(200_000);
        assert_eq!(deep.descendants().count(), 2 * 200_000 + 1);
    }

    /// A quoted symbol whose text is a valid *simple* symbol keeps collapsing to
    /// the bare name — SMT-LIB says `|x|` and `x` are the same symbol.
    #[test]
    fn quoted_simple_symbol_collapses_to_its_bare_name() {
        for source in [
            "|x|",
            "|lr2355|",
            "|required(ezcsp__geq(a,b))|",
            "|hello world|",
        ] {
            let read = read_all(source).expect("one quoted symbol");
            let expected = &source[1..source.len() - 1];
            assert_eq!(read[0].atom(), Some(expected), "source {source}");
        }
    }

    /// ...but a quoted symbol that could be mistaken for a literal KEEPS its
    /// pipes, so it can never capture the unquoted token.
    ///
    /// Regression: `QF_LIA/2019-cmodelsdiff` declares `|1633|` as a `Bool` and
    /// then asserts `(>= 1633 |lr2355|)`. With the pipes stripped, the numeral
    /// `1633` resolved to that `Bool` symbol and the whole benchmark was
    /// rejected with `sort mismatch: expected Int, found Bool`.
    #[test]
    fn literal_shaped_quoted_symbol_stays_distinct_from_the_literal() {
        for source in [
            "|1633|", "|0|", "|12.5|", "|#x1f|", "|\"s\"|", "|:kw|", "||",
        ] {
            let read = read_all(source).expect("one quoted symbol");
            assert_eq!(read[0].atom(), Some(source), "source {source}");
        }
        // The two tokens must not collide.
        let read = read_all("(>= 1633 |1633|)").expect("balanced");
        let atoms: Vec<&str> = read[0].descendants().filter_map(SExpr::atom).collect();
        assert_eq!(atoms, vec![">=", "1633", "|1633|"]);
    }
}
