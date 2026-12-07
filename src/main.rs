//! An experiment with typechecking, theorem proving, and building a full compiler stack.

#![deny(clippy::all, clippy::pedantic)]
#![allow(
    clippy::match_same_arms,
    clippy::missing_errors_doc,
    clippy::missing_panics_doc,
    clippy::similar_names,
    clippy::too_many_lines,
    clippy::unit_arg
)]

use std::collections::HashSet;
mod token;
pub use token::*;
mod sexp;
pub use sexp::*;
mod parse;
pub use parse::*;
mod syntactic;

mod semantic;
pub use semantic::*;

type Result<T> = std::result::Result<T, String>;

#[macro_export]
macro_rules! err {
    ($text:expr, $span1:expr, $span2:expr, $($fmt:tt)*) => {
        Err(format!(
            "error at {}-{}: {}\n\n{}\n\n{}",
            $span1.location($text),
            $span2.location($text),
            format!($($fmt)*),
            $span1.to_str($text),
            $span2.to_str($text),
        ))
    };
    ($text:expr, $span:expr, $($fmt:tt)*) => {
        Err(format!(
            "error at {}: {}\n\n{}",
            $span.location($text),
            format!($($fmt)*),
            $span.to_str($text),
        ))
    };
}

#[must_use]
#[derive(Clone, Copy, PartialEq)]
pub struct Span {
    lo: usize,
    hi: usize,
}

impl std::fmt::Debug for Span {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "{}-{}", self.lo, self.hi)
    }
}

impl Span {
    fn to_str(self, text: &str) -> &str {
        &text[self.lo..self.hi]
    }

    fn location(self, text: &str) -> String {
        let mut row = 1;
        let mut col = 1;
        for (i, c) in text.char_indices() {
            match (i, c) {
                (i, _) if i == self.lo => break,
                (_, '\n') => {
                    row += 1;
                    col = 1;
                }
                _ => col += 1,
            }
        }
        format!("{row}:{col}")
    }

    fn through(self, other: Span) -> Span {
        Span {
            lo: self.lo.min(other.lo),
            hi: self.hi.max(other.hi),
        }
    }
}

#[must_use]
pub struct State<'a> {
    text: &'a str,
    // parsing
    vars: Vec<(&'a str, usize)>,
    // parsing and substitution
    var_count: usize,
    // typechecking
    context: Vec<(usize, Expr)>,
}

impl State<'_> {
    pub fn new(text: &str) -> State<'_> {
        State {
            text,
            vars: Vec::new(),
            var_count: 0,
            context: Vec::new(),
        }
    }
}

fn main() -> std::process::ExitCode {
    match (|| {
        let args: Vec<_> = std::env::args().collect();
        let name = args.get(1).ok_or("usage: pass a .iz file")?;
        let text = std::fs::read_to_string(name).map_err(|_| format!("could not read {name}"))?;
        run(&text)
    })() {
        Ok(()) => std::process::ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            std::process::ExitCode::FAILURE
        }
    }
}
