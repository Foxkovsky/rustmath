//! Bounded LaTeX input with a separate record of source occurrences.
//! No macro expansion, host evaluation or alternate input language is used.

#![forbid(unsafe_code)]
mod diagnostic;
mod lex;
mod parse;
mod print;
mod symbols;

pub use diagnostic::{Diagnostic, Kind, Span};
pub use parse::parse;
pub use print::latex;

use math_kernel::{Edge, Expr, Id, Interpretation};
use std::sync::Arc;

/// Byte locations refer to the unmodified UTF-8 input, including delimiters.
#[derive(Clone, Debug)]
pub struct Occurrence {
    pub node: Id,
    pub span: Span,
    head: Option<usize>,
    children: Box<[usize]>,
}

impl Occurrence {
    pub fn arity(&self) -> usize {
        self.children.len()
    }
}

#[derive(Clone, Debug)]
pub struct Parsed {
    source: Arc<str>,
    mode: Interpretation,
    expr: Expr,
    origins: Arc<[Occurrence]>,
    root: usize,
}

impl Parsed {
    pub fn expr(&self) -> &Expr {
        &self.expr
    }
    pub fn into_expr(self) -> Expr {
        self.expr
    }
    pub fn source(&self) -> &str {
        &self.source
    }
    pub fn mode(&self) -> Interpretation {
        self.mode
    }

    /// Operator tokens introduced by notation can have no explicit head.
    /// Two paths can have the same term and distinct source spans.
    pub fn occurrence(&self, path: &[Edge]) -> Option<&Occurrence> {
        let mut i = self.root;
        for edge in path {
            let item = self.origins.get(i)?;
            i = match *edge {
                Edge::Head => item.head?,
                Edge::Arg(arg) => *item.children.get(arg)?,
            };
        }
        self.origins.get(i)
    }
    pub fn text(&self, path: &[Edge]) -> Option<&str> {
        self.occurrence(path)?.span.slice(self.source())
    }
    pub fn occurrences(&self) -> &[Occurrence] {
        &self.origins
    }
}
