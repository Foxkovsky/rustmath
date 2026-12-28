//! Pratt parser. A mark records the concrete extent of each grouped input
//! separately from the token span of the expression inside that group.

mod atoms;
mod groups;
mod infix;

use crate::{
    Diagnostic, Kind, Occurrence, Parsed, Span,
    lex::{self, Token},
    symbols,
};
use math_kernel::{Budget, Builder, Id, Interpretation, Resource, Term};
use std::sync::Arc;

type Result<T> = std::result::Result<T, Diagnostic>;

#[derive(Debug, Clone, Copy)]
struct Mark {
    item: usize,
    span: Span,
    grouped: bool,
}

struct Parser<'s, 'b> {
    input: &'s str,
    tokens: Vec<Token<'s>>,
    at: usize,
    budget: &'b mut Budget,
    builder: Builder,
    origins: Vec<Occurrence>,
    mode: Interpretation,
    depth: usize,
    bar_closes: bool,
}

/// Parse a whole formula. Delimiters, if present, must enclose all input.
pub fn parse(input: &str, mode: Interpretation, budget: &mut Budget) -> Result<Parsed> {
    let tokens = lex::tokens(input, budget)?;
    let mut p = Parser {
        input,
        tokens,
        at: 0,
        budget,
        builder: Builder::new()?,
        origins: Vec::new(),
        mode,
        depth: 0,
        bar_closes: false,
    };
    let mark = p.expression(0)?;
    if !p.peek().is_empty() {
        return Err(p.syntax("unexpected token after expression"));
    }
    let id = p.id(mark);
    p.budget.reserve(input.len())?;
    let expr = p.builder.freeze(id)?;
    Ok(Parsed {
        source: Arc::from(input),
        mode,
        expr,
        origins: p.origins.into(),
        root: mark.item,
    })
}

impl<'s> Parser<'s, '_> {
    fn token(&self) -> Token<'s> {
        self.tokens[self.at]
    }
    fn peek(&self) -> &'s str {
        self.token().raw
    }
    fn bump(&mut self) -> Token<'s> {
        let token = self.token();
        if !token.raw.is_empty() {
            self.at += 1;
        }
        token
    }
    fn end(&self) -> usize {
        self.tokens[self.at.saturating_sub(1)].span.end
    }
    fn eat(&mut self, text: &str) -> bool {
        if self.peek() != text {
            return false;
        }
        self.bump();
        true
    }
    fn require(&mut self, text: &str, hint: &'static str) -> Result<()> {
        if self.eat(text) {
            Ok(())
        } else {
            Err(self.syntax(hint))
        }
    }
    fn syntax(&self, message: &'static str) -> Diagnostic {
        Diagnostic::syntax(self.token().span, message)
    }
    fn ambiguous(&self, message: &'static str) -> Diagnostic {
        Diagnostic::new(Kind::Ambiguous, self.token().span, message)
    }
    fn id(&self, node: Mark) -> Id {
        self.origins[node.item].node
    }
    fn op(&self, node: Mark) -> Option<&str> {
        let Term::Apply { head, .. } = self.builder.term(self.id(node)).ok()? else {
            return None;
        };
        self.builder.term(*head).ok()?.as_system()
    }
    fn record(&mut self, id: Id, span: Span, head: Option<Mark>, args: &[Mark]) -> Result<Mark> {
        self.budget
            .reserve(3 * size_of::<Occurrence>() + args.len() * size_of::<usize>())?;
        let item = self.origins.len();
        self.origins.push(Occurrence {
            node: id,
            span,
            head: head.map(|h| h.item),
            children: args.iter().map(|m| m.item).collect(),
        });
        Ok(Mark {
            item,
            span,
            grouped: false,
        })
    }
    fn atom(&mut self, id: Id, span: Span) -> Result<Mark> {
        self.record(id, span, None, &[])
    }
    fn system(&mut self, name: &str, args: &[Mark], span: Span) -> Result<Mark> {
        self.budget.reserve(args.len() * size_of::<Id>())?;
        let ids = args.iter().map(|m| self.id(*m)).collect::<Vec<_>>();
        let node = self.builder.call(name, &ids, self.budget)?;
        self.record(node, span, None, args)
    }
    fn application(&mut self, head: Mark, args: &[Mark], span: Span) -> Result<Mark> {
        self.budget.reserve(args.len() * size_of::<Id>())?;
        let ids = args.iter().map(|m| self.id(*m)).collect::<Vec<_>>();
        let node = self.builder.apply(self.id(head), &ids, self.budget)?;
        self.record(node, span, Some(head), args)
    }
    fn expression(&mut self, min: u8) -> Result<Mark> {
        self.depth += 1;
        // A caller can enlarge a resource policy, but cannot grow the host stack.
        if self.depth > 128 {
            return Err(Resource::Depth.into());
        }
        self.budget.depth(self.depth)?;
        self.budget.work(1)?;
        let result = self.pratt(min);
        self.depth -= 1;
        result
    }
    fn name_group(&mut self) -> Result<&'s str> {
        self.require("{", "expected a braced name")?;
        let first = self.token().span.start;
        if !self
            .peek()
            .as_bytes()
            .first()
            .is_some_and(u8::is_ascii_alphabetic)
        {
            return Err(self.syntax("a name must begin with a letter"));
        }
        while !self.peek().is_empty() && self.peek().bytes().all(|b| b.is_ascii_alphanumeric()) {
            self.bump();
        }
        let name = &self.input[first..self.end()];
        if !name.bytes().all(|b| b.is_ascii_alphanumeric()) {
            return Err(Diagnostic::new(
                Kind::InvalidName,
                Span::new(first, self.end()),
                "use a single name without spaces",
            ));
        }
        self.require("}", "expected the end of a name")?;
        Ok(name)
    }
}
