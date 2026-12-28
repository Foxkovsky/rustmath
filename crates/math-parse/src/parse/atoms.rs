use super::{Diagnostic, Interpretation, Kind, Mark, Parser, Result, Span, infix::PREFIX, symbols};
use math_kernel::{Namespace, op};

/// Recognize a literal numerator and denominator without consuming
/// symbolic fractions or the following operand of an unbraced script.
fn literal_pair<'s>(tokens: &[super::Token<'s>]) -> Option<(&'s str, &'s str)> {
    fn digits<'s>(tokens: &mut &[super::Token<'s>]) -> Option<&'s str> {
        let (first, rest) = tokens.split_first()?;
        let digits = if first.raw == "{" {
            let [value, end, tail @ ..] = rest else {
                return None;
            };
            if end.raw != "}" {
                return None;
            }
            *tokens = tail;
            value.raw
        } else {
            if first.raw.len() != 1 {
                return None;
            }
            *tokens = rest;
            first.raw
        };
        (!digits.is_empty() && digits.bytes().all(|c| c.is_ascii_digit())).then_some(digits)
    }

    let t = tokens.first()?.raw;
    if t.len() == 2 && t.bytes().all(|c| c.is_ascii_digit()) {
        return Some(t.split_at(1));
    }
    let mut rest = tokens;
    Some((digits(&mut rest)?, digits(&mut rest)?))
}

impl Parser<'_, '_> {
    pub(super) fn number_ahead(&self) -> bool {
        self.peek()
            .as_bytes()
            .first()
            .is_some_and(u8::is_ascii_digit)
    }

    fn number(&mut self) -> Result<Mark> {
        let t = self.bump();
        let id = self.builder.number(t.raw, self.budget)?;
        self.atom(id, t.span)
    }

    /// In school notation the whole part and the proper fraction
    /// form one operand, including under negation or exponentiation.
    fn numeral(&mut self) -> Result<Mark> {
        let whole = self.peek();
        let n = self.number()?;
        if whole.contains('.') || !matches!(self.peek(), r"\frac" | r"\dfrac" | r"\tfrac") {
            return Ok(n);
        }
        let Some((a, d)) = literal_pair(&self.tokens[self.at + 1..]) else {
            return Ok(n);
        };
        self.budget.work((whole.len() + a.len() + d.len()) as u64)?;
        let a = a.trim_start_matches('0');
        let d = d.trim_start_matches('0');
        let proper = !a.is_empty() && (a.len(), a) < (d.len(), d);
        if self.mode != Interpretation::School
            || whole.trim_start_matches('0').is_empty()
            || !proper
        {
            return Err(self.ambiguous(r"write a mixed value with + or a product with \cdot"));
        }
        let fraction = self.fraction()?;
        self.system(
            op::ADD,
            &[n, fraction],
            Span::new(n.span.start, fraction.span.end),
        )
    }

    fn constant(&mut self, name: &str, start: usize) -> Result<Mark> {
        let id = self.builder.symbol(Namespace::System, name, self.budget)?;
        self.atom(id, Span::new(start, self.end()))
    }

    fn index(&mut self) -> Result<&str> {
        let grouped = self.eat("{");
        let index = self.bump();
        if index.raw.is_empty()
            || !index.raw.bytes().all(|c| c.is_ascii_digit())
            || (!grouped && index.raw.len() != 1)
        {
            return Err(Diagnostic::syntax(
                index.span,
                "use an integer subscript with braces for multiple digits",
            ));
        }
        if grouped {
            self.require("}", "expected end of subscript")?;
        }
        Ok(index.raw)
    }

    fn user(&mut self, name: &str, start: usize, explicit: bool) -> Result<Mark> {
        let suffixed;
        let text = if self.eat("_") {
            let sub = self.index()?;
            suffixed = format!("{name}_{sub}");
            &suffixed
        } else {
            name
        };
        let id = self.builder.user(text, self.budget)?;
        let head = self.atom(id, Span::new(start, self.end()))?;
        if self.peek() != "(" {
            if explicit {
                return Err(self.syntax("an operator needs an argument list"));
            }
            return Ok(head);
        }
        let after_letter = self.input.as_bytes()[..start]
            .last()
            .is_some_and(u8::is_ascii_alphabetic);
        if !explicit && (self.mode == Interpretation::School || after_letter) {
            return Err(self
                .ambiguous(r"write a product with \cdot or a call with \operatorname{name}(...)"));
        }
        let args = self.arguments("(", ")")?;
        self.application(head, &args, Span::new(start, self.end()))
    }

    fn named(&mut self) -> Result<Mark> {
        let t = self.bump();
        let name = self.name_group()?;
        match (t.raw, name) {
            (r"\mathbb", "R") => self.constant(op::REALS, t.span.start),
            (r"\mathbb", "Q") => self.constant(op::RATIONALS, t.span.start),
            (r"\mathbb", "Z") => self.constant(op::INTEGERS, t.span.start),
            (r"\mathbb", _) => Err(self.syntax("unsupported number set")),
            (r"\mathrm", "e") => self.constant(op::E, t.span.start),
            (r"\operatorname", "Root") => {
                self.require("(", "expected a polynomial and an open interval")?;
                let p = self.enclosed(false)?;
                self.require(",", "expected an isolating interval")?;
                let endpoints = self.arguments("(", ")")?;
                let [lo, hi] = endpoints.as_slice() else {
                    return Err(self.syntax("an isolating interval needs two endpoints"));
                };
                self.require(")", "missing end of root description")?;
                self.system(
                    op::ALGEBRAIC_ROOT,
                    &[p, *lo, *hi],
                    Span::new(t.span.start, self.end()),
                )
            }
            (r"\operatorname", "apply") => {
                let args = self.arguments("(", ")")?;
                let Some((head, args)) = args.split_first() else {
                    return Err(self.syntax("application needs a head"));
                };
                self.application(*head, args, Span::new(t.span.start, self.end()))
            }
            (r"\operatorname", _) => {
                let Some((_, op)) = symbols::NAMED.iter().find(|p| p.0 == name) else {
                    return self.user(name, t.span.start, true);
                };
                let args = self.arguments("(", ")")?;
                self.system(op, &args, Span::new(t.span.start, self.end()))
            }
            _ => self.user(name, t.span.start, false),
        }
    }

    /// Ungrouped scripts are exactly one TeX atom. Multi-digit exponents and
    /// signed values need braces so an accidental trailing factor is visible.
    pub(super) fn script(&mut self) -> Result<Mark> {
        let token = self.token();
        if token.raw == "{" {
            return self.group("{", "}");
        }
        if self.number_ahead() && token.raw.len() == 1 {
            return self.number();
        }
        if let Some(name) = symbols::letter(token.raw) {
            self.bump();
            let id = self.builder.user(name, self.budget)?;
            return self.atom(id, token.span);
        }
        if let Some(name) = symbols::constant(token.raw) {
            self.bump();
            return self.constant(name, token.span.start);
        }
        Err(self.syntax("enclose this argument or exponent in braces"))
    }

    fn fraction(&mut self) -> Result<Mark> {
        let start = self.bump().span.start;
        let t = self.token();
        // In \frac12 each digit is a distinct TeX argument.
        if t.raw.len() == 2 && t.raw.bytes().all(|c| c.is_ascii_digit()) {
            self.bump();
            let mid = t.span.start + 1;
            let a = self.builder.number(&t.raw[..1], self.budget)?;
            let b = self.builder.number(&t.raw[1..], self.budget)?;
            let n = self.atom(a, Span::new(t.span.start, mid))?;
            let d = self.atom(b, Span::new(mid, t.span.end))?;
            return self.system(op::DIV, &[n, d], Span::new(start, self.end()));
        }
        let n = self.script()?;
        let d = self.script()?;
        self.system(op::DIV, &[n, d], Span::new(start, self.end()))
    }

    fn radical(&mut self) -> Result<Mark> {
        let start = self.bump().span.start;
        let index = if self.peek() == "[" {
            Some(self.group("[", "]")?)
        } else {
            None
        };
        let arg = self.script()?;
        let span = Span::new(start, self.end());
        match index {
            Some(n) => self.system(op::ROOT, &[n, arg], span),
            None => self.system(op::SQRT, &[arg], span),
        }
    }

    fn function(&mut self, name: &str) -> Result<Mark> {
        let start = self.bump().span.start;
        let power = if self.eat("^") {
            Some(self.script()?)
        } else {
            None
        };
        if let Some(p) = power
            && matches!(name, op::SIN | op::COS | op::TAN | "Cot" | "Sec" | "Csc")
            && self.op(p) == Some(op::NEG)
        {
            return Err(Diagnostic::new(
                Kind::Ambiguous,
                p.span,
                "write an inverse function explicitly or raise the parenthesized value to a negative power",
            ));
        }
        let base = if name == op::LOG && self.eat("_") {
            Some(self.script()?)
        } else {
            None
        };
        if name == op::LOG && base.is_none() {
            return Err(self.ambiguous(r"specify the base of \log or use \ln"));
        }
        let mut args = match self.peek() {
            "(" => self.arguments("(", ")")?,
            "{" => vec![self.group("{", "}")?],
            _ => {
                let arg = self.expression(PREFIX)?;
                if self.number_ahead()
                    || symbols::letter(self.peek()).is_some()
                    || self.peek() == "("
                {
                    return Err(self.ambiguous("group the full function argument explicitly"));
                }
                vec![arg]
            }
        };
        if args.is_empty() || (!matches!(name, "Min" | "Max" | "GCD") && args.len() != 1) {
            return Err(self.syntax("wrong number of function arguments"));
        }
        if let Some(b) = base {
            args.insert(0, b);
        }
        let span = Span::new(start, self.end());
        let call = self.system(name, &args, span)?;
        match power {
            Some(p) => self.system(op::POW, &[call, p], span),
            None => Ok(call),
        }
    }

    fn pattern(&mut self) -> Result<Mark> {
        let start = self.bump().span.start;
        self.require("_", "a pattern needs a name")?;
        let argument = self.script()?;
        if self.builder.term(self.id(argument))?.as_user().is_none() {
            return Err(self.syntax("pattern binding must be a name"));
        }
        self.system(op::PATTERN, &[argument], Span::new(start, self.end()))
    }

    pub(super) fn prefix(&mut self) -> Result<Mark> {
        let t = self.token();
        if self.number_ahead() {
            return self.numeral();
        }
        if let Some(name) = symbols::letter(t.raw) {
            self.bump();
            return self.user(name, t.span.start, false);
        }
        if let Some(name) = symbols::constant(t.raw) {
            self.bump();
            return self.constant(name, t.span.start);
        }
        if let Some(name) = symbols::function(t.raw) {
            return self.function(name);
        }
        match t.raw {
            "+" | "-" | r"\neg" => {
                self.bump();
                let arg = self.expression(if t.raw == r"\neg" { 6 } else { PREFIX })?;
                if t.raw == "+" {
                    return Ok(arg);
                }
                let op = if t.raw == "-" { op::NEG } else { op::NOT };
                self.system(op, &[arg], Span::new(t.span.start, arg.span.end))
            }
            "(" => self.group("(", ")"),
            "{" => self.group("{", "}"),
            "|" | r"\lvert" => self.absolute(),
            r"\{" => {
                let args = self.arguments(r"\{", r"\}")?;
                self.system(op::SET, &args, Span::new(t.span.start, self.end()))
            }
            r"\begin" => self.environment(),
            r"\frac" | r"\dfrac" | r"\tfrac" => self.fraction(),
            r"\sqrt" => self.radical(),
            r"\mathit" | r"\operatorname" | r"\mathbb" | r"\mathrm" => self.named(),
            r"\square" => self.pattern(),
            raw if raw.starts_with('\\') => Err(Diagnostic::new(
                Kind::UnknownCommand,
                t.span,
                "unsupported LaTeX command",
            )),
            _ => Err(self.syntax("expected a mathematical expression")),
        }
    }
}
