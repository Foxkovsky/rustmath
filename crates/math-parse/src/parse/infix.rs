use super::{Diagnostic, Mark, Parser, Result, Span, symbols};
use math_kernel::op;

const REL: u8 = 6;
const PRODUCT: u8 = 20;
pub(super) const PREFIX: u8 = 25;
const POWER: u8 = 30;
const POSTFIX: u8 = 40;

fn binary(raw: &str) -> Option<(&'static str, u8)> {
    Some(match raw {
        r"\mapsto" => (op::LAMBDA, 1),
        r"\iff" | r"\Leftrightarrow" => (op::IFF, 2),
        r"\implies" | r"\Rightarrow" => (op::IMPLIES, 3),
        r"\lor" | r"\vee" => (op::OR, 4),
        r"\land" | r"\wedge" => (op::AND, 5),
        "=" => (op::EQ, REL),
        r"\ne" | r"\neq" => (op::NE, REL),
        "<" => (op::LT, REL),
        ">" => (op::GT, REL),
        r"\le" | r"\leq" | r"\leqslant" => (op::LE, REL),
        r"\ge" | r"\geq" | r"\geqslant" => (op::GE, REL),
        r"\in" => (op::IN, REL),
        "+" => (op::ADD, 10),
        "-" => (op::SUB, 10),
        r"\cdot" | r"\times" | "*" => (op::MUL, PRODUCT),
        "/" | r"\div" => (op::DIV, PRODUCT),
        _ => return None,
    })
}

impl Parser<'_, '_> {
    fn adjacent_atom(&self) -> bool {
        let raw = self.peek();
        matches!(
            raw,
            "(" | "{"
                | r"\{"
                | r"\lvert"
                | r"\frac"
                | r"\dfrac"
                | r"\tfrac"
                | r"\sqrt"
                | r"\mathit"
                | r"\mathrm"
                | r"\operatorname"
                | r"\begin"
                | r"\mathbb"
                | r"\square"
        ) || (raw == "|" && !self.bar_closes)
            || symbols::letter(raw).is_some()
            || symbols::constant(raw).is_some()
            || symbols::function(raw).is_some()
            || raw.as_bytes().first().is_some_and(u8::is_ascii_digit)
    }

    fn relations(&mut self, first: Mark) -> Result<Mark> {
        let mut before = first;
        let mut result = None;
        while let Some((name, REL)) = binary(self.peek()) {
            self.bump();
            let right = self.expression(REL + 1)?;
            let comparison = self.system(
                name,
                &[before, right],
                Span::new(before.span.start, right.span.end),
            )?;
            result = Some(match result {
                None => comparison,
                Some(prev) => self.system(
                    op::AND,
                    &[prev, comparison],
                    Span::new(first.span.start, right.span.end),
                )?,
            });
            before = right;
        }
        result.ok_or_else(|| self.syntax("expected a comparison"))
    }

    fn check_product(&self, lhs: Mark, slash: bool) -> Result<()> {
        if slash {
            return Err(
                self.ambiguous(r"group the denominator with \frac or use an explicit \cdot")
            );
        }
        if self.number_ahead()
            && self.origins[lhs.item]
                .span
                .slice(self.input)
                .is_some_and(|s| s.as_bytes().last().is_some_and(u8::is_ascii_digit))
            && !lhs.grouped
        {
            return Err(self.ambiguous("separate adjacent numeric tokens explicitly"));
        }
        Ok(())
    }

    pub(super) fn pratt(&mut self, min: u8) -> Result<Mark> {
        let mut lhs = self.prefix()?;
        let mut slash = false;
        while !self.peek().is_empty() {
            self.budget.work(1)?;
            if self.peek() == "!" && POSTFIX >= min {
                self.bump();
                if self.peek() == "!" {
                    return Err(self.ambiguous("use parentheses for repeated factorials"));
                }
                lhs = self.system(op::FACTORIAL, &[lhs], Span::new(lhs.span.start, self.end()))?;
                continue;
            }
            if self.peek() == "^" && POWER >= min {
                if !lhs.grouped && self.op(lhs) == Some(op::POW) {
                    return Err(self.ambiguous("group the repeated superscript explicitly"));
                }
                self.bump();
                let rhs = self.script()?;
                lhs = self.system(
                    op::POW,
                    &[lhs, rhs],
                    Span::new(lhs.span.start, rhs.span.end),
                )?;
                continue;
            }
            let (name, bp) = if let Some((name, bp)) = binary(self.peek()) {
                if bp < min {
                    break;
                }
                if bp == REL {
                    lhs = self.relations(lhs)?;
                    continue;
                }
                self.bump();
                slash = name == op::DIV;
                (name, bp)
            } else if PRODUCT >= min && self.adjacent_atom() {
                self.check_product(lhs, slash)?;
                (op::MUL, PRODUCT)
            } else {
                break;
            };
            let right_assoc = matches!(name, op::LAMBDA | op::IMPLIES);
            let rhs = self.expression(if right_assoc { bp } else { bp + 1 })?;
            if name == op::LAMBDA && self.builder.term(self.id(lhs))?.as_user().is_none() {
                return Err(Diagnostic::syntax(
                    lhs.span,
                    "a lambda parameter must be a name",
                ));
            }
            lhs = self.system(name, &[lhs, rhs], Span::new(lhs.span.start, rhs.span.end))?;
        }
        Ok(lhs)
    }
}
