use super::{Diagnostic, Kind, Mark, Parser, Result, Span};
use math_kernel::op;

impl Parser<'_, '_> {
    pub(super) fn group(&mut self, open: &str, close: &str) -> Result<Mark> {
        let start = self.token().span.start;
        self.require(open, "expected a grouped expression")?;
        let expr = self.expression(0)?;
        self.require(close, "missing or mismatched closing delimiter")?;
        Ok(Mark {
            grouped: true,
            span: Span::new(start, self.end()),
            ..expr
        })
    }

    pub(super) fn absolute(&mut self) -> Result<Mark> {
        let token = self.bump();
        self.bars += 1;
        let arg = self.expression(0)?;
        self.bars -= 1;
        self.require(
            if token.raw == "|" { "|" } else { r"\rvert" },
            "unclosed absolute value",
        )?;
        self.system(op::ABS, &[arg], Span::new(token.span.start, self.end()))
    }

    pub(super) fn arguments(&mut self, open: &str, close: &str) -> Result<Vec<Mark>> {
        self.require(open, "missing argument list")?;
        let mut args = Vec::new();
        if self.eat(close) {
            return Ok(args);
        }
        loop {
            self.budget.reserve(2 * size_of::<Mark>())?;
            args.push(self.expression(0)?);
            if self.eat(close) {
                return Ok(args);
            }
            self.require(",", "expected a comma or closing delimiter")?;
        }
    }

    pub(super) fn environment(&mut self) -> Result<Mark> {
        let start = self.bump().span.start;
        let env = self.name_group()?;
        let name = match env {
            "bmatrix" | "pmatrix" | "matrix" => op::MATRIX,
            "cases" => "System",
            _ => {
                return Err(Diagnostic::new(
                    Kind::Unsupported,
                    Span::new(start, self.end()),
                    "unsupported math environment",
                ));
            }
        };
        let mut rows = Vec::new();
        let mut width = None;
        while self.peek() != r"\end" {
            let at = self.token().span.start;
            let mut cells = vec![self.expression(0)?];
            while self.eat("&") {
                if name == "System" {
                    return Err(self.syntax("piecewise conditions need an explicit predicate"));
                }
                cells.push(self.expression(0)?);
            }
            if width.replace(cells.len()).is_some_and(|w| w != cells.len()) {
                return Err(self.syntax("matrix rows have different lengths"));
            }
            rows.push(if name == op::MATRIX {
                self.system(op::LIST, &cells, Span::new(at, self.end()))?
            } else {
                cells[0]
            });
            if !self.eat(r"\\") {
                break;
            }
        }
        if rows.is_empty() {
            return Err(self.syntax("empty math environment"));
        }
        self.require(r"\end", "missing end of math environment")?;
        if self.name_group()? != env {
            return Err(self.syntax("mismatched math environment"));
        }
        self.system(name, &rows, Span::new(start, self.end()))
    }
}
