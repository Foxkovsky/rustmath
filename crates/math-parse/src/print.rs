//! Canonical, precedence-aware LaTeX for parsed expressions.

use crate::{Diagnostic, Kind, Span, symbols};
use math_kernel::{Budget, Expr, Id, Namespace, Resource, Term, op};

type Result<T> = std::result::Result<T, Diagnostic>;

fn unsupported() -> Diagnostic {
    Diagnostic::new(
        Kind::Unsupported,
        Span::default(),
        "no canonical LaTeX notation for this head or arity",
    )
}

pub fn latex(expr: &Expr, budget: &mut Budget) -> Result<String> {
    budget.depth(expr.depth())?;
    if expr.depth() > 192 {
        return Err(Resource::Depth.into());
    }
    let mut p = Printer {
        expr,
        budget,
        text: String::new(),
    };
    p.write(expr.root(), 0)?;
    Ok(p.text)
}

fn infix(name: &str) -> Option<(&'static str, u8)> {
    Some(match name {
        op::LAMBDA => (r" \mapsto ", 1),
        op::IFF => (r" \iff ", 2),
        op::IMPLIES => (r" \implies ", 3),
        op::OR => (r" \lor ", 4),
        op::AND => (r" \land ", 5),
        op::EQ => (" = ", 6),
        op::NE => (r" \ne ", 6),
        op::LT => (" < ", 6),
        op::LE => (r" \le ", 6),
        op::GT => (" > ", 6),
        op::GE => (r" \ge ", 6),
        op::IN => (r" \in ", 6),
        op::ADD => (" + ", 10),
        op::SUB => (" - ", 10),
        op::MUL => (r" \cdot ", 20),
        _ => return None,
    })
}

struct Printer<'a> {
    expr: &'a Expr,
    budget: &'a mut Budget,
    text: String,
}

impl Printer<'_> {
    fn put(&mut self, s: &str) -> Result<()> {
        self.budget.output(s.len())?;
        self.budget.reserve(s.len().saturating_mul(2))?;
        self.text.push_str(s);
        Ok(())
    }

    fn variable(&mut self, name: &str) -> Result<()> {
        let (stem, index) = name
            .split_once('_')
            .map_or((name, None), |(a, b)| (a, Some(b)));
        if let Some((cmd, _)) = symbols::GREEK.iter().find(|p| p.1 == stem) {
            self.put(cmd)?;
        } else if stem.len() == 1 && stem.as_bytes()[0].is_ascii_alphabetic() {
            self.put(stem)?;
        } else {
            self.named(r"\mathit", stem)?;
        }
        if let Some(index) = index {
            if index.is_empty() || !index.bytes().all(|b| b.is_ascii_digit()) {
                return Err(unsupported());
            }
            self.put("_{")?;
            self.put(index)?;
            self.put("}")?;
        }
        Ok(())
    }
    fn named(&mut self, command: &str, name: &str) -> Result<()> {
        if !name.as_bytes().first().is_some_and(u8::is_ascii_alphabetic)
            || !name.bytes().all(|b| b.is_ascii_alphanumeric())
        {
            return Err(unsupported());
        }
        self.put(command)?;
        self.put("{")?;
        self.put(name)?;
        self.put("}")
    }
    fn constant(&mut self, name: &str) -> Result<()> {
        self.put(match name {
            op::PI => r"\pi",
            op::E => r"\mathrm{e}",
            op::REALS => r"\mathbb{R}",
            op::INTEGERS => r"\mathbb{Z}",
            op::RATIONALS => r"\mathbb{Q}",
            op::INFINITY => r"\infty",
            _ => return Err(unsupported()),
        })
    }

    fn write(&mut self, id: Id, need: u8) -> Result<()> {
        self.budget.work(1)?;
        match self.expr.term(id)?.clone() {
            Term::Number(value) => self.put(&value),
            Term::Symbol(Namespace::User, name) => self.variable(&name),
            Term::Symbol(Namespace::System, name) => self.constant(&name),
            Term::Apply { head, args } => match self.expr.term(head)?.clone() {
                Term::Symbol(Namespace::System, name) => self.system(&name, &args, need),
                Term::Symbol(Namespace::User, name)
                    if name.as_ref() != "apply"
                        && name.bytes().all(|c| c.is_ascii_alphanumeric())
                        && !symbols::NAMED.iter().any(|p| p.0 == name.as_ref()) =>
                {
                    self.named(r"\operatorname", &name)?;
                    self.list(&args)
                }
                _ => {
                    self.put(r"\operatorname{apply}(")?;
                    self.write(head, 0)?;
                    if !args.is_empty() {
                        self.put(", ")?;
                        self.joined(&args, ", ")?;
                    }
                    self.put(")")
                }
            },
        }
    }

    fn joined(&mut self, args: &[Id], sep: &str) -> Result<()> {
        for (i, &id) in args.iter().enumerate() {
            if i > 0 {
                self.put(sep)?;
            }
            self.write(id, 0)?;
        }
        Ok(())
    }
    fn list(&mut self, args: &[Id]) -> Result<()> {
        self.put("(")?;
        self.joined(args, ", ")?;
        self.put(")")
    }

    fn system(&mut self, name: &str, args: &[Id], need: u8) -> Result<()> {
        let precedence = match name {
            op::NEG => 25,
            op::NOT => 6,
            op::POW => 30,
            op::FACTORIAL => 40,
            _ => infix(name).map_or(50, |p| p.1),
        };
        if precedence < need {
            self.put("(")?;
        }
        if let Some((symbol, bp)) = infix(name) {
            let [a, b] = args else {
                return Err(unsupported());
            };
            let right = matches!(name, op::LAMBDA | op::IMPLIES);
            self.write(*a, bp + u8::from(right || bp == 6))?;
            self.put(symbol)?;
            self.write(*b, bp + u8::from(!right))?;
        } else {
            self.special(name, args)?;
        }
        if precedence < need {
            self.put(")")?;
        }
        Ok(())
    }

    fn special(&mut self, name: &str, args: &[Id]) -> Result<()> {
        match (name, args) {
            (op::NEG, [a]) => {
                self.put("-")?;
                self.write(*a, 25)
            }
            (op::NOT, [a]) => {
                self.put(r"\neg (")?;
                self.write(*a, 0)?;
                self.put(")")
            }
            (op::DIV, [a, b]) => {
                self.put(r"\frac{")?;
                self.write(*a, 0)?;
                self.put("}{")?;
                self.write(*b, 0)?;
                self.put("}")
            }
            (op::POW, [a, b]) => {
                self.write(*a, 31)?;
                self.put("^{")?;
                self.write(*b, 0)?;
                self.put("}")
            }
            (op::ROOT, [n, a]) => {
                self.put(r"\sqrt[")?;
                self.write(*n, 0)?;
                self.put("]{")?;
                self.write(*a, 0)?;
                self.put("}")
            }
            (op::SQRT, [a]) => {
                self.put(r"\sqrt{")?;
                self.write(*a, 0)?;
                self.put("}")
            }
            (op::ABS, [a]) => {
                self.put(r"\lvert ")?;
                self.write(*a, 0)?;
                self.put(r" \rvert")
            }
            (op::FACTORIAL, [a]) => {
                self.write(*a, 41)?;
                self.put("!")
            }
            (op::PATTERN, [a]) => {
                self.put(r"\square_{")?;
                self.write(*a, 0)?;
                self.put("}")
            }
            _ => self.collection(name, args),
        }
    }

    fn collection(&mut self, name: &str, args: &[Id]) -> Result<()> {
        match (name, args) {
            (op::ALGEBRAIC_ROOT, [p, lo, hi]) => {
                self.put(r"\operatorname{Root}\left(")?;
                self.write(*p, 0)?;
                self.put(",(")?;
                self.write(*lo, 0)?;
                self.put(",")?;
                self.write(*hi, 0)?;
                self.put(r")\right)")
            }
            (op::ALGEBRAIC_ROOT, _) => Err(unsupported()),
            (op::LOG, [base, a]) => {
                self.put(r"\log_{")?;
                self.write(*base, 0)?;
                self.put("}(")?;
                self.write(*a, 0)?;
                self.put(")")
            }
            (op::SET, _) => {
                self.put(r"\{")?;
                self.joined(args, ", ")?;
                self.put(r"\}")
            }
            ("System", _) => {
                self.put(r"\begin{cases}")?;
                self.joined(args, r" \\ ")?;
                self.put(r"\end{cases}")
            }
            (op::MATRIX, _) => self.matrix(args),
            _ => self.function(name, args),
        }
    }

    fn matrix(&mut self, rows: &[Id]) -> Result<()> {
        self.put(r"\begin{pmatrix}")?;
        for (i, &row) in rows.iter().enumerate() {
            if i > 0 {
                self.put(r" \\ ")?;
            }
            let Some((op::LIST, cells)) = self.expr.system_call(row) else {
                return Err(unsupported());
            };
            self.joined(cells, " & ")?;
        }
        self.put(r"\end{pmatrix}")
    }
    fn function(&mut self, name: &str, args: &[Id]) -> Result<()> {
        if let Some((cmd, _)) = symbols::FUNCTIONS.iter().find(|p| p.1 == name) {
            self.put(cmd)?;
        } else if let Some((word, _)) = symbols::NAMED.iter().find(|p| p.1 == name) {
            self.named(r"\operatorname", word)?;
        } else {
            return Err(unsupported());
        }
        self.list(args)
    }
}
