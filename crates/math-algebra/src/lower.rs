//! Translate an expression to an exact partial rational function or to a
//! finite family of polynomials whose signs determine the requested relation.

use crate::{Binary, Error, Fraction, Partition, Poly, Q, Result};
use math_kernel::{Budget, Expr, Id, Namespace, Term, op};
use std::collections::{BTreeSet, HashMap};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Form {
    Plain,
    Abs,
    Sqrt,
}

#[derive(Clone, Debug)]
enum Item {
    Value(Form, Fraction),
    Predicate,
    Reals,
}
impl Item {
    fn plain(&self) -> Result<&Fraction> {
        match self {
            Self::Value(Form::Plain, f) => Ok(f),
            _ => Err(Error::Unsupported("a rational function is required here")),
        }
    }
}

#[derive(Default)]
struct Cover {
    polys: BTreeSet<Poly>,
    // A nonnegativity condition cannot be stored as a nonzero guard in
    // a rational function. Cell replay can represent it independently.
    needs_sign_domain: bool,
}

impl Cover {
    fn add(&mut self, p: &Poly, b: &mut Budget) -> Result<()> {
        if !p.is_constant() {
            b.reserve(96)?;
            b.work(p.coefficients().len() as u64)?;
            self.polys.insert(p.clone());
        }
        Ok(())
    }
    fn domain(&mut self, f: &Fraction, b: &mut Budget) -> Result<()> {
        self.add(f.denominator(), b)?;
        for p in f.guards() {
            self.add(p, b)?;
        }
        Ok(())
    }
    fn compare(&mut self, a: &Item, d: &Item, b: &mut Budget) -> Result<()> {
        let (Item::Value(ka, a), Item::Value(kd, d)) = (a, d) else {
            return Err(Error::Unsupported("compare expressions of the same kind"));
        };
        self.domain(a, b)?;
        self.domain(d, b)?;
        let (p, q) = (a.numerator(), a.denominator());
        let (r, s) = (d.numerator(), d.denominator());
        let diff = if *ka == Form::Plain && *kd == Form::Plain {
            p.mul(s, b)?.sub(&r.mul(q, b)?, b)?
        } else {
            // Signs decide the order before squared magnitudes are compared.
            // For a square root the squared value is p*q / q^2.
            self.add(p, b)?;
            self.add(r, b)?;
            let h = p.mul(if *ka == Form::Sqrt { q } else { p }, b)?;
            let k = r.mul(if *kd == Form::Sqrt { s } else { r }, b)?;
            h.mul(&s.mul(s, b)?, b)?.sub(&k.mul(&q.mul(q, b)?, b)?, b)?
        };
        self.add(&diff, b)
    }

    fn power(&mut self, a: &Item, exponent: &Item, b: &mut Budget) -> Result<Item> {
        let Some(e) = exponent.plain()?.as_scalar(b)? else {
            return Err(Error::Unsupported("the exponent must be constant"));
        };
        if e == Q::ratio(1, 2)? {
            return Ok(Item::Value(Form::Sqrt, a.plain()?.clone()));
        }
        let n = e.integer().ok_or(Error::Unsupported(
            "expected an integral power or a square root",
        ))?;
        let f = match a {
            Item::Value(Form::Sqrt, f) if n % 2 == 0 => {
                self.needs_sign_domain = true;
                self.domain(f, b)?;
                self.add(f.numerator(), b)?;
                f.pow(n / 2, b)?
            }
            Item::Value(Form::Abs, f) if n % 2 == 0 => f.pow(n, b)?,
            _ => a.plain()?.pow(n, b)?,
        };
        Ok(Item::Value(Form::Plain, f))
    }

    fn require(&mut self, value: &Item, operands: &[&Item], b: &mut Budget) -> Result<Item> {
        let mut result = value.clone();
        for operand in operands {
            let Item::Value(form, f) = operand else {
                return Err(Error::Unsupported("expected a scalar dependency"));
            };
            self.domain(f, b)?;
            if *form == Form::Sqrt {
                self.needs_sign_domain = true;
                self.add(f.numerator(), b)?;
            }
            if let Item::Value(_, v) = &mut result {
                v.require(f, b)?;
            }
        }
        Ok(result)
    }

    fn call(&mut self, name: &str, args: &[&Item], b: &mut Budget) -> Result<Item> {
        use Item::{Predicate, Reals, Value};
        let fraction = match (name, args) {
            (op::ADD, [a, d]) => a.plain()?.combine(Binary::Add, d.plain()?, b)?,
            (op::SUB, [a, d]) => a.plain()?.combine(Binary::Subtract, d.plain()?, b)?,
            (op::NEG, [a]) => a.plain()?.neg(b)?,
            (op::MUL, [a, d]) => a.plain()?.combine(Binary::Multiply, d.plain()?, b)?,
            (op::DIV, [a, d]) => a.plain()?.combine(Binary::Divide, d.plain()?, b)?,
            (op::POW, [a, d]) => return self.power(a, d, b),
            (op::REQUIRE, [a, rest @ ..]) if !rest.is_empty() => return self.require(a, rest, b),
            (op::ROOT, [degree, a]) if degree.plain()?.as_scalar(b)? == Some(Q::from(2)) => {
                return Ok(Value(Form::Sqrt, a.plain()?.clone()));
            }
            (op::ABS, [a]) => return Ok(Value(Form::Abs, a.plain()?.clone())),
            (op::SQRT, [a]) => return Ok(Value(Form::Sqrt, a.plain()?.clone())),
            (op::IN, [Value(_, f), Reals]) => {
                self.domain(f, b)?;
                self.add(f.numerator(), b)?;
                return Ok(Predicate);
            }
            (op::AND | op::OR | op::IMPLIES | op::IFF, [Predicate, Predicate])
            | (op::NOT, [Predicate]) => return Ok(Predicate),
            ("System", rows) if !rows.is_empty() && rows.iter().all(|r| matches!(r, Predicate)) => {
                return Ok(Predicate);
            }
            (op::EQ | op::NE | op::LT | op::LE | op::GT | op::GE, [a, d]) => {
                self.compare(a, d, b)?;
                return Ok(Predicate);
            }
            _ => {
                return Err(Error::Unsupported(
                    "operation outside the univariate real fragment",
                ));
            }
        };
        Ok(Value(Form::Plain, fraction))
    }

    fn read(&mut self, expr: &Expr, target: &str, b: &mut Budget) -> Result<Item> {
        let order = expr.postorder(b)?;
        b.reserve(order.len().saturating_mul(2 * size_of::<(Id, Item)>()))?;
        let mut values = HashMap::<Id, Item>::with_capacity(order.len());
        for id in order {
            b.work(1)?;
            let value = match expr.term(id)? {
                Term::Number(text) => {
                    Item::Value(Form::Plain, Fraction::constant(Q::decimal(text, b)?))
                }
                Term::Symbol(Namespace::User, x) if x.as_ref() == target => {
                    Item::Value(Form::Plain, Fraction::polynomial(Poly::variable()))
                }
                Term::Symbol(Namespace::User, _) => {
                    return Err(Error::Unsupported(
                        "an additional free symbol needs a separate parameter method",
                    ));
                }
                Term::Symbol(Namespace::System, s) if s.as_ref() == op::REALS => Item::Reals,
                Term::Symbol(Namespace::System, _) => continue,
                Term::Apply { head, args } => {
                    let name = expr
                        .term(*head)?
                        .as_system()
                        .ok_or(Error::Unsupported("unresolved function"))?;
                    b.reserve(args.len().saturating_mul(size_of::<&Item>()))?;
                    let terms = args
                        .iter()
                        .map(|k| {
                            values
                                .get(k)
                                .ok_or(Error::Unsupported("unsupported constant"))
                        })
                        .collect::<Result<Vec<_>>>()?;
                    self.call(name, &terms, b)?
                }
            };
            values.insert(id, value);
        }
        values
            .remove(&expr.root())
            .ok_or(Error::Unsupported("unsupported expression head"))
    }
}

/// Preserve nonzero guards separately from the normalized value.
pub fn reduce(expr: &Expr, target: &str, b: &mut Budget) -> Result<Fraction> {
    let mut cover = Cover::default();
    let value = cover.read(expr, target, b)?;
    match value {
        Item::Value(Form::Plain, f) if !cover.needs_sign_domain => Ok(f),
        _ => Err(Error::Unsupported(
            "only rational functions can be reduced by this operation",
        )),
    }
}

/// Construct evidence only. A producer cannot grant a verdict.
pub fn cover(
    left: &Expr,
    right: Option<&Expr>,
    assumptions: &[Expr],
    target: &str,
    b: &mut Budget,
) -> Result<Partition> {
    let mut set = Cover::default();
    let lhs = set.read(left, target, b)?;
    finish(set, lhs, right, assumptions, target, b)
}

/// Joint cover for the function, its original domain, its reduced poles,
/// the zeros of its derivative and all caller-supplied restrictions.
pub fn cover_variation(
    source: &Expr,
    assumptions: &[Expr],
    target: &str,
    b: &mut Budget,
) -> Result<Partition> {
    let f = reduce(source, target, b)?;
    let mut set = Cover::default();
    set.add(f.derivative(b)?.numerator(), b)?;
    finish(
        set,
        Item::Value(Form::Plain, f),
        None,
        assumptions,
        target,
        b,
    )
}

/// Construct comparison boundaries for the derivative on the original
/// domain. Conditions restrict where the claim is checked, never the
/// independent variable while taking the derivative.
pub fn cover_derivative(
    source: &Expr,
    candidate: &Expr,
    assumptions: &[Expr],
    target: &str,
    b: &mut Budget,
) -> Result<Partition> {
    let original = reduce(source, target, b)?;
    let mut set = Cover::default();
    set.domain(&original, b)?;
    let lhs = Item::Value(Form::Plain, original.derivative(b)?);
    finish(set, lhs, Some(candidate), assumptions, target, b)
}

fn finish(
    mut set: Cover,
    lhs: Item,
    right: Option<&Expr>,
    assumptions: &[Expr],
    target: &str,
    b: &mut Budget,
) -> Result<Partition> {
    for a in assumptions {
        if !matches!(set.read(a, target, b)?, Item::Predicate) {
            return Err(Error::Unsupported("an assumption must be a predicate"));
        }
    }
    match right {
        Some(r) => {
            let rhs = set.read(r, target, b)?;
            if !matches!((&lhs, &rhs), (Item::Predicate, Item::Predicate)) {
                set.compare(&lhs, &rhs, b)?;
            }
        }
        None => match lhs {
            Item::Value(_, f) => {
                set.domain(&f, b)?;
                set.add(f.numerator(), b)?;
            }
            Item::Predicate => {}
            Item::Reals => return Err(Error::Unsupported("a set alone has no scalar sign")),
        },
    }
    Partition::isolate(&set.polys, b)
}
