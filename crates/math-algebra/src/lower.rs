//! Translate an expression to an exact partial rational function or to a
//! finite family of polynomials whose signs determine the requested relation.

use crate::{Binary, Error, Fraction, Partition, Poly, Q, Result};
use math_kernel::{Budget, Expr, Id, Namespace, Term, op};
use std::collections::{BTreeMap, BTreeSet, HashMap};

mod exp;
mod logarithm;
mod power;
mod same_base;
mod tower;
mod trans_rad;
mod trans_rad_ops;
use power::Form;

#[derive(Debug)]
enum Item {
    Log(Box<logarithm::Log>),
    Exp(Box<exp::Exp>),
    SurdExp(Box<exp::SurdExp>),
    VarExp(Box<exp::VarExp>),
    Factored(Box<exp::Factored>),
    LinCombo(Box<exp::LinCombo>),
    TransRad(Box<trans_rad::TransRad>),
    SameBase(Box<same_base::SameBase>),
    Quadratic(Box<tower::Quotient>),
    Value(Form, Fraction),
    Predicate,
    Reals,
}
impl Item {
    fn plain(&self) -> Result<&Fraction> {
        match self {
            Self::Value(Form::PLAIN, f) => Ok(f),
            _ => Err(Error::Unsupported("a rational function is required here")),
        }
    }
}

#[derive(Default)]
struct Cover {
    polys: BTreeSet<Poly>,
    levels: BTreeSet<Q>,
    power_images: BTreeMap<(u32, Poly), crate::PowerImage>,
    // A nonnegativity condition cannot be stored as a nonzero guard in
    // a rational function. Cell replay can represent it independently.
    needs_sign_domain: bool,
}

impl Cover {
    fn level(&mut self, q: Q, b: &mut Budget) -> Result<()> {
        if q.is_zero() {
            return Ok(());
        }
        b.work(1)?;
        b.reserve(size_of::<Q>())?;
        self.levels.insert(q);
        Ok(())
    }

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
        if exp::VarExp::try_compare(self, a, d, b)?.is_some() {
            return Ok(());
        }
        if matches!(a, Item::LinCombo(_)) || matches!(d, Item::LinCombo(_)) {
            return exp::LinCombo::compare(self, a, d, b);
        }
        if matches!(a, Item::Factored(_)) || matches!(d, Item::Factored(_)) {
            return exp::Factored::compare(self, a, d, b);
        }
        if trans_rad::TransRad::try_compare(self, a, d, b)?.is_some() {
            return Ok(());
        }
        if matches!(a, Item::Log(_)) || matches!(d, Item::Log(_)) {
            return self.log_order(a, d, b);
        }
        if matches!(a, Item::SurdExp(_)) || matches!(d, Item::SurdExp(_)) {
            return exp::SurdExp::compare(self, a, d, b);
        }
        if matches!(a, Item::Exp(_)) || matches!(d, Item::Exp(_)) {
            return exp::Exp::compare(self, a, d, b);
        }
        if matches!(a, Item::SameBase(_)) || matches!(d, Item::SameBase(_)) {
            if let Item::SameBase(sb) = a {
                sb.domain_cuts(self, b)?;
            }
            if let Item::SameBase(sb) = d {
                sb.domain_cuts(self, b)?;
            }
            if let Some(sb) = self.try_same_base(op::SUB, a, d, b)? {
                return sb.cuts(self, b);
            }
            let Item::Quadratic(x) = self.quadratic(op::SUB, a, Some(d), b)? else {
                return Err(Error::Invariant("quadratic comparison"));
            };
            return x.cuts(self, b);
        }
        if matches!(a, Item::Quadratic(_)) || matches!(d, Item::Quadratic(_)) {
            let Item::Quadratic(x) = self.quadratic(op::SUB, a, Some(d), b)? else {
                return Err(Error::Invariant("quadratic comparison"));
            };
            return x.cuts(self, b);
        }
        let (Item::Value(ka, a), Item::Value(kd, d)) = (a, d) else {
            return Err(Error::Unsupported("compare expressions of the same kind"));
        };
        self.domain(a, b)?;
        self.domain(d, b)?;
        if *ka != Form::PLAIN || *kd != Form::PLAIN {
            return self.magnitudes((*ka, a), (*kd, d), b);
        }
        let left = a.numerator().mul(d.denominator(), b)?;
        let right = d.numerator().mul(a.denominator(), b)?;
        self.add(&left.sub(&right, b)?, b)
    }

    fn power(&mut self, a: &Item, exponent: &Item, b: &mut Budget) -> Result<Item> {
        if let Some(out) = trans_rad::try_power(self, a, exponent, b)? {
            return Ok(out);
        }
        if matches!(
            a,
            Item::Exp(_) | Item::SurdExp(_) | Item::VarExp(_) | Item::Factored(_)
        ) {
            return exp::Exp::from_power(self, a, exponent, b);
        }
        if let Ok(f) = exponent.plain()
            && let Some(e) = f.as_scalar(b)?
        {
            return self.raise(a, &e, b);
        }
        exp::Exp::from_power(self, a, exponent, b)
    }

    fn require(&mut self, value: &Item, operands: &[&Item], b: &mut Budget) -> Result<Item> {
        let mut result = match value {
            Item::Value(form, f) => Item::Value(*form, f.duplicate(b)?),
            Item::SameBase(x) => Item::SameBase(Box::new(x.duplicate(b)?)),
            Item::Quadratic(x) => Item::Quadratic(Box::new(x.duplicate(b)?)),
            Item::Exp(x) => Item::Exp(Box::new(x.duplicate(b)?)),
            Item::SurdExp(x) => Item::SurdExp(Box::new(x.duplicate(b)?)),
            Item::VarExp(x) => Item::VarExp(Box::new(x.duplicate(b)?)),
            Item::Factored(x) => Item::Factored(Box::new(x.duplicate(b)?)),
            Item::LinCombo(x) => Item::LinCombo(Box::new(x.duplicate(b)?)),
            Item::TransRad(x) => Item::TransRad(Box::new(x.duplicate(b)?)),
            Item::Log(x) => Item::Log(Box::new(x.duplicate(b)?)),
            Item::Predicate => Item::Predicate,
            Item::Reals => Item::Reals,
        };
        for operand in operands {
            match operand {
                Item::Log(_)
                | Item::Exp(_)
                | Item::SurdExp(_)
                | Item::VarExp(_)
                | Item::Factored(_)
                | Item::LinCombo(_)
                | Item::TransRad(_) => exp::alg::domain_trans(self, operand, b)?,
                Item::SameBase(sb) => {
                    sb.domain_cuts(self, b)?;
                    self.needs_sign_domain = true;
                }
                Item::Quadratic(_) => self.needs_sign_domain = true,
                Item::Value(_, f) => {
                    self.domain(f, b)?;
                    if let Item::Value(_, v) = &mut result {
                        v.require(f, b)?;
                    }
                }
                _ => return Err(Error::Unsupported("expected a scalar dependency")),
            }
        }
        Ok(result)
    }

    fn indexed_root(&mut self, degree: &Item, a: &Item, b: &mut Budget) -> Result<Item> {
        let d = degree
            .plain()?
            .as_scalar(b)?
            .and_then(|v| v.integer())
            .filter(|k| *k > 0)
            .ok_or(Error::Unsupported(
                "a root requires a positive integer index",
            ))?;
        self.raise(a, &Q::ratio(1, d)?, b)
    }

    fn call_binary_extended(
        &mut self,
        name: &str,
        a: &Item,
        d: &Item,
        b: &mut Budget,
    ) -> Result<Item> {
        if let Some(sb) = self.try_same_base(name, a, d, b)? {
            return Ok(Item::SameBase(Box::new(sb)));
        }
        self.quadratic(name, a, Some(d), b)
    }

    fn call_same_base(&mut self, name: &str, a: &Item, b: &mut Budget) -> Result<Item> {
        let Item::SameBase(sb) = a else {
            return Err(Error::Invariant("same-base unary"));
        };
        match name {
            op::NEG => Ok(Item::SameBase(Box::new(sb.duplicate(b)?.negate(b)?))),
            op::ABS => {
                if let Some(out) = sb.duplicate(b)?.abs(b)? {
                    return Ok(Item::SameBase(Box::new(out)));
                }
                self.quadratic(op::ABS, a, None, b)
            }
            _ => Err(Error::Unsupported("unsupported same-base unary")),
        }
    }

    fn try_call_transcendental(
        &mut self,
        name: &str,
        args: &[&Item],
        b: &mut Budget,
    ) -> Result<Option<Item>> {
        if let Some(out) = trans_rad::try_call(self, name, args, b)? {
            return Ok(Some(out));
        }
        let is_exp = |x: &Item| {
            matches!(
                x,
                Item::Exp(_) | Item::SurdExp(_) | Item::VarExp(_) | Item::Factored(_)
            )
        };
        let out = match (name, args) {
            (op::LN, [x]) => self.logarithm(x, None, b)?,
            (op::LOG, [base, x]) => self.logarithm(x, Some(base), b)?,
            (op::ADD | op::SUB | op::MUL | op::DIV, [a, d])
                if matches!(a, Item::LinCombo(_)) || matches!(d, Item::LinCombo(_)) =>
            {
                exp::LinCombo::combine(self, name, a, d, b)?
            }
            (op::ADD | op::SUB | op::MUL | op::DIV, [a, d])
                if matches!(a, Item::VarExp(_)) || matches!(d, Item::VarExp(_)) =>
            {
                exp::VarExp::combine(self, name, a, d, b)?
            }
            (op::ADD | op::SUB | op::MUL | op::DIV, [a, d])
                if matches!(a, Item::Log(_)) || matches!(d, Item::Log(_)) =>
            {
                self.log_binary(name, a, d, b)?
            }
            (op::ADD | op::SUB | op::MUL | op::DIV, [a, d])
                if matches!(a, Item::SurdExp(_)) || matches!(d, Item::SurdExp(_)) =>
            {
                exp::SurdExp::combine(self, name, a, d, b)?
            }
            (op::ADD | op::SUB | op::MUL | op::DIV, [a, d]) if is_exp(a) || is_exp(d) => {
                exp::Exp::combine(self, name, a, d, b)?
            }
            (op::NEG, [x]) if matches!(x, Item::Log(_) | Item::LinCombo(_)) || is_exp(x) => {
                exp::alg::neg_trans(self, x, b)?
            }
            (op::SQRT, [x]) if is_exp(x) => {
                let half = Item::Value(Form::PLAIN, Fraction::constant(Q::ratio(1, 2)?));
                exp::Exp::from_power(self, x, &half, b)?
            }
            (op::ROOT, [n, x]) if is_exp(x) => exp::alg::root_exp(self, n, x, b)?,
            (op::IN, [x, Item::Reals])
                if matches!(x, Item::Log(_) | Item::LinCombo(_)) || is_exp(x) =>
            {
                exp::alg::domain_trans(self, x, b)?;
                Item::Predicate
            }
            _ => return Ok(None),
        };
        Ok(Some(out))
    }

    fn call(&mut self, name: &str, args: &[&Item], b: &mut Budget) -> Result<Item> {
        use Item::{Predicate, Reals, Value};
        if let Some(out) = self.try_call_transcendental(name, args, b)? {
            return Ok(out);
        }
        let fraction = match (name, args) {
            (op::ADD | op::SUB | op::MUL | op::DIV, [a, d])
                if a.plain().is_err() || d.plain().is_err() =>
            {
                return self.call_binary_extended(name, a, d, b);
            }
            (op::NEG | op::ABS, [a @ Item::SameBase(_)]) => return self.call_same_base(name, a, b),
            (op::IN, [Item::SameBase(sb), Reals]) => {
                sb.domain_cuts(self, b)?;
                return Ok(Predicate);
            }
            (op::SQRT | op::NEG | op::ABS, [a @ Item::Quadratic(_)]) => {
                return self.quadratic(name, a, None, b);
            }
            (op::IN, [Item::Quadratic(_), Reals]) => return Ok(Predicate),
            (op::ADD, [a, d]) => a.plain()?.combine(Binary::Add, d.plain()?, b)?,
            (op::SUB, [a, d]) => a.plain()?.combine(Binary::Subtract, d.plain()?, b)?,
            (op::NEG, [Value(form, f)]) if *form != Form::PLAIN => {
                return Ok(Value(form.neg(), f.duplicate(b)?));
            }
            (op::NEG, [a]) => a.plain()?.neg(b)?,
            (op::MUL, [a, d]) => a.plain()?.combine(Binary::Multiply, d.plain()?, b)?,
            (op::DIV, [a, d]) => a.plain()?.combine(Binary::Divide, d.plain()?, b)?,
            (op::POW, [a, d]) => return self.power(a, d, b),
            (op::REQUIRE, [a, rest @ ..]) if !rest.is_empty() => return self.require(a, rest, b),
            (op::ROOT, [degree, a]) => return self.indexed_root(degree, a, b),
            (op::ABS, [Value(form, f)]) => return Ok(Value(form.abs(), f.duplicate(b)?)),
            (op::SQRT, [a]) => return self.raise(a, &Q::ratio(1, 2)?, b),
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
        Ok(Value(Form::PLAIN, fraction))
    }

    fn read(&mut self, expr: &Expr, target: &str, b: &mut Budget) -> Result<Item> {
        let order = expr.postorder(b)?;
        b.reserve(order.len().saturating_mul(2 * size_of::<(Id, Item)>()))?;
        let mut values = HashMap::<Id, Item>::with_capacity(order.len());
        for id in order {
            b.work(1)?;
            let value = match expr.term(id)? {
                Term::Number(text) => {
                    Item::Value(Form::PLAIN, Fraction::constant(Q::decimal(text, b)?))
                }
                Term::Symbol(Namespace::User, x) if x.as_ref() == target => {
                    Item::Value(Form::PLAIN, Fraction::polynomial(Poly::variable()))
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
        Item::Value(Form::PLAIN, f) if !cover.needs_sign_domain => Ok(f),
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
        Item::Value(Form::PLAIN, f),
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
    let lhs = Item::Value(Form::PLAIN, original.derivative(b)?);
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
            Item::SameBase(sb) => sb.cuts(&mut set, b)?,
            Item::Quadratic(x) => x.cuts(&mut set, b)?,
            Item::Exp(e) => e.cuts(&mut set, b)?,
            Item::SurdExp(s) => s.cuts(&mut set, b)?,
            Item::VarExp(v) => v.domain_cuts(&mut set, b)?,
            Item::Factored(f) => f.cuts(&mut set, b)?,
            Item::LinCombo(lc) => lc.cuts(&mut set, b)?,
            Item::TransRad(tr) => tr.cuts(&mut set, b)?,
            Item::Value(_, f) => {
                set.domain(&f, b)?;
                set.add(f.numerator(), b)?;
            }
            Item::Log(l) => l.cuts(&mut set, b)?,
            Item::Predicate => {}
            Item::Reals => return Err(Error::Unsupported("a set alone has no scalar sign")),
        },
    }
    let mut partition = Partition::isolate(&set.polys, b)?;
    partition.power_images = set.power_images.into_values().collect();
    partition.levels = set.levels.into_iter().collect();
    Ok(partition)
}
