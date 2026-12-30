//! Entry points for constructing the exact partition and its replay hints.
use super::{Budget, Cover, Error, Expr, Form, Fraction, Item, Result};
use crate::Partition;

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
    partition.scales = set.scales.into_iter().collect();
    partition.power_relations = set.power_relations.into_iter().collect();
    partition.quadratics = set.quadratics.into_iter().collect();
    Ok(partition)
}
