//! Search for a triangular elimination order when direct assignments
//! alone do not reach all coordinates. Search may fail. Only replay on
//! the original graph can establish that no exceptional fiber was lost.

use super::graph::{EQUALITIES, equation, rows};
use crate::{Budget, Error, Expr, Result};
use math_cert::{
    linear::Request,
    real::{
        Op, Term,
        section::{Binding, Projection, Side},
    },
};
use math_kernel::{Builder, Id, op};
use std::collections::BTreeMap;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Dependency {
    Bound,
    Polynomial(usize, usize),
    Other,
}
use Dependency::{Bound, Other, Polynomial};

fn application(op: Op, args: &[u32], known: &[Dependency], terms: &[Term]) -> Dependency {
    let get = |i: u32| known[i as usize];
    if args.iter().all(|i| get(*i) == Bound) {
        return Bound;
    }
    let [l, r] = args else {
        return if let (Op::Negate, [id]) = (op, args) {
            get(*id)
        } else {
            Other
        };
    };
    match (op, get(*l), get(*r)) {
        (Op::Add | Op::Subtract | Op::Equal | Op::Multiply, Bound, d)
        | (Op::Add | Op::Subtract | Op::Equal | Op::Multiply | Op::Divide, d, Bound) => d,
        (Op::Add | Op::Subtract | Op::Equal, Polynomial(j, n), Polynomial(k, m)) if j == k => {
            Polynomial(j, n.max(m))
        }
        (Op::Multiply, Polynomial(j, n), Polynomial(k, m)) if j == k => {
            Polynomial(j, n.saturating_add(m))
        }
        (Op::Power, Polynomial(j, n), Bound) => {
            if let Term::Number { decimal } = &terms[*r as usize]
                && let Ok(p) = decimal.parse::<usize>()
                && p > 0
            {
                return Polynomial(j, n.saturating_mul(p));
            }
            Other
        }
        _ => Other,
    }
}

fn dependencies(
    terms: &[Term],
    mut variable: impl FnMut(&str) -> Result<Dependency>,
    b: &mut Budget,
) -> Result<Vec<Dependency>> {
    b.reserve(terms.len().saturating_mul(size_of::<Dependency>()))?;
    let mut table = Vec::with_capacity(terms.len());
    for term in terms {
        b.work(1)?;
        table.push(match term {
            Term::Variable { name } => variable(name)?,
            Term::Apply { op, args } => {
                b.work(args.len() as u64)?;
                application(*op, args, &table, terms)
            }
            _ => Bound,
        });
    }
    Ok(table)
}

pub(super) fn degree(terms: &[Term], name: &str, row: usize, b: &mut Budget) -> Result<usize> {
    let table = dependencies(
        terms,
        |v| Ok(if name == v { Polynomial(0, 1) } else { Bound }),
        b,
    )?;
    let id = rows(terms)?.nth(row).ok_or(EQUALITIES)?;
    match table[id] {
        Polynomial(_, n) => Ok(n),
        Bound => Ok(0),
        _ => Err(EQUALITIES),
    }
}

/// Bind both variables to the same formal degree marker. This rejects
/// division by expressions involving either one, including cancellations.
pub(super) fn polynomial_system(terms: &[Term], b: &mut Budget) -> Result<bool> {
    let table = dependencies(terms, |_| Ok(Polynomial(0, 1)), b)?;
    Ok(rows(terms)?.all(|i| table[i] != Other))
}

fn choose(
    request: &Request,
    columns: &BTreeMap<&str, usize>,
    known: &[bool],
    b: &mut Budget,
) -> Result<Option<(usize, Binding, usize)>> {
    let terms = &request.input.terms;
    let table = dependencies(
        terms,
        |name| {
            let j = *columns.get(name).ok_or(EQUALITIES)?;
            Ok(if known[j] { Bound } else { Polynomial(j, 1) })
        },
        b,
    )?;
    let mut candidate = None;
    let mut groups = BTreeMap::<usize, Vec<usize>>::new();
    for (row, i) in rows(terms)?.enumerate() {
        b.work(1)?;
        let Polynomial(j, n) = table[i] else { continue };
        if n > 1 {
            let key = (n, j, row);
            if candidate.is_none_or(|old| key < old) {
                candidate = Some(key);
            }
            continue;
        }
        let Term::Apply {
            op: Op::Equal,
            args,
        } = &terms[i]
        else {
            return Err(EQUALITIES);
        };
        let &[l, r] = args.as_slice() else {
            return Err(EQUALITIES);
        };
        for (lhs, rhs, target) in [(l, r, Side::Left), (r, l, Side::Right)] {
            if matches!(terms[lhs as usize], Term::Variable { .. }) && table[rhs as usize] == Bound
            {
                return Ok(Some((j, Binding::Explicit { row, target }, 1)));
            }
        }
        b.reserve(96)?;
        groups.entry(j).or_default().push(row);
    }
    // More rows can remove a common zero. Preserve the caller's coordinate
    // order on ties, independent of equation order.
    Ok(groups
        .into_iter()
        .max_by_key(|(j, rs)| (rs.len(), std::cmp::Reverse(*j)))
        .map(|(column, rows)| (column, Binding::Linear { column, rows }, 1))
        .or_else(|| {
            candidate
                .map(|(degree, column, row)| (column, Binding::Polynomial { column, row }, degree))
        }))
}

/// Treat all remaining coordinates as a single group. Total degree
/// one excludes products of two unknowns, even when their names differ.
pub(super) fn affine_rows(
    request: &Request,
    known: impl Fn(&str) -> bool,
    b: &mut Budget,
) -> Result<Vec<usize>> {
    let terms = &request.input.terms;
    let table = dependencies(
        terms,
        |name| Ok(if known(name) { Bound } else { Polynomial(0, 1) }),
        b,
    )?;
    let choices = rows(terms)?;
    b.work(choices.len() as u64)?;
    b.reserve(choices.len().saturating_mul(size_of::<usize>()))?;
    Ok(choices
        .enumerate()
        .filter_map(|(i, j)| (table[j] == Polynomial(0, 1)).then_some(i))
        .collect())
}

pub(super) fn plan(
    request: &Request,
    coordinate: usize,
    blocks: &mut Vec<Projection>,
    b: &mut Budget,
) -> Result<Option<(Projection, usize)>> {
    let k = request.variables.len();
    b.reserve(k.saturating_mul(144))?;
    b.work(k as u64)?;
    let columns = request
        .variables
        .iter()
        .enumerate()
        .map(|(j, n)| (n.as_str(), j))
        .collect();
    let mut bindings = Vec::with_capacity(k);
    let mut known = vec![false; k];
    known[coordinate] = true;
    let mut width = 1;
    while bindings.len() + 1 < k {
        let choice = choose(request, &columns, &known, b)?;
        let remaining = k - bindings.len() - 1;
        // A joint inverse can avoid a spurious singularity of one
        // scalar pivot. Keep these alternatives after simpler plans.
        if remaining >= 2
            && !matches!(&choice, Some((_, Binding::Explicit { .. }, _)))
            && affine_rows(request, |s| columns.get(s).is_some_and(|&j| known[j]), b)?.len()
                >= remaining
        {
            b.reserve(
                2 * size_of::<Projection>()
                    + k.saturating_mul(size_of::<Binding>())
                    + request.input.terms.len().saturating_mul(size_of::<usize>()),
            )?;
            blocks.push(Projection::Graph {
                coordinate,
                bindings: bindings.clone(),
            });
        }
        let Some((j, bind, degree)) = choice else {
            return Ok(None);
        };
        width = width.max(degree);
        known[j] = true;
        bindings.push(bind);
    }
    Ok(Some((
        Projection::Graph {
            coordinate,
            bindings,
        },
        width,
    )))
}

/// For each selected affine equation F=0, recover B=F(0) and A=F(1)-B.
/// Import each branch into the shared arena. The checker instead computes
/// both coefficients structurally, before any division or cancellation.
pub(super) fn eliminate<'a>(
    expr: &Expr,
    name: &'a str,
    rows: &[usize],
    arena: &mut Builder,
    symbols: &mut BTreeMap<&'a str, Id>,
    b: &mut Budget,
) -> Result<(Id, Vec<Id>)> {
    b.reserve(rows.len().saturating_mul(2 * size_of::<Id>()))?;
    let mut tests = Vec::with_capacity(rows.len() * 2);
    let mut sum = None;
    for &row in rows {
        let (l, r) = equation(expr, row, Side::Left)?;
        let mut at = |v: &str| -> Result<Id> {
            symbols.insert(name, arena.number(v, b)?);
            let lhs = arena.import_with(&expr.at(l)?, symbols, b)?;
            let rhs = arena.import_with(&expr.at(r)?, symbols, b)?;
            Ok(arena.call(op::SUB, &[lhs, rhs], b)?)
        };
        let constant = at("0")?;
        let next = at("1")?;
        tests.extend([constant, next]);
        let slope = arena.call(op::SUB, &[next, constant], b)?;
        if rows.len() == 1 {
            sum = Some((slope, constant));
            break;
        }
        let norm = arena.call(op::MUL, &[slope, slope], b)?;
        let dot = arena.call(op::MUL, &[slope, constant], b)?;
        sum = Some(match sum {
            None => (norm, dot),
            Some((s, t)) => (
                arena.call(op::ADD, &[s, norm], b)?,
                arena.call(op::ADD, &[t, dot], b)?,
            ),
        });
    }
    let (s, t) = sum.ok_or(Error::Invariant("empty elimination group"))?;
    let num = arena.call(op::NEG, &[t], b)?;
    Ok((arena.call(op::DIV, &[num, s], b)?, tests))
}

pub(super) fn ranked(
    mut products: Vec<(usize, usize, Projection)>,
    b: &mut Budget,
) -> Result<impl Iterator<Item = Projection> + use<>> {
    // Prefer the smallest interpolation grid, preserving coordinate
    // order for ties. This often avoids an unnecessary change of axis.
    b.work((products.len() as u64).saturating_mul(1 + u64::from(products.len().max(1).ilog2())))?;
    products.sort_unstable_by_key(|(width, col, _)| (*width, *col));
    Ok(products.into_iter().map(|(_, _, p)| p))
}
