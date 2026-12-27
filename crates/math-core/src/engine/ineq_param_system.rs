//! Intersections of half-lines whose endpoints and directions depend on a
//! parameter. Signs of coefficients and pairwise minors determine the order.
use super::super::{
    ineq_extra::sorted_roots,
    param_cells::{certified_roots, classify},
};
use super::{Branch, MultiPoly as P, branch, obligation_for, ratio, relation};
use crate::ast::{Answer, BaseSet, Bound, Expr, Interval, RelOp, SymbolId};
use crate::canon::surd::QuadSurd as Q;
use crate::poly::{
    parameter::add_cut,
    unipoly::{UniPoly as U, coordinate::needs_zero_power_guard},
};
use core::cmp::Ordering::{self, Equal, Greater, Less};

/// A*x <= B or A*x < B, without dividing by the possibly zero A.
struct Row {
    a: U,
    b: U,
    strict: bool,
    formula: Option<Expr>,
}

fn read(expr: &Expr, x: &SymbolId, param: &SymbolId) -> Option<Row> {
    if needs_zero_power_guard(expr) {
        return None;
    }
    let (op, left, right) = relation(expr)?;
    let (lhs, rhs) = match op {
        RelOp::Lt | RelOp::Le => (left, right),
        RelOp::Gt | RelOp::Ge => (right, left),
        _ => return None,
    };
    let diff = P::from_expr(lhs)
        .ok()??
        .checked_sub(&P::from_expr(rhs).ok()??)
        .ok()?;
    if diff.degree_in(x) > 1 {
        return None;
    }
    let mut cols = diff.coeffs_in(x);
    let a = cols.remove(&1).unwrap_or_else(P::zero);
    let b = cols.remove(&0).unwrap_or_else(P::zero).checked_neg().ok()?;
    Some(Row {
        a: U::from_sparse(&a, param).ok()?,
        b: U::from_sparse(&b, param).ok()?,
        strict: matches!(op, RelOp::Lt | RelOp::Gt),
        formula: if a.is_zero() {
            None
        } else {
            Some(ratio(&b, &a).ok()?)
        },
    })
}

/// A zero of A changes the direction or deletes a bound. On a zero
/// row, B alone decides feasibility. Other switches require a tie.
fn boundaries(rows: &[Row]) -> Option<Vec<Q>> {
    let mut cuts = vec![];
    for (i, p) in rows.iter().enumerate() {
        add_cut(&mut cuts, p.a.clone());
        if p.a.is_zero() {
            add_cut(&mut cuts, p.b.clone());
        }
        for r in &rows[..i] {
            let left = p.a.checked_mul(&r.b).ok()?;
            let right = r.a.checked_mul(&p.b).ok()?;
            add_cut(&mut cuts, left.checked_sub(&right).ok()?);
        }
    }
    let mut roots = vec![];
    for poly in cuts {
        roots.extend(certified_roots(&poly)?);
    }
    sorted_roots(roots).ok()
}

struct End<'a> {
    row: &'a Row,
    expr: &'a Expr,
    value: Q,
}

impl End<'_> {
    fn bound(&self) -> Bound {
        if self.row.strict {
            Bound::open(self.expr.clone())
        } else {
            Bound::closed(self.expr.clone())
        }
    }

    fn priority(&self) -> (bool, Option<usize>, usize) {
        (
            !self.row.strict,
            self.row.a.degree(),
            self.expr.node_count(),
        )
    }

    fn tighter(&self, other: &Self, direction: Ordering) -> Option<bool> {
        Some(match self.value.cmp_real(&other.value).ok()? {
            Equal => self.priority() < other.priority(),
            cmp => cmp == direction,
        })
    }
}

fn empty() -> Answer {
    Answer::NoSolution {
        base_set: BaseSet::Real,
    }
}

fn answer_at(rows: &[Row], x: &SymbolId, t: &Q, point: bool) -> Option<Answer> {
    let (mut lo, mut hi) = (None, None);
    for row in rows {
        let (a, b) = (row.a.eval_surd(t).ok()?, row.b.eval_surd(t).ok()?);
        let (slot, dir) = match a.sign_real().ok()? {
            Less => (&mut lo, Greater),
            Greater => (&mut hi, Less),
            Equal => {
                let sign = b.sign_real().ok()?;
                if sign == Less || (sign == Equal && row.strict) {
                    return Some(empty());
                }
                continue;
            }
        };
        let end = End {
            row,
            expr: row.formula.as_ref()?,
            value: b.checked_div(&a).ok()?,
        };
        if let Some(old) = slot
            && !end.tighter(old, dir)?
        {
            continue;
        }
        *slot = Some(end);
    }
    let interval = |iv| Answer::IntervalSet {
        var: x.clone(),
        intervals: vec![iv],
    };
    if let (Some(l), Some(h)) = (&lo, &hi) {
        match l.value.cmp_real(&h.value).ok()? {
            Greater => return Some(empty()),
            Equal if l.row.strict || h.row.strict => return Some(empty()),
            Equal => {
                let value = if point && l.value.b().is_zero() {
                    l.value.to_expr()
                } else if h.priority() < l.priority() {
                    h.expr.clone()
                } else {
                    l.expr.clone()
                };
                return Some(interval(Interval::point(value)));
            }
            Less => {}
        }
    }
    let lower = lo.as_ref().map_or_else(Bound::neg_inf, End::bound);
    let upper = hi.as_ref().map_or_else(Bound::pos_inf, End::bound);
    Some(interval(Interval::new(lower, upper).ok()?))
}

pub(super) fn intersection(input: &[Expr], x: &SymbolId) -> Option<Vec<Branch>> {
    if !(2..=3).contains(&input.len()) {
        return None;
    }
    let mut vars = input
        .iter()
        .flat_map(Expr::free_symbols)
        .collect::<std::collections::BTreeSet<_>>();
    if vars.len() != 2 || !vars.remove(x) {
        return None;
    }
    let param = vars.pop_first()?;
    let rows = input
        .iter()
        .map(|e| read(e, x, &param))
        .collect::<Option<Vec<_>>>()?;
    let cuts = boundaries(&rows)?;
    let runs = classify(&param, &cuts, |t, point| answer_at(&rows, x, t, point))?;
    Some(
        runs.into_iter()
            .map(|(guard, answer)| {
                let obligation = obligation_for(&answer);
                branch(guard, answer, obligation)
            })
            .collect(),
    )
}
