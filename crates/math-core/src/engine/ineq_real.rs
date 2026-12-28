//! Present a checked comparison as exact legacy intervals and a sign chart.

use super::{alg_eq, ineq_roots::finish, kernels::KernelOutcome, radical_eq::expression_guards};
use crate::ast::{
    Bound, CriticalPoint, Endpoint, Expr, Interval, Obligation, RealOrderProof, RelOp,
    SignInterval, StepDetail, SymbolId, Unsupported,
    real_order::{rational, request, selected, sign},
};
use crate::canon::surd::QuadSurd;
use crate::poly::{algebra_order, unipoly::UniPoly};
use math_cert::real::{self, Cell, Order, Point, Witness};

/// Only actual boundaries need to fit the presentation vocabulary. The
/// defining polynomial can have unrelated factors and additional roots.
fn display(point: &Point) -> Option<Expr> {
    match point {
        Point::Rational { value } => Some(crate::ast::literal::rational(&rational(value)?)),
        Point::Isolated {
            lower,
            upper,
            polynomial,
        } => {
            let lo = QuadSurd::from_rat(&rational(lower)?);
            let hi = QuadSurd::from_rat(&rational(upper)?);
            let p = UniPoly::from_coeffs(
                polynomial
                    .iter()
                    .map(|q| rational(q))
                    .collect::<Option<_>>()?,
            )
            .ok()?;
            alg_eq::real_roots(&p)
                .ok()?
                .roots
                .into_iter()
                .find_map(|(expr, _)| {
                    let q = QuadSurd::try_from_expr(&expr).ok()??;
                    (lo.cmp_real(&q).ok()?.is_lt() && q.cmp_real(&hi).ok()?.is_lt())
                        .then(|| q.to_expr())
                })
        }
    }
}

fn intervals(op: RelOp, cells: &[Cell], w: &Witness) -> Option<Vec<Interval>> {
    let mut lower = selected(op, cells.first()?.order).then(Bound::neg_inf);
    let mut output = Vec::new();
    for (i, pair) in cells.windows(2).enumerate() {
        let left = selected(op, pair[0].order);
        let right = selected(op, pair[1].order);
        if left == right {
            continue;
        }
        let x = display(w.points.get(i / 2)?)?;
        let include = if i % 2 == 0 { right } else { left };
        let end = if include {
            Bound::closed(x)
        } else {
            Bound::open(x)
        };
        if right {
            lower = Some(end);
        } else {
            output.push(Interval::new(lower.take()?, end).ok()?);
        }
    }
    if let Some(lo) = lower {
        output.push(Interval::new(lo, Bound::pos_inf()).ok()?);
    }
    Some(output)
}

/// Merge only triples of equal orders. A zero or a hole is displayed even
/// when both of its adjacent intervals and the point have the same verdict.
fn chart(var: &SymbolId, op: RelOp, cells: &[Cell], w: &Witness) -> Option<StepDetail> {
    let mut points = Vec::new();
    let mut intervals = Vec::new();
    let mut start = Endpoint::NegInf;
    let mut append = |end: Endpoint, order| {
        intervals.push(SignInterval {
            lower: std::mem::replace(&mut start, end.clone()),
            upper: end,
            test_point: None,
            test_value: None,
            sign: sign(order),
            selected: selected(op, order),
        });
    };
    for (i, triple) in cells.windows(3).step_by(2).enumerate() {
        let at = triple[1].order;
        if triple[0].order == at && triple[2].order == at {
            continue;
        }
        let value = display(w.points.get(i)?)?;
        append(Endpoint::Finite(value.clone()), triple[0].order);
        points.push(CriticalPoint {
            value,
            is_pole: at == Order::Unavailable,
            included: selected(op, at),
            // Each distinct point occurs once on the square-free axis.
            multiplicity: 1,
        });
    }
    append(Endpoint::PosInf, cells.last()?.order);
    Some(StepDetail::SignChart {
        var: var.clone(),
        points,
        intervals,
    })
}

pub(super) fn solve(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((op, query)) = request(problem, var) else {
        return Ok(None);
    };
    let Some(w) = algebra_order::propose(&query) else {
        return Ok(None);
    };
    let Ok(report) = real::replay(&query, &w, real::Limits::default()) else {
        return Ok(None);
    };
    let Some(answer) = intervals(op, &report.cells, &w) else {
        return Ok(None);
    };
    let Some(mut out) = finish(current, var, answer, expression_guards(problem, var))? else {
        return Ok(None);
    };
    out.step.detail = chart(var, op, &report.cells, &w);
    out.step.obligation = Obligation::RealOrder(Box::new(RealOrderProof::Direct(w)));
    Ok(Some(out))
}
