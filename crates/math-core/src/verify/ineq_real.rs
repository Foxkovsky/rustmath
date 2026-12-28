//! Match the submitted intervals and optional chart to every replayed cell.
//! No root search, candidate factorization or numerical sampling is needed.

use super::{VerificationContext, domain_check, obligations::target_symbol};
use crate::ast::{
    Answer, BaseSet, Bound, Domain, Endpoint, Expr, Interval, RealOrderProof, RelOp, Step,
    StepDetail, SymbolId, VerifyFailure,
    real_order::{rational, request, selected, sign},
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use math_cert::real::{self, Cell, Order, Point, Witness};

fn exact(text: &str) -> Option<QuadSurd> {
    Some(QuadSurd::from_rat(&rational(text)?))
}

/// A zero of the defining polynomial is the named real value only if
/// it lies strictly inside the certified box. This excludes its conjugate.
fn same(expr: &Expr, point: &Point) -> Option<()> {
    let q = QuadSurd::try_from_expr(expr).ok()??;
    match point {
        Point::Rational { value } => q.cmp_real(&exact(value)?).ok()?.is_eq().then_some(()),
        Point::Isolated {
            lower,
            upper,
            polynomial,
        } => {
            if !q.cmp_real(&exact(lower)?).ok()?.is_gt()
                || !q.cmp_real(&exact(upper)?).ok()?.is_lt()
            {
                return None;
            }
            let mut value = QuadSurd::from_rat(&Rat::zero());
            for c in polynomial.iter().rev() {
                value = value.checked_mul(&q).ok()?.checked_add(&exact(c)?).ok()?;
            }
            value.is_zero().then_some(())
        }
    }
}

fn bound(actual: &Bound, expected: Option<&Point>, closed: bool, left: bool) -> Option<()> {
    if closed != actual.is_inclusive() {
        return None;
    }
    match (actual.endpoint(), expected) {
        (Endpoint::Finite(expr), Some(point)) => same(expr, point),
        (Endpoint::NegInf, None) if left => Some(()),
        (Endpoint::PosInf, None) if !left => Some(()),
        _ => None,
    }
}

/// Each maximal true run must have exactly one interval and vice versa.
/// Odd positions are single points, even positions are open intervals.
fn answer(op: RelOp, cells: &[Cell], w: &Witness, submitted: &[Interval]) -> Option<()> {
    let mut claims = submitted.iter();
    let mut i = 0;
    while i < cells.len() {
        if !selected(op, cells.get(i)?.order) {
            i += 1;
            continue;
        }
        let start = i;
        while cells.get(i).is_some_and(|c| selected(op, c.order)) {
            i += 1;
        }
        let end = i - 1;
        let iv = claims.next()?;
        let lo = if start == 0 {
            None
        } else {
            Some(w.points.get((start - 1) / 2)?)
        };
        let hi = if i == cells.len() {
            None
        } else {
            Some(w.points.get(end / 2)?)
        };
        bound(iv.lower(), lo, start % 2 == 1, true)?;
        bound(iv.upper(), hi, end % 2 == 1, false)?;
    }
    claims.next().is_none().then_some(())
}

fn chart(step: &Step, var: &SymbolId, op: RelOp, cells: &[Cell], w: &Witness) -> Option<()> {
    let Some(detail) = &step.detail else {
        // The legacy vocabulary cannot always display algebraic cuts
        // above degree two. A representable chart remains mandatory.
        return cells
            .windows(3)
            .step_by(2)
            .zip(&w.points)
            .any(|(t, point)| {
                (t[0].order != t[1].order || t[2].order != t[1].order)
                    && matches!(point, Point::Isolated { polynomial, .. } if polynomial.len() > 3)
            })
            .then_some(());
    };
    let StepDetail::SignChart {
        var: name,
        points,
        intervals,
    } = detail
    else {
        return None;
    };
    if name != var || intervals.len() != points.len() + 1 {
        return None;
    }
    let mut gap = 0;
    for (i, c) in cells.iter().enumerate() {
        if i % 2 == 1 && (cells.get(i - 1)?.order != c.order || cells.get(i + 1)?.order != c.order)
        {
            let at = points.get(gap)?;
            same(&at.value, w.points.get(i / 2)?)?;
            if at.included != selected(op, c.order)
                || at.is_pole != (c.order == Order::Unavailable)
                || at.multiplicity != 1
            {
                return None;
            }
            gap += 1;
        } else {
            let part = intervals.get(gap)?;
            if part.sign != sign(c.order)
                || part.selected != selected(op, c.order)
                || part.test_point.is_none()
                || part.test_value.is_some()
            {
                return None;
            }
        }
    }
    // The ordinary sign-chart detail check also verifies both gap endpoints.
    (gap == points.len()).then_some(())
}

pub(super) fn check_coordinate(
    problem: &Expr,
    var: &SymbolId,
    witness: &Witness,
    intervals: &[Interval],
) -> Option<()> {
    let (op, query) = request(problem, var)?;
    let report = real::replay(&query, witness, real::Limits::default()).ok()?;
    answer(op, &report.cells, witness, intervals)
}

fn point_interval_expr(iv: &Interval) -> Option<&Expr> {
    if !iv.lower().is_inclusive() || !iv.upper().is_inclusive() {
        return None;
    }
    match (iv.lower().endpoint(), iv.upper().endpoint()) {
        (Endpoint::Finite(lo), Endpoint::Finite(hi)) if lo == hi => Some(lo),
        _ => None,
    }
}

pub(in crate::verify) fn submitted_points<'a>(
    ans: &'a Answer,
    var: &SymbolId,
) -> Option<Vec<&'a Expr>> {
    match ans {
        Answer::IntervalSet { var: x, intervals } if *x == *var && !intervals.is_empty() => {
            intervals
                .iter()
                .map(point_interval_expr)
                .collect::<Option<Vec<_>>>()
        }
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => Some(Vec::new()),
        _ => None,
    }
}

fn valid_filtered(
    ctx: &VerificationContext<'_>,
    step: &Step,
    w: &Witness,
    discarded: &[Expr],
) -> Option<()> {
    let var = target_symbol(ctx, ctx.original_problem)?;
    if step.before != step.after
        || step.before == *ctx.original_problem
        || !step.args.is_empty()
        || step.detail.is_some()
        || !domain_check::intrinsic_only(ctx.active_domain, ctx.original_problem)
        || !domain_check::records_zero_powers(ctx.active_domain, ctx.original_problem)
    {
        return None;
    }
    domain_check::check_domain(ctx.active_domain, ctx.original_problem, &Expr::int(0)).ok()?;
    let submitted = submitted_points(ctx.answer?, &var)?;
    let (op, query) = request(&step.before, &var)?;
    if op != RelOp::Eq {
        return None;
    }
    let report = real::replay(&query, w, real::Limits::default()).ok()?;
    let intrinsic = Domain::real();
    let (mut kept_idx, mut disc_idx) = (0usize, 0usize);
    for (i, cell) in report.cells.iter().enumerate() {
        if !selected(op, cell.order) {
            continue;
        }
        if i.is_multiple_of(2) {
            return None;
        }
        let point = w.points.get(i / 2)?;
        if let Some(&expr) = submitted.get(kept_idx)
            && same(expr, point).is_some()
        {
            let q = QuadSurd::try_from_expr(expr).ok()??;
            if domain_check::domain_holds_at(ctx.active_domain, ctx.original_problem, &var, &q)
                != Some(true)
            {
                return None;
            }
            kept_idx += 1;
            continue;
        }
        let d = discarded.get(disc_idx)?;
        same(d, point)?;
        let q = QuadSurd::try_from_expr(d).ok()??;
        if domain_check::domain_holds_at(&intrinsic, ctx.original_problem, &var, &q) != Some(false)
        {
            return None;
        }
        disc_idx += 1;
    }
    (kept_idx == submitted.len() && disc_idx == discarded.len()).then_some(())
}

fn valid(ctx: &VerificationContext<'_>, step: &Step, proof: &RealOrderProof) -> Option<()> {
    if let RealOrderProof::Filtered { witness, discarded } = proof {
        return valid_filtered(ctx, step, witness, discarded);
    }
    let var = target_symbol(ctx, ctx.original_problem)?;
    if step.before != step.after
        || !step.args.is_empty()
        || !domain_check::intrinsic_only(ctx.active_domain, ctx.original_problem)
        || !domain_check::records_zero_powers(ctx.active_domain, ctx.original_problem)
    {
        return None;
    }
    domain_check::check_domain(ctx.active_domain, ctx.original_problem, &Expr::int(0)).ok()?;
    let submitted: &[Interval] = match ctx.answer? {
        Answer::IntervalSet { var: x, intervals } if *x == var && !intervals.is_empty() => {
            intervals
        }
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => &[],
        _ => return None,
    };
    let w = match proof {
        RealOrderProof::Direct(w) => w,
        RealOrderProof::LogLevel(w) => {
            if step.detail.is_some() {
                return None;
            }
            let level = super::ineq_outer_log_verify::level(ctx.original_problem, &var)?;
            return check_coordinate(&level, &var, w, submitted);
        }
        RealOrderProof::Logarithm { witness, intervals } => {
            if step.detail.is_some() {
                return None;
            }
            return super::ineq_log_atom_verify::check_cover(
                ctx.original_problem,
                &var,
                submitted,
                witness,
                intervals,
            );
        }
        RealOrderProof::Filtered { .. } => return None,
    };
    let (op, query) = request(ctx.original_problem, &var)?;
    let report = real::replay(&query, w, real::Limits::default()).ok()?;
    answer(op, &report.cells, w, submitted)?;
    chart(step, &var, op, &report.cells, w)
}

pub(super) fn check_filtered_chain(steps: &[Step]) -> Option<VerifyFailure> {
    use crate::ast::Obligation;
    for (index, step) in steps.iter().enumerate() {
        let Obligation::RealOrder(proof) = &step.obligation else {
            continue;
        };
        if !matches!(proof.as_ref(), RealOrderProof::Filtered { .. }) {
            continue;
        }
        let valid_chain = index >= 1
            && index + 1 == steps.len()
            && steps[..index]
                .iter()
                .all(|prev| matches!(prev.obligation, Obligation::ApplyInjective { .. }));
        if !valid_chain {
            return Some(VerifyFailure::IntervalSignMismatch);
        }
    }
    None
}

pub(super) fn check(
    ctx: &VerificationContext<'_>,
    step: &Step,
    proof: &RealOrderProof,
) -> Option<VerifyFailure> {
    valid(ctx, step, proof)
        .is_none()
        .then_some(VerifyFailure::IntervalSignMismatch)
}
