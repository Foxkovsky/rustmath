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

fn point_bounds(point: &Point) -> Option<(Rat, Rat)> {
    match point {
        Point::Rational { value } => {
            let r = rational(value)?;
            Some((r.clone(), r))
        }
        Point::Isolated { lower, upper, .. } => Some((rational(lower)?, rational(upper)?)),
    }
}

fn point_to_surd(point: &Point) -> Option<QuadSurd> {
    match point {
        Point::Rational { value } => exact(value),
        Point::Isolated {
            lower,
            upper,
            polynomial,
        } => {
            if polynomial.len() != 3 {
                return None;
            }
            let (c, b, a) = (
                rational(&polynomial[0])?,
                rational(&polynomial[1])?,
                rational(&polynomial[2])?,
            );
            let lo = QuadSurd::from_rat(&rational(lower)?);
            let hi = QuadSurd::from_rat(&rational(upper)?);
            let four = Rat::from_i64(4);
            let two = Rat::from_i64(2);
            let disc = b
                .checked_mul(&b)
                .ok()?
                .checked_sub(&four.checked_mul(&a).ok()?.checked_mul(&c).ok()?)
                .ok()?;
            let two_a = two.checked_mul(&a).ok()?;
            let neg_b_over_2a = Rat::zero().checked_sub(&b).ok()?.checked_div(&two_a).ok()?;
            let sqrt_d = QuadSurd::from_sqrt_rat(&disc).ok()?;
            let delta = sqrt_d.checked_div(&QuadSurd::from_rat(&two_a)).ok()?;
            let mut found = None;
            for cand in [
                QuadSurd::from_rat(&neg_b_over_2a)
                    .checked_sub(&delta)
                    .ok()?,
                QuadSurd::from_rat(&neg_b_over_2a)
                    .checked_add(&delta)
                    .ok()?,
            ] {
                if lo.cmp_real(&cand).ok()?.is_lt() && cand.cmp_real(&hi).ok()?.is_lt() {
                    if found.as_ref().is_some_and(|prev| prev != &cand) {
                        return None;
                    }
                    found = Some(cand);
                }
            }
            found
        }
    }
}

fn open_cell_sample(w: &Witness, cell_index: usize) -> Option<Rat> {
    let j = cell_index / 2;
    if w.points.is_empty() {
        return Some(Rat::zero());
    }
    if j == 0 {
        let (lo, _) = point_bounds(w.points.first()?)?;
        return lo.checked_sub(&Rat::one()).ok();
    }
    if j == w.points.len() {
        let (_, hi) = point_bounds(w.points.last()?)?;
        return hi.checked_add(&Rat::one()).ok();
    }
    let prev = w.points.get(j - 1)?;
    let next = w.points.get(j)?;
    let (_, prev_hi) = point_bounds(prev)?;
    let (next_lo, _) = point_bounds(next)?;
    if prev_hi == next_lo {
        let both_open =
            matches!(prev, Point::Isolated { .. }) && matches!(next, Point::Isolated { .. });
        return both_open.then_some(prev_hi);
    }
    if prev_hi > next_lo {
        return None;
    }
    prev_hi
        .checked_add(&next_lo)
        .ok()?
        .checked_div(&Rat::from_i64(2))
        .ok()
}

fn unavailable_justified(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    w: &Witness,
    cell_index: usize,
) -> Option<()> {
    let intrinsic = Domain::real();
    let probe = if cell_index.is_multiple_of(2) {
        QuadSurd::from_rat(&open_cell_sample(w, cell_index)?)
    } else {
        point_to_surd(w.points.get(cell_index / 2)?)?
    };
    (domain_check::domain_holds_at(&intrinsic, ctx.original_problem, var, &probe) == Some(false))
        .then_some(())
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
        || !domain_check::records_zero_powers(ctx.active_domain, &step.before)
    {
        return None;
    }
    domain_check::check_domain(ctx.active_domain, ctx.original_problem, &step.before).ok()?;
    let submitted = submitted_points(ctx.answer?, &var)?;
    let (op, query) = request(&step.before, &var)?;
    if op != RelOp::Eq {
        return None;
    }
    let report = real::replay(&query, w, real::Limits::default()).ok()?;
    let intrinsic = Domain::real();
    let (mut kept_idx, mut disc_idx) = (0usize, 0usize);
    for (i, cell) in report.cells.iter().enumerate() {
        if cell.order == Order::Unavailable {
            unavailable_justified(ctx, &var, w, i)?;
            continue;
        }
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
    let start = if matches!(proof, RealOrderProof::LogCut { .. }) {
        ctx.original_problem
    } else {
        &step.after
    };
    if &step.before != start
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
        RealOrderProof::LogCut { multiplier } => {
            return super::log_cut::check(&var, step, *multiplier, submitted);
        }
        RealOrderProof::Direct(w) => w,
        RealOrderProof::LogLevel(w) => {
            let level = super::ineq_outer_log_verify::level(ctx.original_problem, &var)?;
            let (op, query) = request(&level, &var)?;
            let report = real::replay(&query, w, real::Limits::default()).ok()?;
            answer(op, &report.cells, w, submitted)?;
            return chart(step, &var, op, &report.cells, w);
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

pub(super) fn check_filtered_chain(
    ctx: &VerificationContext<'_>,
    steps: &[Step],
) -> Option<VerifyFailure> {
    use crate::ast::Obligation;
    for (index, step) in steps.iter().enumerate() {
        let Obligation::RealOrder(proof) = &step.obligation else {
            continue;
        };
        if !matches!(proof.as_ref(), RealOrderProof::Filtered { .. }) {
            continue;
        }
        let valid_structure = index >= 1
            && index + 1 == steps.len()
            && steps[0].before == *ctx.original_problem
            && steps.windows(2).all(|pair| pair[0].after == pair[1].before)
            && steps[..index]
                .iter()
                .all(|prev| matches!(prev.obligation, Obligation::ApplyInjective { .. }));
        let valid_domains = domain_check::intrinsic_only(ctx.active_domain, ctx.original_problem)
            && steps.iter().all(|s| {
                domain_check::check_domain(ctx.active_domain, ctx.original_problem, &s.before)
                    .is_ok()
                    && domain_check::check_domain(ctx.active_domain, ctx.original_problem, &s.after)
                        .is_ok()
                    && domain_check::records_zero_powers(ctx.active_domain, &s.before)
                    && domain_check::records_zero_powers(ctx.active_domain, &s.after)
            });
        if !valid_structure || !valid_domains {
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
