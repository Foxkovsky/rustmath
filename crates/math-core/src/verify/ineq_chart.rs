//! Reconstruct real sign boundaries from the original expression. Logarithmic
//! signs use factor multiplicities after mapping the roots through the base.
use super::{domain_check, ineq_verify, interval_scan as scan, obligations::VerificationContext};
use crate::ast::{
    CriticalPoint, Expr, RelOp, SignInterval, Step, StepDetail, SymbolId, VerifyFailure,
};
use crate::canon::surd::QuadSurd as Q;
use crate::num::Rat;
use crate::poly::unipoly::{
    UniPoly as P,
    sign::{Comparison, Coordinates as C, LogTest, coordinates},
};
use core::cmp::Ordering::{self, Equal, Greater, Less};

pub(super) fn map(base: &Rat, v: &Q) -> Option<Q> {
    if !v.b().is_zero() {
        return None;
    }
    let twice = v.a().checked_mul(&Rat::from_i64(2)).ok()?;
    if !twice.is_integer() {
        return None;
    }
    let exponent = i32::try_from(twice.numer().to_i64()?)
        .ok()
        .filter(|n| (-64..=64).contains(n))?;
    Q::from_sqrt_rat(&base.checked_pow(exponent).ok()?).ok()
}

fn shifted(p: &P, q: &P, t: &Rat) -> Option<P> {
    p.checked_sub(&q.checked_scale(t).ok()?).ok()
}
#[path = "ineq_bases.rs"]
mod bases;
#[path = "ineq_radical.rs"]
mod radical;
pub(crate) use radical::{nth_root_argument, nth_root_vs_expr_sign};
fn critical(c: &Comparison) -> Option<Vec<Q>> {
    let mut points = cuts(&c.value)?;
    for guard in &c.required {
        points.extend(cuts(guard)?);
    }
    scan::sorted_critical(points)
}

fn cuts(c: &C) -> Option<Vec<Q>> {
    let mut list = vec![];
    let mut add = |p: &P| -> Option<()> {
        list.extend(super::interval_roots::certified_cuts(p)?);
        Some(())
    };
    match c {
        C::Variable(v) => return bases::critical(v),
        C::Ratio(a, b) => {
            add(a)?;
            add(b)?;
        }
        C::Log(p, q, b, outer) => {
            add(p)?;
            add(q)?;
            match outer {
                LogTest::Sign => {}
                LogTest::Quotient { threshold, .. } => add(&shifted(p, q, threshold)?)?,
                LogTest::Arguments { .. } => add(&p.checked_sub(q).ok()?)?,
            }
            let mut out = vec![Q::from_rat(&Rat::zero())];
            for v in list {
                out.push(map(b, &v)?)
            }
            return scan::sorted_critical(out);
        }
        C::Pair(a, b, u, v, _) => {
            for p in [a, b, u, v] {
                add(p)?;
            }
            add(&a
                .checked_mul(v)
                .ok()?
                .checked_sub(&u.checked_mul(b).ok()?)
                .ok()?)?;
        }
        C::Radical(a, b, r) | C::Reciprocal(a, b, r) => {
            add(a)?;
            add(b)?;
            let n = if matches!(c, C::Radical(..)) {
                a.clone()
            } else {
                a.checked_mul(a).ok()?
            };
            add(&shifted(&n, b, &r.checked_mul(r).ok()?)?)?;
        }
        C::Sum(a, b, d) => {
            add(a)?;
            add(b)?;
            add(d)?;
            add(&a.checked_sub(&b.checked_mul(b).ok()?).ok()?)?;
        }
    }
    scan::sorted_critical(list)
}

fn orient(s: Ordering, base: &Rat) -> Ordering {
    if base < &Rat::one() { s.reverse() } else { s }
}
fn log_sign(poly: &P, b: &Rat, x: &Q) -> Option<Ordering> {
    if poly.is_zero() {
        return Some(Equal);
    }
    let mut s = poly.leading_coeff()?.cmp(&Rat::zero());
    let roots = scan::roots_of(poly)?;
    if poly.degree()? > 2 {
        return None;
    }
    let repeated = poly.degree()? == 2 && roots.len() == 1;
    for root in roots {
        match orient(x.cmp_real(&map(b, &root)?).ok()?, b) {
            Equal => return Some(Equal),
            Less if !repeated => s = s.reverse(),
            _ => {}
        }
    }
    Some(s)
}
fn ratio(a: Ordering, b: Ordering) -> Option<Ordering> {
    match b {
        Less => Some(a.reverse()),
        Greater => Some(a),
        Equal => None,
    }
}

fn logarithmic(c: &C, x: &Q) -> Option<Option<Ordering>> {
    let C::Log(p, q, b, outer) = c else {
        return None;
    };
    Some({
        if x.sign_real().ok()? != Greater {
            return Some(None);
        }
        let left = log_sign(p, b, x)?;
        let right = log_sign(q, b, x)?;
        match outer {
            LogTest::Arguments { base } => {
                if left != Greater || right != Greater {
                    return Some(None);
                }
                Some(orient(log_sign(&p.checked_sub(q).ok()?, b, x)?, base))
            }
            LogTest::Quotient { base, threshold } => {
                if ratio(left, right) != Some(Greater) {
                    return Some(None);
                }
                Some(orient(
                    ratio(log_sign(&shifted(p, q, threshold)?, b, x)?, right)?,
                    base,
                ))
            }
            LogTest::Sign => ratio(left, right),
        }
    })
}
fn value(c: &Comparison, x: &Q) -> Option<Option<Ordering>> {
    for guard in &c.required {
        if !matches!(evaluate(guard, x)?, Some(Less | Greater)) {
            return Some(None);
        }
    }
    evaluate(&c.value, x)
}

fn evaluate(c: &C, x: &Q) -> Option<Option<Ordering>> {
    let at = |p: &P| p.eval_surd(x).ok();
    Some(match c {
        C::Variable(v) => return bases::value(v, x),
        C::Ratio(a, b) => ratio(at(a)?.sign_real().ok()?, at(b)?.sign_real().ok()?),
        C::Log(..) => return logarithmic(c, x),
        C::Pair(a, b, u, v, base) => {
            if at(b)?.is_zero() || at(v)?.is_zero() {
                return Some(None);
            }
            let l = at(a)?.checked_div(&at(b)?).ok()?;
            let r = at(u)?.checked_div(&at(v)?).ok()?;
            if l.sign_real().ok()? != Greater || r.sign_real().ok()? != Greater {
                return Some(None);
            }
            Some(orient(l.cmp_real(&r).ok()?, base))
        }
        C::Radical(a, b, r) => {
            if at(b)?.is_zero() {
                return Some(None);
            }
            let rad = at(a)?.checked_div(&at(b)?).ok()?;
            if rad.sign_real().ok()? == Less {
                return Some(None);
            }
            Some(rad.cmp_real(&Q::from_rat(&r.checked_pow(2).ok()?)).ok()?)
        }
        C::Reciprocal(a, b, r) => {
            if at(b)?.sign_real().ok()? != Greater {
                return Some(None);
            }
            if at(a)?.sign_real().ok()? != Greater {
                return Some(Some(Less));
            }
            let t = at(a)?.checked_div(&Q::from_rat(r)).ok()?;
            Some(t.checked_pow(2).ok()?.cmp_real(&at(b)?).ok()?)
        }
        C::Sum(a, b, d) => {
            if at(a)?.sign_real().ok()? == Less {
                return Some(None);
            }
            let s = if at(b)?.sign_real().ok()? == Greater {
                Greater
            } else {
                at(a)?.cmp_real(&at(b)?.checked_pow(2).ok()?).ok()?
            };
            ratio(s, at(d)?.sign_real().ok()?)
        }
    })
}

#[path = "ineq_partition.rs"]
mod partition;
pub(super) use partition::valid_set;
#[path = "ineq_fraction.rs"]
mod rational;
use partition::{check_evidence, valid};
use rational::Fraction;
fn check_points(
    boundaries: Vec<Q>,
    sign_at: impl Fn(&Q) -> Option<Option<Ordering>>,
    op: RelOp,
    points: &[CriticalPoint],
    intervals: &[SignInterval],
) -> Option<()> {
    check_evidence(boundaries, sign_at, op, points, intervals, None)
}
/// The displayed critical coordinates must be the same ordered roots as in the chart.
pub(super) fn critical_lines(ctx: &VerificationContext<'_>, step: &Step) -> Option<VerifyFailure> {
    let StepDetail::Calculations(lines) = step.detail.as_ref()? else {
        return None;
    };
    let var = ctx.target_var?;
    if !crate::poly::unipoly::coordinate::needs_zero_power_guard(ctx.original_problem)
        && let Some(boundary) = radical::Boundary::parse(ctx.original_problem, var)
    {
        let valid = match step.rule.as_str() {
            "ineq_find_critical_points" => boundary.lines(lines),
            "ineq_test_intervals" => boundary
                .endpoints(ctx.original_problem)
                .and_then(|points| interval_samples(ctx.original_problem, var, &points, lines)),
            _ => None,
        };
        return valid.is_none().then_some(VerifyFailure::InvalidStepDetail(
            "radical_boundary_mismatch",
        ));
    }
    if let Some(points) = absolute_boundaries(ctx.original_problem, var) {
        let valid = match step.rule.as_str() {
            "ineq_find_critical_points" => {
                lines.len() == 3
                    && lines
                        .iter()
                        .zip(&points)
                        .enumerate()
                        .all(|(i, (line, point))| {
                            line.var.as_ref() == Some(var)
                                && line.lhs == Some(Expr::sym(&format!("{var}_{}", i + 1)))
                                && line.kind == crate::ast::CalcKind::ExprChain
                                && line.formula.is_none()
                                && line.chain.last() == Some(&point.to_expr())
                        })
            }
            "ineq_test_intervals" => {
                lines.len() == points.len() + 1
                    && interval_samples(ctx.original_problem, var, &points, lines).is_some()
            }
            _ => false,
        };
        return (!valid).then_some(VerifyFailure::InvalidStepDetail("absolute_chart_mismatch"));
    }
    let roots = if let Some((_, c)) = coordinates(ctx.original_problem, var) {
        critical(&c)
    } else {
        let (op, left, right) = scan::rel_parts(ctx.original_problem)?;
        Some(super::ineq_poly_log_x_verify::LogGrid::build(op, left, right, var)?.cuts)
    };
    let valid = roots.is_some_and(|roots| recorded_cuts(step.rule.as_str(), var, lines, roots));
    (!valid).then_some(VerifyFailure::InvalidStepDetail(
        "sign_chart_partition_mismatch",
    ))
}

fn recorded_cuts(
    rule: &str,
    var: &SymbolId,
    lines: &[crate::ast::CalcLine],
    roots: Vec<Q>,
) -> bool {
    rule == "ineq_find_critical_points"
        && lines.len() == roots.len().min(6)
        && lines.iter().zip(roots).enumerate().all(|(i, (line, x))| {
            let name = Expr::Symbol(SymbolId::new(format!("{var}_{}", i + 1)));
            line.lhs.as_ref() == Some(&name)
                && line.kind == crate::ast::CalcKind::ExprChain
                && line.var.is_none()
                && line.formula.is_none()
                && line.chain == [x.to_expr()]
        })
}

fn absolute_boundaries(problem: &Expr, var: &SymbolId) -> Option<Vec<Q>> {
    let (op, left, right) = scan::rel_parts(problem)?;
    if op == RelOp::Eq {
        return None;
    }
    let (args, bound) = match (left, right) {
        (Expr::Func(crate::ast::FuncKind::Abs, args), c)
        | (c, Expr::Func(crate::ast::FuncKind::Abs, args)) => (args, c),
        _ => return None,
    };
    let [inner] = args.as_slice() else {
        return None;
    };
    let p = P::from_expr(inner, var).ok()??;
    let q = P::from_expr(bound, var).ok()??;
    if p.degree() != Some(1) || q.degree() != Some(0) || !q.coeff(0).is_positive() {
        return None;
    }
    let mut roots = scan::roots_of(&p)?;
    roots.extend(scan::roots_of(&p.checked_add(&q).ok()?)?);
    roots.extend(scan::roots_of(&p.checked_sub(&q).ok()?)?);
    scan::sorted_critical(roots)
}

fn interval_samples(
    problem: &Expr,
    var: &SymbolId,
    points: &[Q],
    lines: &[crate::ast::CalcLine],
) -> Option<()> {
    let (_, l, r) = scan::rel_parts(problem)?;
    let residual = super::solution::difference_expr(l, r);
    // A radical can be undefined on whole intervals or have no representable sample value.
    let mut i = 0;
    for line in lines {
        let Expr::FuncCall {
            name,
            order: 0,
            args,
        } = line.lhs.as_ref()?
        else {
            return None;
        };
        let [arg] = args.as_slice() else { return None };
        let sample = Q::try_from_expr(arg).ok()??;
        while i < points.len() && sample.cmp_real(&points[i]).ok()? == Greater {
            i += 1;
        }
        if name.as_str() != "f"
            || line.kind != crate::ast::CalcKind::ExprChain
            || line.formula.is_some()
            || line.var.is_some()
            || i > points.len()
            || (i > 0 && sample.cmp_real(&points[i - 1]).ok()? != Greater)
            || (i < points.len() && sample.cmp_real(&points[i]).ok()? != Less)
            || super::exact_eval::eval_at_point(&residual, var, &sample)?
                != super::exact_eval::constant_expr_value(line.chain.last()?)?
        {
            return None;
        }
        i += 1;
    }
    Some(())
}

fn exponential_difference(
    problem: &Expr,
    var: &SymbolId,
    left: &Expr,
    right: &Expr,
) -> Option<Expr> {
    if let (Expr::Pow(bl, el), Expr::Pow(br, er)) = (left, right)
        && let Some((p, q)) = super::exact_eval_power::common_gt_one_exponents(bl, br)
    {
        return Some(super::ineq_shapes::scaled_exp_diff(p, el, q, er));
    }
    // A positive base with a polynomial exponent has no poles or zeros.
    for (power, constant, sign) in [(left, right, 1), (right, left, -1)] {
        if let Expr::Pow(base, exponent) = power
            && super::exact_eval::valid_exp_base(base)
            && P::from_expr(exponent, var).ok()?.is_some()
            && let Some(v) = super::exact_eval::constant_expr_value(constant)
            && v.sign_real().ok()? != Greater
        {
            return Some(Expr::int(sign));
        }
    }
    let normalized = super::ineq_sys_verify::monotone(problem, var)?;
    let (_, a, b) = scan::rel_parts(&normalized)?;
    Some(super::solution::difference_expr(a, b))
}

pub(super) fn detail(
    problem: &Expr,
    var: &SymbolId,
    points: &[CriticalPoint],
    intervals: &[SignInterval],
) -> Option<bool> {
    if let Some(f) = Fraction::parse(problem, var) {
        return Some(f.detail(points, intervals).is_some());
    }
    if let Some((op, c)) = coordinates(problem, var) {
        return Some(
            critical(&c)
                .and_then(|roots| check_points(roots, |x| value(&c, x), op, points, intervals))
                .is_some(),
        );
    }
    if crate::poly::unipoly::coordinate::needs_zero_power_guard(problem) {
        return Some(false);
    }
    if let Some(boundary) = radical::Boundary::parse(problem, var) {
        return Some(boundary.chart(problem, points, intervals).is_some());
    }
    let Expr::Rel(op, left, right) = problem else {
        return None;
    };
    if let Some(grid) = super::ineq_poly_log_x_verify::LogGrid::build(*op, left, right, var) {
        return Some(
            check_points(grid.cuts.clone(), |x| grid.at(x), *op, points, intervals).is_some(),
        );
    }
    if ![left, right]
        .iter()
        .any(|e| matches!(e.as_ref(),Expr::Pow(_,n) if n.free_symbols().contains(var)))
    {
        return None;
    }
    // Monotonicity replaces sampling a transcendental value by exact polynomial signs.
    let diff = exponential_difference(problem, var, left, right)?;
    let poly = P::from_expr(&diff, var).ok()??;
    let valid = scan::roots_of(&poly).and_then(|roots| {
        let at = |x: &Q| Some(Some(poly.eval_surd(x).ok()?.sign_real().ok()?));
        check_points(scan::sorted_critical(roots)?, at, *op, points, intervals)
    });
    Some(valid.is_some())
}

pub(super) fn rational_proof(ctx: &VerificationContext<'_>, step: &Step) -> Option<bool> {
    let var = super::obligations::target_symbol(ctx, ctx.original_problem)?;
    let f = Fraction::parse(ctx.original_problem, &var)?;
    let implicit = !f.scaled
        && !crate::poly::unipoly::coordinate::needs_zero_power_guard(ctx.original_problem);
    Some(
        f.cuts()
            .and_then(|cuts| valid(ctx, step, &var, implicit, cuts, f.op, |point| f.sign(point)))
            .is_some(),
    )
}

/// Empty and nonempty chart answers require the same boundary evidence.
/// A numeric fallback cannot establish completeness or isolated holes.
pub(super) fn required(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    if !matches!(ctx.original_problem, Expr::Rel(op,..) if *op!=RelOp::Eq) {
        return false;
    }
    if crate::poly::unipoly::coordinate::needs_zero_power_guard(ctx.original_problem)
        && ctx.original_problem.free_symbols().len() == 1
    {
        return true;
    }
    // A monotone fallback cannot replace a chart whose complete cuts
    // are representable, even if a submission drops the detail field.
    let Some((_, c)) = super::obligations::target_symbol(ctx, ctx.original_problem)
        .and_then(|x| coordinates(ctx.original_problem, &x))
    else {
        return false;
    };
    matches!(step.detail, Some(StepDetail::SignChart { .. }))
        || (matches!(c.value, C::Log(..)) && critical(&c).is_some())
}

pub(super) fn check(ctx: &VerificationContext<'_>, step: &Step) -> Option<VerifyFailure> {
    if let Some(ok) = rational_proof(ctx, step) {
        return (!ok).then_some(VerifyFailure::IntervalSignMismatch);
    }
    if let Some(var) = super::obligations::target_symbol(ctx, ctx.original_problem)
        && let Some((op, c)) = coordinates(ctx.original_problem, &var)
    {
        return critical(&c)
            .and_then(|cuts| valid(ctx, step, &var, false, cuts, op, |x| value(&c, x)))
            .is_none()
            .then_some(VerifyFailure::IntervalSignMismatch);
    }
    if crate::poly::unipoly::coordinate::needs_zero_power_guard(ctx.original_problem) {
        return Some(VerifyFailure::IntervalSignMismatch);
    }
    ineq_verify::check_interval_sign_proof(ctx, step)
}
