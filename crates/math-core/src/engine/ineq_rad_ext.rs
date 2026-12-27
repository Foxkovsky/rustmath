//! Extended radical and log-of-radical inequality solver:
//! 1. Rational inequalities in a single square root `R(x, sqrt(g(x))) op 0`.
//! 2. `log_b(R(x, sqrt(g(x)))) op c` and `log_b(A)/log_b(B) op p/q` with `A, B` in `Q(x)[sqrt(g)]`.
//! 3. Three-square-root inequalities `sqrt(A) op sqrt(B) + sqrt(C)`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Constraint, Expr, FuncKind, MathConst, RelOp, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

use super::exp_subst_common::{const_base_primes, eval_const_rat, scale_vec, vec_to_const_rat};
use super::ineq_extra::{finish, holds, intervals_from_checks, relation, roots_of, sorted_roots};
use super::ineq_rad_val::{RadVal, collect_denoms, collect_single_sqrt, eval_rad_val, sign_rad};
use super::kernels::KernelOutcome;
use super::m2_sign_chart::{self, ChartPoint};
use super::poly_extract::rat_expr;
use super::single_sqrt_rat::single_sqrt_rational_poly;

fn push_unique(guards: &mut Vec<Constraint>, g: Constraint) {
    if !guards.contains(&g) {
        guards.push(g);
    }
}

struct SingleSqrtPlan {
    op: RelOp,
    target_expr: Expr,
    rad_norm: Expr,
    rad_num: UniPoly,
    rad_den: UniPoly,
    pos_exprs: Vec<Expr>,
    neq_exprs: Vec<Expr>,
    guards: Vec<Constraint>,
}

fn log_parts(expr: &Expr) -> Option<(&Expr, Expr)> {
    match expr {
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => Some((&args[0], args[1].clone())),
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => Some((&args[0], Expr::int(10))),
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 => {
            Some((&args[0], Expr::Const(MathConst::E)))
        }
        _ => None,
    }
}

fn split_log_quotient(expr: &Expr) -> Option<(Expr, Expr, Expr)> {
    let Expr::Mul(xs) = expr else { return None };
    let (mut num_log, mut den_log) = (None, None);
    for x in xs {
        if let Some((a, b)) = log_parts(x)
            && num_log.is_none()
        {
            num_log = Some((a.clone(), b));
        } else if let Expr::Pow(inner, e) = x
            && as_rat(e) == Some(Rat::from_i64(-1))
            && let Some((a, b)) = log_parts(inner)
            && den_log.is_none()
        {
            den_log = Some((a.clone(), b));
        } else {
            return None;
        }
    }
    let ((a, b1), (d, b2)) = (num_log?, den_log?);
    (canon(&b1).ok()? == canon(&b2).ok()?).then_some((a, d, b1))
}

fn try_log_single_rad(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<SingleSqrtPlan>, Unsupported> {
    let Some((arg, base)) = log_parts(left) else {
        return Ok(None);
    };
    let (Some(c), Some(b_rat), Some(bp)) = (
        eval_const_rat(right),
        eval_const_rat(&base),
        const_base_primes(&base),
    ) else {
        return Ok(None);
    };
    if !b_rat.is_positive() || b_rat.is_one() {
        return Ok(None);
    }
    let Some(val) = scale_vec(&bp, &c).and_then(|s| vec_to_const_rat(&s)) else {
        return Ok(None);
    };
    let mut rad_opt = None;
    if !collect_single_sqrt(arg, var, &mut rad_opt) {
        return Ok(None);
    }
    let Some(rad_norm) = rad_opt else {
        return Ok(None);
    };
    let Some(form) = extract_rational(&rad_norm, var)? else {
        return Ok(None);
    };
    let eff_op = if b_rat > Rat::one() {
        op
    } else {
        op.converse()
    };
    let target_expr = Expr::add(vec![
        arg.clone(),
        Expr::mul(vec![Expr::int(-1), rat_expr(&val)]),
    ]);
    let mut guards = super::radical_eq::expression_guards(arg, var);
    push_unique(&mut guards, Constraint::positive(arg.clone()));
    let mut neq_exprs = Vec::new();
    collect_denoms(arg, var, &mut neq_exprs);
    Ok(Some(SingleSqrtPlan {
        op: eff_op,
        target_expr,
        rad_norm,
        rad_num: form.numer,
        rad_den: form.denom,
        pos_exprs: vec![arg.clone()],
        neq_exprs,
        guards,
    }))
}

fn log_quot_guards(arg_a: &Expr, arg_b: &Expr, base: Expr, var: &SymbolId) -> Vec<Constraint> {
    let mut guards = super::radical_eq::expression_guards(arg_a, var);
    guards.extend(super::radical_eq::expression_guards(arg_b, var));
    for g in [
        Constraint::positive(arg_a.clone()),
        Constraint::positive(arg_b.clone()),
        Constraint::non_zero(Expr::func(FuncKind::Log, vec![arg_b.clone(), base])),
    ] {
        push_unique(&mut guards, g);
    }
    guards
}

fn try_log_quot_rad(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<SingleSqrtPlan>, Unsupported> {
    let Some((arg_a, arg_b, base)) = split_log_quotient(left) else {
        return Ok(None);
    };
    let (Some(c), Some(b_rat)) = (eval_const_rat(right), eval_const_rat(&base)) else {
        return Ok(None);
    };
    let (Some(p), Some(q)) = (c.numer().to_i64(), c.denom().to_i64()) else {
        return Ok(None);
    };
    let mut rad_opt = None;
    if !b_rat.is_positive()
        || b_rat.is_one()
        || !(1..=3).contains(&p)
        || !(1..=3).contains(&q)
        || !collect_single_sqrt(&arg_a, var, &mut rad_opt)
        || !collect_single_sqrt(&arg_b, var, &mut rad_opt)
    {
        return Ok(None);
    }
    let Some(rad_norm) = rad_opt else {
        return Ok(None);
    };
    let Some(form) = extract_rational(&rad_norm, var)? else {
        return Ok(None);
    };
    let pow_or = |e: &Expr, n: i64| {
        if n == 1 {
            e.clone()
        } else {
            Expr::pow(e.clone(), Expr::int(n))
        }
    };
    let bm1 = Expr::add(vec![arg_b.clone(), Expr::int(-1)]);
    let target_expr = Expr::mul(vec![
        Expr::add(vec![
            pow_or(&arg_a, q),
            Expr::mul(vec![Expr::int(-1), pow_or(&arg_b, p)]),
        ]),
        bm1.clone(),
    ]);
    let guards = log_quot_guards(&arg_a, &arg_b, base, var);
    let mut neq_exprs = vec![bm1];
    collect_denoms(&arg_a, var, &mut neq_exprs);
    collect_denoms(&arg_b, var, &mut neq_exprs);
    Ok(Some(SingleSqrtPlan {
        op,
        target_expr,
        rad_norm,
        rad_num: form.numer,
        rad_den: form.denom,
        pos_exprs: vec![arg_a, arg_b],
        neq_exprs,
        guards,
    }))
}

fn build_single_sqrt_plan(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<SingleSqrtPlan>, Unsupported> {
    for (o, l, r) in [(op, left, right), (op.converse(), right, left)] {
        if let Some(p) = try_log_single_rad(o, l, r, var)? {
            return Ok(Some(p));
        }
        if let Some(p) = try_log_quot_rad(o, l, r, var)? {
            return Ok(Some(p));
        }
    }
    let mut rad_opt = None;
    if !collect_single_sqrt(left, var, &mut rad_opt)
        || !collect_single_sqrt(right, var, &mut rad_opt)
    {
        return Ok(None);
    }
    let Some(rad_norm) = rad_opt else {
        return Ok(None);
    };
    let Some(form) = extract_rational(&rad_norm, var)? else {
        return Ok(None);
    };
    let diff = Expr::add(vec![
        left.clone(),
        Expr::mul(vec![Expr::int(-1), right.clone()]),
    ]);
    let mut guards =
        super::radical_eq::expression_guards(&Expr::rel(op, left.clone(), right.clone()), var);
    let mut neq_exprs = Vec::new();
    collect_denoms(left, var, &mut neq_exprs);
    collect_denoms(right, var, &mut neq_exprs);
    for d in &neq_exprs {
        push_unique(&mut guards, Constraint::non_zero(d.clone()));
    }
    Ok(Some(SingleSqrtPlan {
        op,
        target_expr: diff,
        rad_norm,
        rad_num: form.numer,
        rad_den: form.denom,
        pos_exprs: Vec::new(),
        neq_exprs,
        guards,
    }))
}

fn add_expr_roots(
    expr: &Expr,
    var: &SymbolId,
    critical: &mut Vec<QuadSurd>,
    chart: &mut Vec<ChartPoint>,
    is_pole: bool,
) -> Result<bool, Unsupported> {
    let poly_expr = if let Some(p) = single_sqrt_rational_poly(expr, &Expr::int(0)) {
        p
    } else if let Some(form) = extract_rational(expr, var)? {
        form.numer.to_expr(var)
    } else {
        return Ok(false);
    };
    let Some(poly) = UniPoly::from_expr(&poly_expr, var)? else {
        return Ok(false);
    };
    if !poly.is_zero() {
        critical.extend(roots_of(&poly)?);
        chart.extend(m2_sign_chart::poly_points(&poly, is_pole)?);
    }
    Ok(true)
}

fn plan_holds_at(
    plan: &SingleSqrtPlan,
    var: &SymbolId,
    pt: &QuadSurd,
) -> Result<bool, Unsupported> {
    let den = plan.rad_den.eval_surd(pt)?;
    if den.is_zero() {
        return Ok(false);
    }
    let g = plan.rad_num.eval_surd(pt)?.checked_div(&den)?;
    if g.sign_real()? == Ordering::Less {
        return Ok(false);
    }
    for e in &plan.pos_exprs {
        let Some(v) = eval_rad_val(e, var, &plan.rad_norm, pt, &g) else {
            return Ok(false);
        };
        if sign_rad(&v, &g) != Some(Ordering::Greater) {
            return Ok(false);
        }
    }
    for e in &plan.neq_exprs {
        let Some(v) = eval_rad_val(e, var, &plan.rad_norm, pt, &g) else {
            return Ok(false);
        };
        if sign_rad(&v, &g) == Some(Ordering::Equal) {
            return Ok(false);
        }
    }
    let Some(tv) = eval_rad_val(&plan.target_expr, var, &plan.rad_norm, pt, &g) else {
        return Ok(false);
    };
    Ok(sign_rad(&tv, &g).is_some_and(|s| holds(plan.op, s)))
}

fn solve_single_sqrt_plan(
    current: &Expr,
    problem: &Expr,
    orig_op: RelOp,
    plan: SingleSqrtPlan,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let mut critical = Vec::new();
    let mut chart_points = Vec::new();
    for (p, pole) in [(&plan.rad_num, false), (&plan.rad_den, true)] {
        if !p.is_zero() {
            critical.extend(roots_of(p)?);
            chart_points.extend(m2_sign_chart::poly_points(p, pole)?);
        }
    }
    if !add_expr_roots(
        &plan.target_expr,
        var,
        &mut critical,
        &mut chart_points,
        false,
    )? {
        return Ok(None);
    }
    for e in plan.pos_exprs.iter().chain(&plan.neq_exprs) {
        if !add_expr_roots(e, var, &mut critical, &mut chart_points, true)? {
            return Ok(None);
        }
    }
    let critical = sorted_roots(critical)?;
    chart_points.retain(|cp| {
        cp.pole
            || plan.rad_num.eval_surd(&cp.value).is_ok_and(|v| v.is_zero())
            || plan_target_is_zero(&plan, var, &cp.value)
    });
    let intervals = intervals_from_checks(
        &critical,
        |pt| plan_holds_at(&plan, var, pt),
        |pt| plan_holds_at(&plan, var, pt),
    )?;
    let chart_guards = plan.guards.clone();
    let mut result = finish(current, var, intervals, plan.guards)?;
    if let Some(out) = &mut result {
        out.step.args.extend(critical.iter().map(QuadSurd::to_expr));
    }
    m2_sign_chart::attach(result, problem, var, orig_op, chart_points, &chart_guards)
}

fn plan_target_is_zero(plan: &SingleSqrtPlan, var: &SymbolId, pt: &QuadSurd) -> bool {
    let Ok(den) = plan.rad_den.eval_surd(pt) else {
        return false;
    };
    if den.is_zero() {
        return false;
    }
    let Ok(g) = plan.rad_num.eval_surd(pt).and_then(|n| n.checked_div(&den)) else {
        return false;
    };
    eval_rad_val(&plan.target_expr, var, &plan.rad_norm, pt, &g).and_then(|v| sign_rad(&v, &g))
        == Some(Ordering::Equal)
}

fn split_three_sqrt_ineq(
    op: RelOp,
    left: &Expr,
    right: &Expr,
) -> Option<(RelOp, Expr, Expr, Expr)> {
    let one_sqrt = |e: &Expr| match e {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => Some(args[0].clone()),
        _ => None,
    };
    let sum_two = |e: &Expr| {
        let Expr::Add(xs) = e else { return None };
        let [a, b] = xs.as_slice() else { return None };
        Some((one_sqrt(a)?, one_sqrt(b)?))
    };
    if let (Some(a), Some((b, c))) = (one_sqrt(left), sum_two(right)) {
        return Some((op, a, b, c));
    }
    if let (Some((b, c)), Some(a)) = (sum_two(left), one_sqrt(right)) {
        return Some((op.converse(), a, b, c));
    }
    None
}

fn solve_three_sqrt_ineq(
    current: &Expr,
    problem: &Expr,
    orig_op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((eff_op, a, b, c)) = split_three_sqrt_ineq(orig_op, left, right) else {
        return Ok(None);
    };
    let (Some(pa), Some(pb), Some(pc)) = (
        UniPoly::from_expr(&a, var)?,
        UniPoly::from_expr(&b, var)?,
        UniPoly::from_expr(&c, var)?,
    ) else {
        return Ok(None);
    };
    let diff = pa.checked_sub(&pb)?.checked_sub(&pc)?;
    let conseq = diff
        .checked_mul(&diff)?
        .checked_sub(&pb.checked_mul(&pc)?.checked_scale(&Rat::from_i64(4))?)?;
    let mut critical = Vec::new();
    let mut chart_points = Vec::new();
    for p in [&pa, &pb, &pc, &conseq] {
        if !p.is_zero() {
            critical.extend(roots_of(p)?);
            chart_points.extend(m2_sign_chart::poly_points(p, false)?);
        }
    }
    let critical = sorted_roots(critical)?;
    let check_pt = |pt: &QuadSurd| -> Result<bool, Unsupported> {
        let (va, vb, vc) = (pa.eval_surd(pt)?, pb.eval_surd(pt)?, pc.eval_surd(pt)?);
        if va.sign_real()? == Ordering::Less
            || vb.sign_real()? == Ordering::Less
            || vc.sign_real()? == Ordering::Less
        {
            return Ok(false);
        }
        let v = RadVal {
            a: va.checked_sub(&vb)?.checked_sub(&vc)?,
            b: QuadSurd::from_rat(&Rat::from_i64(-2)),
        };
        Ok(sign_rad(&v, &vb.checked_mul(&vc)?).is_some_and(|s| holds(eff_op, s)))
    };
    let guards = vec![
        Constraint::non_negative(a),
        Constraint::non_negative(b),
        Constraint::non_negative(c),
    ];
    let intervals = intervals_from_checks(&critical, check_pt, check_pt)?;
    let chart_guards = guards.clone();
    let mut result = finish(current, var, intervals, guards)?;
    if let Some(out) = &mut result {
        out.step.args.extend(critical.iter().map(QuadSurd::to_expr));
    }
    m2_sign_chart::attach(result, problem, var, orig_op, chart_points, &chart_guards)
}

/// Solves extended single-sqrt rational, log-of-sqrt, and three-sqrt inequalities.
pub(super) fn solve_rad_ext(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((op, left, right)) = relation(problem) else {
        return Ok(None);
    };
    if op == RelOp::Eq {
        return Ok(None);
    }
    if let Some(out) = solve_three_sqrt_ineq(current, problem, op, left, right, var)? {
        return Ok(Some(out));
    }
    if let Some(plan) = build_single_sqrt_plan(op, left, right, var)? {
        return solve_single_sqrt_plan(current, problem, op, plan, var);
    }
    Ok(None)
}
