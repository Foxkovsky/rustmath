//! Radical-pair (`root_n(A) op root_n(B)`), signed three-sqrt (`sqrt(A)+sqrt(B)-sqrt(C) op 0`),
//! and `sqrt(c + d*|p*x + q|) op k` inequality solvers.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Constraint, Expr, FuncKind, RelOp, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::ineq_extra::{
    finish, flip_op, holds, intervals_from_checks, relation, roots_of, sorted_roots,
};
use super::ineq_rad_val::{RadVal, sign_rad};
use super::ineq_steps::parse_radical_term;
use super::kernels::KernelOutcome;
use super::m2_sign_chart;

/// Entry point for extended radical-pair and sqrt-of-abs inequalities.
pub(super) fn solve_rad_pair(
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
    if let Some(out) = solve_same_root_pair(current, problem, op, left, right, var)? {
        return Ok(Some(out));
    }
    if let Some(out) = solve_three_sqrt_zero(current, problem, op, left, right, var)? {
        return Ok(Some(out));
    }
    solve_sqrt_linear_abs(current, problem, op, left, right, var)
}

/// Solves `root_n(A(x)) op root_n(B(x))` for `n == 2` or odd `n in 3..=7`.
fn solve_same_root_pair(
    current: &Expr,
    problem: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let (Some((dl, al)), Some((dr, ar))) = (parse_radical_term(left), parse_radical_term(right))
    else {
        return Ok(None);
    };
    if dl != dr || (dl != 2 && dl.is_multiple_of(2)) {
        return Ok(None);
    }
    let (Some(pa), Some(pb)) = (UniPoly::from_expr(&al, var)?, UniPoly::from_expr(&ar, var)?)
    else {
        return Ok(None);
    };
    let diff = pa.checked_sub(&pb)?;
    let mut crit = Vec::new();
    let mut chart_points = Vec::new();
    for p in [&pa, &pb, &diff] {
        if !p.is_zero() {
            crit.extend(roots_of(p)?);
            chart_points.extend(m2_sign_chart::poly_points(p, false)?);
        }
    }
    let critical = sorted_roots(crit)?;
    let even = dl.is_multiple_of(2);
    let check_pt = |pt: &QuadSurd| -> Result<bool, Unsupported> {
        let va = pa.eval_surd(pt)?;
        let vb = pb.eval_surd(pt)?;
        if even && (va.sign_real()? == Ordering::Less || vb.sign_real()? == Ordering::Less) {
            return Ok(false);
        }
        Ok(holds(op, va.checked_sub(&vb)?.sign_real()?))
    };
    let guards = if even {
        vec![Constraint::non_negative(al), Constraint::non_negative(ar)]
    } else {
        Vec::new()
    };
    let intervals = intervals_from_checks(&critical, check_pt, check_pt)?;
    let chart_guards = guards.clone();
    let mut result = finish(current, var, intervals, guards)?;
    if let Some(out) = &mut result {
        out.step.args.extend(critical.iter().map(QuadSurd::to_expr));
    }
    m2_sign_chart::attach(result, problem, var, op, chart_points, &chart_guards)
}

fn signed_sqrt(term: &Expr) -> Option<(bool, Expr)> {
    if let Expr::Func(FuncKind::Sqrt, args) = term
        && args.len() == 1
    {
        return Some((true, args[0].clone()));
    }
    if let Expr::Mul(xs) = term
        && xs.len() == 2
        && as_rat(&xs[0]) == Some(Rat::from_i64(-1))
        && let Expr::Func(FuncKind::Sqrt, args) = &xs[1]
        && args.len() == 1
    {
        return Some((false, args[0].clone()));
    }
    None
}

fn collect_sqrt_const(
    expr: &Expr,
    sign: i8,
    pos: &mut Vec<Expr>,
    neg: &mut Vec<Expr>,
    c_sum: &mut Rat,
    depth: usize,
) -> Option<()> {
    if depth > 64 {
        return None;
    }
    if let Expr::Add(terms) = expr {
        for t in terms {
            collect_sqrt_const(t, sign, pos, neg, c_sum, depth + 1)?;
        }
        return Some(());
    }
    if let Some(r) = as_rat(expr).or_else(|| canon(expr).ok().and_then(|c| as_rat(&c))) {
        let signed = if sign < 0 { r.neg_val() } else { r };
        *c_sum = c_sum.checked_add(&signed).ok()?;
        return Some(());
    }
    let (is_pos, arg) = signed_sqrt(expr)?;
    let eff_pos = if sign < 0 { !is_pos } else { is_pos };
    if eff_pos {
        pos.push(arg);
    } else {
        neg.push(arg);
    }
    Some(())
}

fn parse_three_sqrt_zero(
    op: RelOp,
    left: &Expr,
    right: &Expr,
) -> Option<(Expr, Expr, Expr, RelOp)> {
    let (mut pos, mut neg) = (Vec::new(), Vec::new());
    let mut c_sum = Rat::zero();
    collect_sqrt_const(left, 1, &mut pos, &mut neg, &mut c_sum, 0)?;
    collect_sqrt_const(right, -1, &mut pos, &mut neg, &mut c_sum, 0)?;
    let total_rads = pos.len() + neg.len();
    if total_rads == 2 && !c_sum.is_zero() {
        let c_sq = Expr::Rat(c_sum.checked_mul(&c_sum).ok()?);
        if c_sum.is_positive() {
            pos.push(c_sq);
        } else {
            neg.push(c_sq);
        }
    } else if !(total_rads == 3 && c_sum.is_zero()) {
        return None;
    }
    match (pos.len(), neg.len()) {
        (2, 1) => Some((
            neg.swap_remove(0),
            pos.swap_remove(0),
            pos.swap_remove(0),
            flip_op(op),
        )),
        (1, 2) => Some((
            pos.swap_remove(0),
            neg.swap_remove(0),
            neg.swap_remove(0),
            op,
        )),
        _ => None,
    }
}

/// Solves `sqrt(A) + sqrt(B) - sqrt(C) op 0` (and opposite sign) by isolating the lone sqrt.
fn solve_three_sqrt_zero(
    current: &Expr,
    problem: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((a, b, c, op_a)) = parse_three_sqrt_zero(op, left, right) else {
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
    let mut crit = Vec::new();
    let mut chart_points = Vec::new();
    for p in [&pa, &pb, &pc, &conseq] {
        if !p.is_zero() {
            crit.extend(roots_of(p)?);
            chart_points.extend(m2_sign_chart::poly_points(p, false)?);
        }
    }
    let critical = sorted_roots(crit)?;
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
        Ok(sign_rad(&v, &vb.checked_mul(&vc)?).is_some_and(|s| holds(op_a, s)))
    };
    let guards: Vec<Constraint> = [a, b, c]
        .into_iter()
        .filter(|e| !e.free_symbols().is_empty())
        .map(Constraint::non_negative)
        .collect();
    let intervals = intervals_from_checks(&critical, check_pt, check_pt)?;
    let chart_guards = guards.clone();
    let mut result = finish(current, var, intervals, guards)?;
    if let Some(out) = &mut result {
        out.step.args.extend(critical.iter().map(QuadSurd::to_expr));
    }
    m2_sign_chart::attach(result, problem, var, op, chart_points, &chart_guards)
}

/// Parses `c + d * |p*x + q|` with rational `c, d, p, q` (`d != 0, p != 0`).
pub(crate) fn parse_affine_abs(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat, UniPoly)> {
    let terms: &[Expr] = match expr {
        Expr::Add(xs) => xs,
        other => core::slice::from_ref(other),
    };
    let mut c = Rat::zero();
    let mut abs_part: Option<(Rat, UniPoly)> = None;
    for t in terms {
        if let Some(r) = as_rat(t) {
            c = c.checked_add(&r).ok()?;
            continue;
        }
        let (coeff, inner) = scaled_abs(t)?;
        if abs_part.is_some() {
            return None;
        }
        let poly = UniPoly::from_expr(&inner, var).ok()??;
        if poly.degree() != Some(1) {
            return None;
        }
        abs_part = Some((coeff, poly));
    }
    let (d, poly) = abs_part?;
    (!d.is_zero()).then_some((c, d, poly))
}

fn scaled_abs(expr: &Expr) -> Option<(Rat, Expr)> {
    if let Expr::Func(FuncKind::Abs, args) = expr
        && args.len() == 1
    {
        return Some((Rat::one(), args[0].clone()));
    }
    let Expr::Mul(xs) = expr else { return None };
    let mut coeff = Rat::one();
    let mut inner = None;
    for x in xs {
        if let Some(r) = as_rat(x) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if let Expr::Func(FuncKind::Abs, args) = x
            && args.len() == 1
            && inner.is_none()
        {
            inner = Some(args[0].clone());
        } else {
            return None;
        }
    }
    Some((coeff, inner?))
}

/// Solves `sqrt(c + d * |p*x + q|) op k` for rational `c, d, p, q, k`.
fn solve_sqrt_linear_abs(
    current: &Expr,
    problem: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let (eff_op, rad, k_expr) = match (parse_radical_term(left), parse_radical_term(right)) {
        (Some((2, r)), None) if right.free_symbols().is_empty() => (op, r, right),
        (None, Some((2, r))) if left.free_symbols().is_empty() => (flip_op(op), r, left),
        _ => return Ok(None),
    };
    let Some(k) = as_rat(&canon(k_expr)?) else {
        return Ok(None);
    };
    let Some((c, d, lin)) = parse_affine_abs(&rad, var) else {
        return Ok(None);
    };
    let k2 = k.checked_mul(&k).map_err(super::poly_extract::num_error)?;
    let mut crit = roots_of(&lin)?;
    for sign in [Rat::one(), Rat::from_i64(-1)] {
        let d_signed = d
            .checked_mul(&sign)
            .map_err(super::poly_extract::num_error)?;
        let branch_zero = lin
            .checked_scale(&d_signed)?
            .checked_add(&UniPoly::constant(c.clone()))?;
        crit.extend(roots_of(&branch_zero)?);
        if !k.is_negative() {
            let branch_k2 = branch_zero.checked_sub(&UniPoly::constant(k2.clone()))?;
            crit.extend(roots_of(&branch_k2)?);
        }
    }
    let critical = sorted_roots(crit)?;
    let check_pt = |pt: &QuadSurd| -> Result<bool, Unsupported> {
        let lval = lin.eval_surd(pt)?;
        let abs_l = if lval.sign_real()? == Ordering::Less {
            QuadSurd::from_rat(&Rat::zero()).checked_sub(&lval)?
        } else {
            lval
        };
        let u = QuadSurd::from_rat(&c).checked_add(&QuadSurd::from_rat(&d).checked_mul(&abs_l)?)?;
        if u.sign_real()? == Ordering::Less {
            return Ok(false);
        }
        let cmp = if k.is_negative() {
            Ordering::Greater
        } else {
            u.checked_sub(&QuadSurd::from_rat(&k2))?.sign_real()?
        };
        Ok(holds(eff_op, cmp))
    };
    let guards = vec![Constraint::non_negative(rad)];
    let chart_points = m2_sign_chart::points_of(critical.iter().cloned());
    let intervals = intervals_from_checks(&critical, check_pt, check_pt)?;
    let chart_guards = guards.clone();
    let mut result = finish(current, var, intervals, guards)?;
    if let Some(out) = &mut result {
        out.step.args.extend(critical.iter().map(QuadSurd::to_expr));
    }
    m2_sign_chart::attach(result, problem, var, op, chart_points, &chart_guards)
}
