//! Variable-base logarithmic and exponential inequality solver via exact
//! polynomial rationalization on the admissible domain.
//!
//! Supported shapes (with `deg(B) >= 1`):
//! - `log_{B(x)}(A(x)) op c` (`c` integer in `-3..=4`)
//! - `log_{B(x)}(A(x)) op log_{B(x)}(C(x))`
//! - `B(x)^{P(x)} op B(x)^{Q(x)}`
//! - `log_a(B(x)) op log_{B(x)}(a^k)` (rational `a > 0, a != 1`, exact `k`)

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Constraint, Expr, FuncKind, RelOp, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::ineq_extra::{
    finish, flip_op, holds, intervals_from_checks, relation, roots_of, sorted_roots,
};
use super::kernels::KernelOutcome;
use super::m2_sign_chart::{self, ChartPoint};
use super::poly_extract::num_error;

const MAX_LOG_CONST_ABS: i32 = 4;

struct Rationalized {
    op: RelOp,
    equiv: UniPoly,
    pos_polys: Vec<UniPoly>,
    neq_polys: Vec<UniPoly>,
    guards: Vec<Constraint>,
}

/// Solves a variable-base logarithmic or exponential inequality on its exact domain.
pub(super) fn solve_varbase(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((op, left, right)) = relation(problem) else {
        return Ok(None);
    };
    let Some(plan) = parse_varbase(op, left, right, var)? else {
        return Ok(None);
    };
    let mut critical = roots_of(&plan.equiv)?;
    let mut chart_points: Vec<ChartPoint> = m2_sign_chart::poly_points(&plan.equiv, false)?;
    for p in &plan.pos_polys {
        let rs = roots_of(p)?;
        critical.extend(rs);
        chart_points.extend(m2_sign_chart::poly_points(p, true)?);
    }
    for p in &plan.neq_polys {
        let rs = roots_of(p)?;
        critical.extend(rs);
        chart_points.extend(m2_sign_chart::poly_points(p, true)?);
    }
    let critical = sorted_roots(critical)?;
    let in_domain = |pt: &QuadSurd| -> Result<bool, Unsupported> {
        for p in &plan.pos_polys {
            if p.eval_surd(pt)?.sign_real()? != Ordering::Greater {
                return Ok(false);
            }
        }
        for p in &plan.neq_polys {
            if p.eval_surd(pt)?.sign_real()? == Ordering::Equal {
                return Ok(false);
            }
        }
        Ok(true)
    };
    let intervals = intervals_from_checks(
        &critical,
        |sample| {
            if !in_domain(sample)? {
                return Ok(false);
            }
            Ok(holds(plan.op, plan.equiv.eval_surd(sample)?.sign_real()?))
        },
        |root| {
            if !in_domain(root)? {
                return Ok(false);
            }
            Ok(holds(plan.op, plan.equiv.eval_surd(root)?.sign_real()?))
        },
    )?;
    let chart_guards = plan.guards.clone();
    let mut result = finish(current, var, intervals, plan.guards)?;
    if let Some(out) = &mut result {
        out.step.args.extend(critical.iter().map(QuadSurd::to_expr));
    }
    let attached = m2_sign_chart::attach(result, problem, var, op, chart_points, &chart_guards)?;
    Ok(attached)
}

fn parse_varbase(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<Rationalized>, Unsupported> {
    if let Some(r) = try_varbase_log_const(op, left, right, var)? {
        return Ok(Some(r));
    }
    if let Some(r) = try_varbase_log_const(flip_op(op), right, left, var)? {
        return Ok(Some(r));
    }
    if let Some(r) = try_varbase_log_log(op, left, right, var)? {
        return Ok(Some(r));
    }
    if let Some(r) = try_recip_log_base(op, left, right, var)? {
        return Ok(Some(r));
    }
    if let Some(r) = try_recip_log_base(flip_op(op), right, left, var)? {
        return Ok(Some(r));
    }
    try_varbase_exp_exp(op, left, right, var)
}

fn log_pair(expr: &Expr) -> Option<(&Expr, &Expr)> {
    match expr {
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => Some((&args[0], &args[1])),
        _ => None,
    }
}

fn log_const_base(expr: &Expr) -> Option<(&Expr, Rat)> {
    match expr {
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => Some((&args[0], Rat::from_i64(10))),
        Expr::Func(FuncKind::Log, args) if args.len() == 2 && args[1].free_symbols().is_empty() => {
            let b = const_rat(&args[1])?;
            (b.is_positive() && !b.is_one()).then_some((&args[0], b))
        }
        _ => None,
    }
}

fn const_rat(expr: &Expr) -> Option<Rat> {
    match canon(expr).ok()? {
        Expr::Int(v) => Some(Rat::from_int(v)),
        Expr::Rat(r) => Some(r),
        _ => None,
    }
}

fn const_int_i32(expr: &Expr) -> Option<i32> {
    let r = const_rat(expr)?;
    r.is_integer()
        .then(|| i32::try_from(r.numer().to_i64()?).ok())
        .flatten()
}

fn poly_pow(base: &UniPoly, exp: u32) -> Result<UniPoly, Unsupported> {
    let mut acc = UniPoly::one();
    for _ in 0..exp {
        acc = acc.checked_mul(base)?;
    }
    Ok(acc)
}

fn base_minus_one(base: &UniPoly) -> Result<UniPoly, Unsupported> {
    base.checked_sub(&UniPoly::one())
}

fn try_varbase_log_const(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<Rationalized>, Unsupported> {
    let Some((arg_e, base_e)) = log_pair(left) else {
        return Ok(None);
    };
    if !base_e.free_symbols().contains(var) || !right.free_symbols().is_empty() {
        return Ok(None);
    }
    let Some(c) = const_int_i32(right) else {
        return Ok(None);
    };
    if c.abs() > MAX_LOG_CONST_ABS {
        return Ok(None);
    }
    let (Some(base), Some(arg)) = (
        UniPoly::from_expr(base_e, var)?,
        UniPoly::from_expr(arg_e, var)?,
    ) else {
        return Ok(None);
    };
    if base.degree().unwrap_or(0) == 0 {
        return Ok(None);
    }
    let b_m1 = base_minus_one(&base)?;
    let diff = if c >= 0 {
        let b_pow = poly_pow(&base, c as u32)?;
        arg.checked_sub(&b_pow)?
    } else {
        let b_pow = poly_pow(&base, c.unsigned_abs())?;
        arg.checked_mul(&b_pow)?.checked_sub(&UniPoly::one())?
    };
    let equiv = b_m1.checked_mul(&diff)?;
    let guards = vec![
        Constraint::positive(base_e.clone()),
        Constraint::non_zero(b_m1.to_expr(var)),
        Constraint::positive(arg_e.clone()),
    ];
    Ok(Some(Rationalized {
        op,
        equiv,
        pos_polys: vec![base, arg],
        neq_polys: vec![b_m1],
        guards,
    }))
}

fn try_varbase_log_log(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<Rationalized>, Unsupported> {
    let (Some((arg_l, base_l)), Some((arg_r, base_r))) = (log_pair(left), log_pair(right)) else {
        return Ok(None);
    };
    if !base_l.free_symbols().contains(var) {
        return Ok(None);
    }
    let (Some(bl), Some(br), Some(al), Some(ar)) = (
        UniPoly::from_expr(base_l, var)?,
        UniPoly::from_expr(base_r, var)?,
        UniPoly::from_expr(arg_l, var)?,
        UniPoly::from_expr(arg_r, var)?,
    ) else {
        return Ok(None);
    };
    if bl != br || bl.degree().unwrap_or(0) == 0 {
        return Ok(None);
    }
    let b_m1 = base_minus_one(&bl)?;
    let equiv = b_m1.checked_mul(&al.checked_sub(&ar)?)?;
    let guards = vec![
        Constraint::positive(base_l.clone()),
        Constraint::non_zero(b_m1.to_expr(var)),
        Constraint::positive(arg_l.clone()),
        Constraint::positive(arg_r.clone()),
    ];
    Ok(Some(Rationalized {
        op,
        equiv,
        pos_polys: vec![bl, al, ar],
        neq_polys: vec![b_m1],
        guards,
    }))
}

fn try_varbase_exp_exp(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<Rationalized>, Unsupported> {
    let (Expr::Pow(bl_e, pl_e), Expr::Pow(br_e, pr_e)) = (left, right) else {
        return Ok(None);
    };
    if !bl_e.free_symbols().contains(var) {
        return Ok(None);
    }
    if !pl_e.free_symbols().contains(var) && !pr_e.free_symbols().contains(var) {
        return Ok(None);
    }
    let (Some(bl), Some(br), Some(pl), Some(pr)) = (
        UniPoly::from_expr(bl_e, var)?,
        UniPoly::from_expr(br_e, var)?,
        UniPoly::from_expr(pl_e, var)?,
        UniPoly::from_expr(pr_e, var)?,
    ) else {
        return Ok(None);
    };
    if bl != br || bl.degree().unwrap_or(0) == 0 {
        return Ok(None);
    }
    let b_m1 = base_minus_one(&bl)?;
    let equiv = b_m1.checked_mul(&pl.checked_sub(&pr)?)?;
    let guards = vec![Constraint::positive(bl_e.as_ref().clone())];
    Ok(Some(Rationalized {
        op,
        equiv,
        pos_polys: vec![bl],
        neq_polys: Vec::new(),
        guards,
    }))
}

fn exact_int_log(target: &Rat, base: &Rat) -> Option<i32> {
    if !target.is_positive() || !base.is_positive() || base.is_one() {
        return None;
    }
    (-8..=8).find(|&k| base.checked_pow(k).ok().as_ref() == Some(target))
}

/// Recognizes `log_a(B(x)) op log_{B(x)}(a^k)` where `a > 0, a != 1` is rational,
/// `B(x)` is a polynomial, and either `k < 0` or `k = m^2` is a perfect square.
fn try_recip_log_base(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<Rationalized>, Unsupported> {
    let (Some((arg_l, a)), Some((arg_r, base_r))) = (log_const_base(left), log_pair(right)) else {
        return Ok(None);
    };
    if !base_r.free_symbols().contains(var) || !arg_r.free_symbols().is_empty() {
        return Ok(None);
    }
    let Some(target) = const_rat(arg_r) else {
        return Ok(None);
    };
    let Some(k) = exact_int_log(&target, &a) else {
        return Ok(None);
    };
    let (Some(b_l), Some(b_r)) = (
        UniPoly::from_expr(arg_l, var)?,
        UniPoly::from_expr(base_r, var)?,
    ) else {
        return Ok(None);
    };
    if b_l != b_r || b_l.degree().unwrap_or(0) == 0 {
        return Ok(None);
    }
    let b_m1 = base_minus_one(&b_l)?;
    let eff_op = if a < Rat::one() { flip_op(op) } else { op };
    let equiv = if k <= 0 {
        b_m1.clone()
    } else {
        let m = (k as f64).sqrt().round() as i32;
        if m * m != k {
            return Ok(None);
        }
        let a_hi = a.checked_pow(m).map_err(num_error)?;
        let a_lo = a.checked_pow(-m).map_err(num_error)?;
        let f1 = b_l.checked_sub(&UniPoly::constant(a_hi))?;
        let f2 = b_l.checked_sub(&UniPoly::constant(a_lo))?;
        b_m1.checked_mul(&f1)?.checked_mul(&f2)?
    };
    let guards = vec![
        Constraint::positive(base_r.clone()),
        Constraint::non_zero(b_m1.to_expr(var)),
    ];
    Ok(Some(Rationalized {
        op: eff_op,
        equiv,
        pos_polys: vec![b_l],
        neq_polys: vec![b_m1],
        guards,
    }))
}
