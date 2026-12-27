//! Common-base exponential products & power-log inequalities reducing to `P(log_B(x)) op 0`.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{
    Bound, Condition, Constraint, Endpoint, Expr, FuncKind, Interval, MathConst, RelOp, SymbolId,
    Unsupported,
};
use crate::canon::interval::coalesce_intervals;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::exp_subst_common::{const_base_primes, eval_const_rat, rat_prime_vec, vec_ratio};
use super::ineq_extra::{finish, flip_op, holds, intervals_from_checks, sorted_roots};
use super::kernels::KernelOutcome;
use super::m2_sign_chart::{self, ChartPoint};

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

fn find_log_x_base(expr: &Expr, var: &SymbolId) -> Option<Rat> {
    if let Some((arg, base)) = log_parts(expr) {
        let is_x = matches!(arg, Expr::Symbol(s) if s == var)
            || matches!(arg, Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && matches!(&a[0], Expr::Symbol(s) if s == var));
        if is_x {
            let b = eval_const_rat(&base)?;
            if b.is_positive() && !b.is_one() {
                return Some(b);
            }
        }
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(|x| find_log_x_base(x, var))
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            find_log_x_base(a, var).or_else(|| find_log_x_base(b, var))
        }
        _ => None,
    }
}

fn poly_in_log_x(expr: &Expr, var: &SymbolId, base_primes: &BTreeMap<i64, Rat>) -> Option<UniPoly> {
    if let Some(r) = eval_const_rat(expr) {
        return UniPoly::from_coeffs(vec![r]).ok();
    }
    if let Some((arg, base)) = log_parts(expr) {
        let base_ratio = vec_ratio(base_primes, &const_base_primes(&base)?)?;
        let arg_scale = match arg {
            Expr::Symbol(s) if s == var => Rat::one(),
            Expr::Func(FuncKind::Sqrt, a)
                if a.len() == 1 && matches!(&a[0], Expr::Symbol(s) if s == var) =>
            {
                Rat::new(Int::one(), Int::from_i64(2)).ok()?
            }
            _ => return None,
        };
        return UniPoly::from_coeffs(vec![Rat::zero(), arg_scale.checked_mul(&base_ratio).ok()?])
            .ok();
    }
    match expr {
        Expr::Add(xs) => xs.iter().try_fold(UniPoly::zero(), |acc, x| {
            acc.checked_add(&poly_in_log_x(x, var, base_primes)?).ok()
        }),
        Expr::Mul(xs) => xs
            .iter()
            .try_fold(UniPoly::from_coeffs(vec![Rat::one()]).ok()?, |acc, x| {
                acc.checked_mul(&poly_in_log_x(x, var, base_primes)?).ok()
            }),
        Expr::Pow(b, e) => {
            let k = eval_const_rat(e)
                .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
                .and_then(|v| u32::try_from(v).ok())
                .filter(|&k| (1..=4).contains(&k))?;
            let base_p = poly_in_log_x(b, var, base_primes)?;
            (0..k).try_fold(UniPoly::from_coeffs(vec![Rat::one()]).ok()?, |acc, _| {
                acc.checked_mul(&base_p).ok()
            })
        }
        _ => None,
    }
}

fn decompose_exp_poly_log(
    expr: &Expr,
    scale: &UniPoly,
    var: &SymbolId,
    log_bp: &BTreeMap<i64, Rat>,
    out: &mut BTreeMap<i64, UniPoly>,
) -> Option<()> {
    if let Some(r) = eval_const_rat(expr) {
        for (p, m) in rat_prime_vec(&r)? {
            let prev = out.remove(&p).unwrap_or_else(UniPoly::zero);
            out.insert(p, prev.checked_add(&scale.checked_scale(&m).ok()?).ok()?);
        }
        return Some(());
    }
    match expr {
        Expr::Mul(xs) => xs
            .iter()
            .try_for_each(|x| decompose_exp_poly_log(x, scale, var, log_bp, out)),
        Expr::Pow(b, e) => {
            let next = scale.checked_mul(&poly_in_log_x(e, var, log_bp)?).ok()?;
            decompose_exp_poly_log(b, &next, var, log_bp, out)
        }
        _ => None,
    }
}

fn poly_const_ratio(a: &UniPoly, b: &UniPoly) -> Option<Rat> {
    let deg = b.degree()?;
    if a.degree() != Some(deg) {
        return None;
    }
    let ratio = a.coeff(deg).checked_div(&b.coeff(deg)).ok()?;
    (0..=deg)
        .all(|k| {
            b.coeff(k)
                .checked_mul(&ratio)
                .ok()
                .is_some_and(|v| v == a.coeff(k))
        })
        .then_some(ratio)
}

fn try_power_log_x(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
    base_r: &Rat,
    log_bp: &BTreeMap<i64, Rat>,
) -> Option<(RelOp, UniPoly)> {
    let c = eval_const_rat(rhs)?;
    if !c.is_positive() {
        return None;
    }
    let (inner, root_scale) = match lhs {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            (&a[0], Rat::new(Int::one(), Int::from_i64(2)).ok()?)
        }
        other => (other, Rat::one()),
    };
    let Expr::Pow(b, e) = inner else { return None };
    if !matches!(b.as_ref(), Expr::Symbol(s) if s == var) {
        return None;
    }
    let ep = poly_in_log_x(e, var, log_bp)?;
    let lhs_poly = UniPoly::from_coeffs(vec![Rat::zero(), root_scale])
        .ok()?
        .checked_mul(&ep)
        .ok()?;
    let log_c = vec_ratio(&rat_prime_vec(&c)?, log_bp)?;
    let diff = lhs_poly
        .checked_sub(&UniPoly::from_coeffs(vec![log_c]).ok()?)
        .ok()?;
    Some((
        if *base_r > Rat::one() {
            op
        } else {
            flip_op(op)
        },
        diff,
    ))
}

fn build_poly_log_x(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<(RelOp, UniPoly, Rat)> {
    let base_r = find_log_x_base(left, var).or_else(|| find_log_x_base(right, var))?;
    let log_bp = rat_prime_vec(&base_r)?;
    if let Some((eff_op, poly)) = try_power_log_x(op, left, right, var, &base_r, &log_bp)
        .or_else(|| try_power_log_x(flip_op(op), right, left, var, &base_r, &log_bp))
    {
        return Some((eff_op, poly, base_r));
    }
    let mut map = BTreeMap::new();
    let one = UniPoly::from_coeffs(vec![Rat::one()]).ok()?;
    let neg1 = UniPoly::from_coeffs(vec![Rat::from_i64(-1)]).ok()?;
    decompose_exp_poly_log(left, &one, var, &log_bp, &mut map)?;
    decompose_exp_poly_log(right, &neg1, var, &log_bp, &mut map)?;
    let non_zero: Vec<(i64, UniPoly)> = map.into_iter().filter(|(_, p)| !p.is_zero()).collect();
    let (p0, e0) = non_zero.first()?.clone();
    if e0.degree().is_none_or(|d| d == 0 || d > 4) {
        return None;
    }
    let mut powers = BTreeMap::from([(p0, Rat::one())]);
    for (p, ep) in non_zero.iter().skip(1) {
        powers.insert(*p, poly_const_ratio(ep, &e0)?);
    }
    let effective = match crate::num::power_product::compare_to_one(&powers)? {
        core::cmp::Ordering::Greater => op,
        core::cmp::Ordering::Less => flip_op(op),
        core::cmp::Ordering::Equal => return None,
    };
    Some((effective, e0, base_r))
}

fn map_t_to_x(base_r: &Rat, t: &QuadSurd) -> Option<QuadSurd> {
    if !t.b().is_zero() {
        return None;
    }
    let twice = t.a().checked_mul(&Rat::from_i64(2)).ok()?;
    let k2 = twice
        .is_integer()
        .then(|| twice.numer().to_i64())
        .flatten()?;
    let k2i = i32::try_from(k2).ok().filter(|v| (-24..=24).contains(v))?;
    QuadSurd::from_sqrt_rat(&base_r.checked_pow(k2i).ok()?).ok()
}

fn map_t_bound(b: &Bound, base_r: &Rat, increasing: bool) -> Option<Bound> {
    match b.endpoint() {
        Endpoint::NegInf => Some(if increasing {
            Bound::open(Expr::int(0))
        } else {
            Bound::pos_inf()
        }),
        Endpoint::PosInf => Some(if increasing {
            Bound::pos_inf()
        } else {
            Bound::open(Expr::int(0))
        }),
        Endpoint::Finite(e) => {
            let q = QuadSurd::try_from_expr(e).ok()??;
            let val = map_t_to_x(base_r, &q)?.to_expr();
            Some(if b.is_inclusive() {
                Bound::closed(val)
            } else {
                Bound::open(val)
            })
        }
    }
}

pub(super) fn solve_poly_log_x(
    current: &Expr,
    problem: &Expr,
    orig_op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((eff_op, poly, base_r)) = build_poly_log_x(orig_op, left, right, var) else {
        return Ok(None);
    };
    let Some(t_crit) = super::param_cells::certified_roots(&poly) else {
        return Ok(None);
    };
    let t_intervals = intervals_from_checks(
        &t_crit,
        |s| Ok(holds(eff_op, poly.eval_surd(s)?.sign_real()?)),
        |r| Ok(holds(eff_op, poly.eval_surd(r)?.sign_real()?)),
    )?;
    let inc = base_r > Rat::one();
    let mut x_intervals = Vec::new();
    for iv in t_intervals {
        let (Some(b1), Some(b2)) = (
            map_t_bound(iv.lower(), &base_r, inc),
            map_t_bound(iv.upper(), &base_r, inc),
        ) else {
            return Ok(None);
        };
        x_intervals.push(if inc {
            Interval::new(b1, b2)?
        } else {
            Interval::new(b2, b1)?
        });
    }
    let intervals = coalesce_intervals(x_intervals, &Condition::empty())?;
    let chart_guards = vec![Constraint::positive(Expr::Symbol(var.clone()))];
    let mut guards = chart_guards.clone();
    for g in super::radical_eq::expression_guards(problem, var)
        .into_iter()
        .chain(super::log_eq::log_guards(problem, var))
    {
        if !guards.contains(&g) {
            guards.push(g);
        }
    }
    let zero = QuadSurd::from_rat(&Rat::zero());
    let mut x_crit = vec![zero.clone()];
    let mut chart_points = vec![ChartPoint::simple(zero, true)];
    for tr in &t_crit {
        let Some(xq) = map_t_to_x(&base_r, tr) else {
            return Ok(None);
        };
        chart_points.push(ChartPoint::simple(xq.clone(), false));
        x_crit.push(xq);
    }
    let x_crit = sorted_roots(x_crit)?;
    let mut result = finish(current, var, intervals, guards)?;
    if let Some(out) = &mut result {
        out.step.args.extend(x_crit.iter().map(QuadSurd::to_expr));
    }
    let result = m2_sign_chart::attach(result, problem, var, orig_op, chart_points, &chart_guards)?;
    if let Some(out) = result {
        if let Some(crit_step) = super::ineq_steps::critical_points(current, var, &x_crit) {
            return Ok(Some(super::ineq_steps::prepend(out, vec![crit_step])));
        }
        return Ok(Some(out));
    }
    Ok(None)
}
