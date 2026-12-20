//! Independent TCB verifier for high-degree (`total_degree > 8`) factored
//! polynomial and rational inequalities `c * prod_i (p_i(x))^{e_i} op 0`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Bound, Expr, Interval, RelOp, SymbolId, VerifyFailure};
use crate::canon::interval::coalesce_intervals;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::interval_scan::{rel_parts, roots_of, sorted_critical};
use super::obligations::VerificationContext;
use super::{domain_check, exact_eval};

const MAX_FACTORS: usize = 16;
const MAX_EXP_ABS: i64 = 32;
const MAX_FACTOR_DEGREE: usize = 4;

struct VerifyFactor {
    poly: UniPoly,
    exp: i64,
}

struct VerifyFactored {
    op: RelOp,
    coeff_sign: i8,
    factors: Vec<VerifyFactor>,
}

fn flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Le => RelOp::Ge,
        RelOp::Gt => RelOp::Lt,
        RelOp::Ge => RelOp::Le,
        other => other,
    }
}

fn collect_factors(
    expr: &Expr,
    var: &SymbolId,
    mult_exp: i64,
    coeff: &mut Rat,
    out: &mut Vec<VerifyFactor>,
) -> Option<()> {
    if out.len() > MAX_FACTORS {
        return None;
    }
    if let Some(r) = exact_eval::constant_rational(expr) {
        if r.is_zero() {
            return None;
        }
        let p = i32::try_from(mult_exp).ok()?;
        *coeff = coeff.checked_mul(&r.checked_pow(p).ok()?).ok()?;
        return Some(());
    }
    match expr {
        Expr::Mul(items) if !items.is_empty() => {
            for item in items {
                collect_factors(item, var, mult_exp, coeff, out)?;
            }
            Some(())
        }
        Expr::Pow(base, exp) => {
            let Expr::Int(k) = exp.as_ref() else {
                return None;
            };
            let combined = mult_exp.checked_mul(k.to_i64()?)?;
            if combined == 0 || combined.abs() > MAX_EXP_ABS {
                return None;
            }
            collect_factors(base, var, combined, coeff, out)
        }
        _ => {
            let poly = UniPoly::from_expr(expr, var).ok()??;
            let deg = poly.degree()?;
            if deg == 0 || deg > MAX_FACTOR_DEGREE {
                return None;
            }
            out.push(VerifyFactor {
                poly,
                exp: mult_exp,
            });
            Some(())
        }
    }
}

fn parse_factored(problem: &Expr, var: &SymbolId) -> Option<VerifyFactored> {
    let (raw_op, left, right) = rel_parts(problem)?;
    if matches!(raw_op, RelOp::Eq | RelOp::Neq) {
        return None;
    }
    let (op, target) = if exact_eval::constant_rational(right).is_some_and(|r| r.is_zero()) {
        (raw_op, left)
    } else if exact_eval::constant_rational(left).is_some_and(|r| r.is_zero()) {
        (flip_op(raw_op), right)
    } else {
        return None;
    };
    let mut coeff = Rat::one();
    let mut factors = Vec::new();
    collect_factors(target, var, 1, &mut coeff, &mut factors)?;
    if factors.is_empty() || coeff.is_zero() {
        return None;
    }
    let total_deg: u64 = factors.iter().try_fold(0u64, |acc, f| {
        let deg = u64::try_from(f.poly.degree()?).ok()?;
        acc.checked_add(deg.checked_mul(f.exp.unsigned_abs())?)
    })?;
    if total_deg <= 8 {
        return None;
    }
    Some(VerifyFactored {
        op,
        coeff_sign: if coeff.is_positive() { 1 } else { -1 },
        factors,
    })
}

fn eval_poly(poly: &UniPoly, x: &QuadSurd) -> Option<QuadSurd> {
    let deg = poly.degree()?;
    let mut acc = QuadSurd::from_rat(&poly.coeff(deg));
    for i in (0..deg).rev() {
        acc = acc.checked_mul(x).ok()?;
        acc = acc.checked_add(&QuadSurd::from_rat(&poly.coeff(i))).ok()?;
    }
    Some(acc)
}

fn eval_sign(form: &VerifyFactored, x: &QuadSurd) -> Option<i8> {
    let mut sign = form.coeff_sign;
    for f in &form.factors {
        let val = eval_poly(&f.poly, x)?;
        match val.sign_real().ok()? {
            Ordering::Equal => return None,
            Ordering::Less if f.exp & 1 != 0 => sign = -sign,
            _ => {}
        }
    }
    Some(sign)
}

fn op_holds(op: RelOp, sign: i8) -> bool {
    match op {
        RelOp::Lt => sign < 0,
        RelOp::Le => sign <= 0,
        RelOp::Gt => sign > 0,
        RelOp::Ge => sign >= 0,
        _ => false,
    }
}

fn point_holds(form: &VerifyFactored, x: &QuadSurd) -> Option<bool> {
    let (mut is_pole, mut is_zero) = (false, false);
    for f in &form.factors {
        if eval_poly(&f.poly, x)?.is_zero() {
            if f.exp < 0 {
                is_pole = true;
            } else {
                is_zero = true;
            }
        }
    }
    Some(!is_pole && is_zero && matches!(form.op, RelOp::Le | RelOp::Ge))
}

fn sample_between(low: &QuadSurd, high: &QuadSurd) -> Option<QuadSurd> {
    let two = QuadSurd::from_rat(&Rat::from_i64(2));
    if let Ok(sum) = low.checked_add(high)
        && let Ok(mid) = sum.checked_div(&two)
    {
        return Some(mid);
    }
    let radius = |s: &QuadSurd| -> Option<Rat> {
        let a = if s.a().is_negative() {
            s.a().neg_val()
        } else {
            s.a().clone()
        };
        let b = if s.b().is_negative() {
            s.b().neg_val()
        } else {
            s.b().clone()
        };
        let d1 = Rat::from_int(s.d().clone()).checked_add(&Rat::one()).ok()?;
        a.checked_add(&b.checked_mul(&d1).ok()?).ok()
    };
    let bound = radius(low)?
        .checked_add(&radius(high)?)
        .ok()?
        .checked_add(&Rat::one())
        .ok()?;
    let (mut lo, mut hi, half) = (bound.neg_val(), bound, Rat::from_i64(2));
    for _ in 0..64 {
        let mid = lo.checked_add(&hi).ok()?.checked_div(&half).ok()?;
        let cand = QuadSurd::from_rat(&mid);
        match (cand.cmp_real(low).ok()?, cand.cmp_real(high).ok()?) {
            (Ordering::Greater, Ordering::Less) => return Some(cand),
            (Ordering::Less | Ordering::Equal, _) => lo = mid,
            (_, Ordering::Greater | Ordering::Equal) => hi = mid,
        }
    }
    None
}

fn expected_intervals(form: &VerifyFactored) -> Option<Vec<Interval>> {
    let mut raw_roots = Vec::new();
    for f in &form.factors {
        raw_roots.extend(roots_of(&f.poly)?);
    }
    let critical = sorted_critical(raw_roots)?;
    let one = QuadSurd::from_rat(&Rat::one());
    let zero = QuadSurd::from_rat(&Rat::zero());
    let mut raw = Vec::new();
    let Some(first) = critical.first() else {
        if op_holds(form.op, eval_sign(form, &zero)?) {
            raw.push(Interval::all_reals());
        }
        return coalesce_intervals(raw, &crate::ast::Condition::empty()).ok();
    };
    if op_holds(form.op, eval_sign(form, &first.checked_sub(&one).ok()?)?) {
        raw.push(Interval::new(Bound::neg_inf(), Bound::open(first.to_expr())).ok()?);
    }
    for pair in critical.windows(2) {
        let [lo, hi] = pair else { continue };
        let sample = sample_between(lo, hi)?;
        if op_holds(form.op, eval_sign(form, &sample)?) {
            raw.push(Interval::new(Bound::open(lo.to_expr()), Bound::open(hi.to_expr())).ok()?);
        }
    }
    let last = critical.last()?;
    if op_holds(form.op, eval_sign(form, &last.checked_add(&one).ok()?)?) {
        raw.push(Interval::new(Bound::open(last.to_expr()), Bound::pos_inf()).ok()?);
    }
    for root in &critical {
        if point_holds(form, root)? {
            raw.push(Interval::point(root.to_expr()));
        }
    }
    coalesce_intervals(raw, &crate::ast::Condition::empty()).ok()
}

fn has_pole_guards(ctx: &VerificationContext<'_>) -> bool {
    let Some((_, left, right)) = rel_parts(ctx.original_problem) else {
        return false;
    };
    domain_check::check_domain(ctx.active_domain, left, right).is_ok()
}

/// Independently verifies high-degree factored inequalities (`total_degree > 8`).
pub(super) fn check_factored_ineq(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    claimed: &[Interval],
) -> Option<Option<VerifyFailure>> {
    let form = parse_factored(ctx.original_problem, var)?;
    if !has_pole_guards(ctx) {
        return Some(Some(VerifyFailure::IntervalSignMismatch));
    }
    let expected = expected_intervals(&form)?;
    let matched = expected == claimed;
    Some((!matched).then_some(VerifyFailure::IntervalSignMismatch))
}

/// Independently verifies `NoSolutionProof` on a high-degree factored inequality.
pub(super) fn check_factored_no_solution(problem: &Expr, var: &SymbolId) -> Option<bool> {
    let form = parse_factored(problem, var)?;
    let expected = expected_intervals(&form)?;
    Some(expected.is_empty())
}
