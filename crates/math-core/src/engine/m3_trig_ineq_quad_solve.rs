//! Principal-period interval solving for quadratic-in-trig inequalities.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MathConst, RelOp};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::m3_trig_eq_values::principal_angle;
use super::m3_trig_ineq::{
    Bound, IneqSolution, TrigIneq, add, full_period, neg, neg_one, pi_times,
};

/// Solves `a*f(u)^2 + p*f(u) + q op 0` (with `a > 0`) on one principal period.
pub(super) fn solve_quad_trig(form: &TrigIneq) -> Option<IneqSolution> {
    let (a, p, q) = form.quad.as_ref()?;
    let period = if form.func == FuncKind::Tan {
        pi_times(1)
    } else {
        pi_times(2)
    };
    let four = Rat::from_i64(4);
    let disc = p
        .checked_mul(p)
        .ok()?
        .checked_sub(&four.checked_mul(a).ok()?.checked_mul(q).ok()?)
        .ok()?;
    if disc.is_negative() {
        return Some(match form.op {
            RelOp::Gt | RelOp::Ge => full_period_for(form.func, &period),
            RelOp::Lt | RelOp::Le => IneqSolution::NoSolution,
            _ => return None,
        });
    }
    let two_a = QuadSurd::from_rat(&a.checked_mul(&Rat::from_i64(2)).ok()?);
    let neg_p = QuadSurd::from_rat(&p.neg_val());
    let sqrt_d = QuadSurd::from_sqrt_rat(&disc).ok()?;
    let r1 = neg_p.checked_sub(&sqrt_d).ok()?.checked_div(&two_a).ok()?;
    let r2 = neg_p.checked_add(&sqrt_d).ok()?.checked_div(&two_a).ok()?;
    if disc.is_zero() {
        return solve_double_root(form.func, form.op, &r1, &period);
    }
    let closed = matches!(form.op, RelOp::Le | RelOp::Ge);
    let mut bounds = Vec::new();
    match form.op {
        RelOp::Lt | RelOp::Le => {
            append_t_range(
                form.func,
                Some((&r1, closed)),
                Some((&r2, closed)),
                &period,
                &mut bounds,
            )?;
        }
        RelOp::Gt | RelOp::Ge => {
            append_t_range(form.func, None, Some((&r1, closed)), &period, &mut bounds)?;
            append_t_range(form.func, Some((&r2, closed)), None, &period, &mut bounds)?;
        }
        _ => return None,
    }
    if bounds.is_empty() {
        Some(IneqSolution::NoSolution)
    } else {
        Some(IneqSolution::Periodic(bounds))
    }
}

fn full_period_for(func: FuncKind, period: &Expr) -> IneqSolution {
    if func == FuncKind::Tan {
        let half = half_pi();
        return IneqSolution::Periodic(vec![Bound {
            lower: neg(&half),
            upper: half,
            lower_closed: false,
            upper_closed: false,
            period: period.clone(),
        }]);
    }
    IneqSolution::Periodic(vec![full_period(period)])
}

fn solve_double_root(
    func: FuncKind,
    op: RelOp,
    root: &QuadSurd,
    period: &Expr,
) -> Option<IneqSolution> {
    match op {
        RelOp::Lt => Some(IneqSolution::NoSolution),
        RelOp::Le if matches!(func, FuncKind::Sin | FuncKind::Cos) => {
            let one = QuadSurd::from_rat(&Rat::one());
            let m_one = neg_one();
            let outside = root.cmp_real(&one).ok()? == Ordering::Greater
                || root.cmp_real(&m_one).ok()? == Ordering::Less;
            outside.then_some(IneqSolution::NoSolution)
        }
        RelOp::Ge => Some(full_period_for(func, period)),
        RelOp::Gt => {
            let mut bounds = Vec::new();
            append_t_range(func, None, Some((root, false)), period, &mut bounds)?;
            append_t_range(func, Some((root, false)), None, period, &mut bounds)?;
            if bounds.is_empty() {
                Some(IneqSolution::NoSolution)
            } else {
                Some(IneqSolution::Periodic(bounds))
            }
        }
        _ => None,
    }
}

fn append_t_range(
    func: FuncKind,
    lo: Option<(&QuadSurd, bool)>,
    hi: Option<(&QuadSurd, bool)>,
    period: &Expr,
    out: &mut Vec<Bound>,
) -> Option<()> {
    if func == FuncKind::Tan {
        let half = half_pi();
        let (l_expr, l_cl) = match lo {
            Some((v, c)) => (principal_angle(FuncKind::Tan, v), c),
            None => (neg(&half), false),
        };
        let (u_expr, u_cl) = match hi {
            Some((v, c)) => (principal_angle(FuncKind::Tan, v), c),
            None => (half, false),
        };
        push_bound(l_expr, u_expr, l_cl, u_cl, period, out)?;
        return Some(());
    }
    let one = QuadSurd::from_rat(&Rat::one());
    let m_one = neg_one();
    let (a, a_cl) = match lo {
        None => (m_one.clone(), true),
        Some((v, c)) => match v.cmp_real(&m_one).ok()? {
            Ordering::Less => (m_one.clone(), true),
            Ordering::Equal => (m_one.clone(), c),
            Ordering::Greater => match v.cmp_real(&one).ok()? {
                Ordering::Greater => return Some(()),
                Ordering::Equal if !c => return Some(()),
                _ => (v.clone(), c),
            },
        },
    };
    let (b, b_cl) = match hi {
        None => (one.clone(), true),
        Some((v, c)) => match v.cmp_real(&one).ok()? {
            Ordering::Greater => (one.clone(), true),
            Ordering::Equal => (one.clone(), c),
            Ordering::Less => match v.cmp_real(&m_one).ok()? {
                Ordering::Less => return Some(()),
                Ordering::Equal if !c => return Some(()),
                _ => (v.clone(), c),
            },
        },
    };
    match a.cmp_real(&b).ok()? {
        Ordering::Greater => return Some(()),
        Ordering::Equal => return if a_cl && b_cl { None } else { Some(()) },
        Ordering::Less => {}
    }
    let at_min = a.cmp_real(&m_one).ok()? == Ordering::Equal;
    let at_max = b.cmp_real(&one).ok()? == Ordering::Equal;
    if func == FuncKind::Sin {
        append_sin_clipped(&a, a_cl, at_min, &b, b_cl, at_max, period, out)
    } else {
        append_cos_clipped(&a, a_cl, at_min, &b, b_cl, at_max, period, out)
    }
}

#[allow(clippy::too_many_arguments)]
fn append_sin_clipped(
    a: &QuadSurd,
    a_cl: bool,
    at_min: bool,
    b: &QuadSurd,
    b_cl: bool,
    at_max: bool,
    period: &Expr,
    out: &mut Vec<Bound>,
) -> Option<()> {
    let pi = pi_times(1);
    let half = half_pi();
    let three_half = Expr::mul(vec![Expr::rat(3, 2), Expr::constant(MathConst::Pi)]);
    match (at_min, at_max) {
        (true, true) => push_sin_full_range(a_cl, b_cl, &half, &three_half, period, out)?,
        (true, false) => {
            let beta = principal_angle(FuncKind::Sin, b);
            let (lo, hi) = (add(&pi, &neg(&beta)), add(&beta, period));
            if a_cl {
                push_bound(lo, hi, b_cl, b_cl, period, out)?;
            } else {
                push_bound(lo, three_half.clone(), b_cl, false, period, out)?;
                push_bound(three_half, hi, false, b_cl, period, out)?;
            }
        }
        (false, true) => {
            let alpha = principal_angle(FuncKind::Sin, a);
            let hi = add(&pi, &neg(&alpha));
            if b_cl {
                push_bound(alpha, hi, a_cl, a_cl, period, out)?;
            } else {
                push_bound(alpha, half.clone(), a_cl, false, period, out)?;
                push_bound(half, hi, false, a_cl, period, out)?;
            }
        }
        (false, false) => {
            let (alpha, beta) = (
                principal_angle(FuncKind::Sin, a),
                principal_angle(FuncKind::Sin, b),
            );
            push_bound(alpha.clone(), beta.clone(), a_cl, b_cl, period, out)?;
            push_bound(
                add(&pi, &neg(&beta)),
                add(&pi, &neg(&alpha)),
                b_cl,
                a_cl,
                period,
                out,
            )?;
        }
    }
    Some(())
}

fn push_sin_full_range(
    a_cl: bool,
    b_cl: bool,
    half: &Expr,
    three_half: &Expr,
    period: &Expr,
    out: &mut Vec<Bound>,
) -> Option<()> {
    match (a_cl, b_cl) {
        (true, true) => out.push(full_period(period)),
        (false, true) => push_bound(neg(half), three_half.clone(), false, false, period, out)?,
        (true, false) => push_bound(half.clone(), add(half, period), false, false, period, out)?,
        (false, false) => {
            push_bound(neg(half), half.clone(), false, false, period, out)?;
            push_bound(half.clone(), three_half.clone(), false, false, period, out)?;
        }
    }
    Some(())
}

#[allow(clippy::too_many_arguments)]
fn append_cos_clipped(
    a: &QuadSurd,
    a_cl: bool,
    at_min: bool,
    b: &QuadSurd,
    b_cl: bool,
    at_max: bool,
    period: &Expr,
    out: &mut Vec<Bound>,
) -> Option<()> {
    let pi = pi_times(1);
    match (at_min, at_max) {
        (true, true) => match (a_cl, b_cl) {
            (true, true) => out.push(full_period(period)),
            (true, false) => push_bound(Expr::int(0), period.clone(), false, false, period, out)?,
            (false, true) => push_bound(neg(&pi), pi, false, false, period, out)?,
            (false, false) => {
                push_bound(Expr::int(0), pi.clone(), false, false, period, out)?;
                push_bound(pi, period.clone(), false, false, period, out)?;
            }
        },
        (true, false) => {
            let beta = principal_angle(FuncKind::Cos, b);
            let hi = add(period, &neg(&beta));
            if a_cl {
                push_bound(beta, hi, b_cl, b_cl, period, out)?;
            } else {
                push_bound(beta, pi.clone(), b_cl, false, period, out)?;
                push_bound(pi, hi, false, b_cl, period, out)?;
            }
        }
        (false, true) => {
            let alpha = principal_angle(FuncKind::Cos, a);
            if b_cl {
                push_bound(neg(&alpha), alpha, a_cl, a_cl, period, out)?;
            } else {
                push_bound(neg(&alpha), Expr::int(0), a_cl, false, period, out)?;
                push_bound(Expr::int(0), alpha, false, a_cl, period, out)?;
            }
        }
        (false, false) => {
            let alpha = principal_angle(FuncKind::Cos, a);
            let beta = principal_angle(FuncKind::Cos, b);
            push_bound(neg(&alpha), neg(&beta), a_cl, b_cl, period, out)?;
            push_bound(beta, alpha, b_cl, a_cl, period, out)?;
        }
    }
    Some(())
}

fn push_bound(
    lower: Expr,
    upper: Expr,
    lower_closed: bool,
    upper_closed: bool,
    period: &Expr,
    out: &mut Vec<Bound>,
) -> Option<()> {
    let lower = canon(&lower).ok()?;
    let upper = canon(&upper).ok()?;
    if lower == upper && !(lower_closed && upper_closed) {
        return Some(());
    }
    out.push(Bound {
        lower,
        upper,
        lower_closed,
        upper_closed,
        period: period.clone(),
    });
    Some(())
}

fn half_pi() -> Expr {
    Expr::mul(vec![Expr::rat(1, 2), Expr::constant(MathConst::Pi)])
}
