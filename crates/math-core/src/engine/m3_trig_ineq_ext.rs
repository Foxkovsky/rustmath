//! Extended trigonometric inequality forms: `cos^2 - sin^2` double-angle and `|sin|`/`|cos|`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MathConst, RelOp};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::m3_trig_eq_values::principal_angle;
use super::m3_trig_ineq::{
    Bound, IneqSolution, TrigIneq, add, finish, flatten_add_signed, flip, full_period, neg,
    neg_one, pi_times,
};

fn parse_trig_sq(e: &Expr) -> Option<(FuncKind, Expr)> {
    let Expr::Pow(base, exp) = e else {
        return None;
    };
    if **exp != Expr::int(2) {
        return None;
    }
    let Expr::Func(kind, args) = base.as_ref() else {
        return None;
    };
    let [arg] = args.as_slice() else {
        return None;
    };
    matches!(kind, FuncKind::Sin | FuncKind::Cos).then(|| (*kind, arg.clone()))
}

fn scaled_trig_sq(expr: &Expr) -> Option<(QuadSurd, FuncKind, Expr)> {
    if let Some((k, a)) = parse_trig_sq(expr) {
        return Some((QuadSurd::from_rat(&Rat::one()), k, a));
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut coeff = QuadSurd::from_rat(&Rat::one());
    let mut found = None;
    for item in items {
        if item.free_symbols().is_empty() {
            coeff = coeff
                .checked_mul(&QuadSurd::try_from_expr(&canon(item).ok()?).ok()??)
                .ok()?;
        } else if found.is_none() {
            found = parse_trig_sq(item);
            found.as_ref()?;
        } else {
            return None;
        }
    }
    let (k, a) = found?;
    Some((coeff, k, a))
}

pub(super) fn extract_cos_double(
    op: RelOp,
    left: &Expr,
    right: &Expr,
) -> Option<(FuncKind, Expr, QuadSurd, RelOp, bool)> {
    let mut terms = Vec::new();
    flatten_add_signed(left, 1, &mut terms);
    flatten_add_signed(right, -1, &mut terms);
    let zero = QuadSurd::from_rat(&Rat::zero());
    let (mut cos_c, mut sin_c, mut const_sum) = (zero.clone(), zero.clone(), zero.clone());
    let mut arg: Option<Expr> = None;
    for (sign, term) in terms {
        if term.free_symbols().is_empty() {
            let v = QuadSurd::try_from_expr(&canon(term).ok()?).ok()??;
            let s = if sign < 0 {
                v.checked_mul(&neg_one()).ok()?
            } else {
                v
            };
            const_sum = const_sum.checked_add(&s).ok()?;
            continue;
        }
        let (c, kind, a) = scaled_trig_sq(term)?;
        let ec = if sign < 0 {
            c.checked_mul(&neg_one()).ok()?
        } else {
            c
        };
        if arg.as_ref().is_some_and(|prev| prev != &a) {
            return None;
        }
        arg.get_or_insert(a);
        match kind {
            FuncKind::Cos => cos_c = cos_c.checked_add(&ec).ok()?,
            FuncKind::Sin => sin_c = sin_c.checked_add(&ec).ok()?,
            _ => return None,
        }
    }
    let arg = arg?;
    if cos_c.is_zero() || cos_c.checked_add(&sin_c).ok()? != zero {
        return None;
    }
    let rhs = const_sum
        .checked_mul(&neg_one())
        .ok()?
        .checked_div(&cos_c)
        .ok()?;
    let eff_op = if cos_c.sign_real().ok()? == Ordering::Less {
        flip(op)
    } else {
        op
    };
    let doubled = canon(&Expr::mul(vec![Expr::int(2), arg])).ok()?;
    Some((FuncKind::Cos, doubled, rhs, eff_op, false))
}

pub(super) fn solve_abs_trig(form: &TrigIneq) -> Option<IneqSolution> {
    let period = pi_times(1);
    let zero = QuadSurd::from_rat(&Rat::zero());
    let one = QuadSurd::from_rat(&Rat::one());
    match (
        form.value.cmp_real(&zero).ok()?,
        form.value.cmp_real(&one).ok()?,
    ) {
        (Ordering::Less, _) => matches!(form.op, RelOp::Gt | RelOp::Ge)
            .then(|| IneqSolution::Periodic(vec![full_period(&period)])),
        (Ordering::Equal, _) => abs_at_zero(form, &period),
        (_, Ordering::Greater) => matches!(form.op, RelOp::Lt | RelOp::Le)
            .then(|| IneqSolution::Periodic(vec![full_period(&period)])),
        (_, Ordering::Equal) => abs_at_one(form, &period),
        (Ordering::Greater, Ordering::Less) => {
            let alpha = principal_angle(form.func, &form.value);
            let mirror = add(&period, &neg(&alpha));
            let inner = matches!(
                (form.func, form.op),
                (FuncKind::Sin, RelOp::Lt | RelOp::Le) | (FuncKind::Cos, RelOp::Gt | RelOp::Ge)
            );
            let (lo, hi) = if inner {
                (neg(&alpha), alpha)
            } else {
                (alpha, mirror)
            };
            Some(IneqSolution::Periodic(finish(form.op, lo, hi, &period)?))
        }
    }
}

fn abs_at_zero(form: &TrigIneq, period: &Expr) -> Option<IneqSolution> {
    match form.op {
        RelOp::Ge => Some(IneqSolution::Periodic(vec![full_period(period)])),
        RelOp::Gt => {
            let half = Expr::mul(vec![Expr::rat(1, 2), Expr::constant(MathConst::Pi)]);
            let (lo, hi) = if form.func == FuncKind::Sin {
                (Expr::int(0), period.clone())
            } else {
                (neg(&half), half)
            };
            Some(IneqSolution::Periodic(finish(RelOp::Gt, lo, hi, period)?))
        }
        _ => None,
    }
}

fn abs_at_one(form: &TrigIneq, period: &Expr) -> Option<IneqSolution> {
    match form.op {
        RelOp::Le => Some(IneqSolution::Periodic(vec![full_period(period)])),
        RelOp::Lt => {
            let half = Expr::mul(vec![Expr::rat(1, 2), Expr::constant(MathConst::Pi)]);
            let (lo, hi) = if form.func == FuncKind::Sin {
                (neg(&half), half)
            } else {
                (Expr::int(0), period.clone())
            };
            Some(IneqSolution::Periodic(finish(RelOp::Lt, lo, hi, period)?))
        }
        _ => None,
    }
}

pub(super) fn cotangent_interval(form: &TrigIneq, period: &Expr) -> Option<Vec<Bound>> {
    let alpha = principal_angle(FuncKind::Cot, &form.value);
    let zero = Expr::int(0);
    let (lower, upper, lower_closed, upper_closed) = match form.op {
        RelOp::Gt => (zero, alpha, false, false),
        RelOp::Ge => (zero, alpha, false, true),
        RelOp::Lt => (alpha, period.clone(), false, false),
        RelOp::Le => (alpha, period.clone(), true, false),
        RelOp::Eq | RelOp::Neq => return None,
    };
    Some(vec![Bound {
        lower,
        upper,
        lower_closed,
        upper_closed,
        period: period.clone(),
    }])
}
