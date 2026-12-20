//! Extended trigonometric inequality forms: `a*cos^2 + b*sin^2`, half-angle
//! `sin/(1 +- cos)`, special auxiliary-angle `a*sin + b*cos`, factored
//! `a*sin(u) + b*sin(2u)`, `|sin|`/`|cos|`, and cotangent intervals.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MathConst, RelOp};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::m3_trig_eq_values::principal_angle;
use super::m3_trig_ineq::{
    Bound, IneqSolution, TrigIneq, TrigIneqMode, add, finish, flatten_add_signed, flip,
    full_period, neg, neg_one, pi_times, scaled_trig,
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

fn signed_surd(val: QuadSurd, sign: i8) -> Option<QuadSurd> {
    if sign < 0 {
        val.checked_mul(&neg_one()).ok()
    } else {
        Some(val)
    }
}

/// Recognizes `a*cos^2(u) + b*sin^2(u) + c op d` (`a != b`) via power reduction:
/// `((a - b)/2)*cos(2u) + (a + b)/2 + const_sum op 0`.
pub(super) fn extract_trig_sq_ineq(
    op: RelOp,
    left: &Expr,
    right: &Expr,
) -> Option<(FuncKind, Expr, QuadSurd, RelOp, TrigIneqMode)> {
    let mut terms = Vec::new();
    flatten_add_signed(left, 1, &mut terms);
    flatten_add_signed(right, -1, &mut terms);
    let zero = QuadSurd::from_rat(&Rat::zero());
    let (mut cos_c, mut sin_c, mut const_sum) = (zero.clone(), zero.clone(), zero);
    let mut arg: Option<Expr> = None;
    for (sign, term) in terms {
        if term.free_symbols().is_empty() {
            let v = QuadSurd::try_from_expr(&canon(term).ok()?).ok()??;
            const_sum = const_sum.checked_add(&signed_surd(v, sign)?).ok()?;
            continue;
        }
        let (c, kind, a) = scaled_trig_sq(term)?;
        let ec = signed_surd(c, sign)?;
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
    let two = QuadSurd::from_rat(&Rat::from_i64(2));
    let cos2_coeff = cos_c.checked_sub(&sin_c).ok()?.checked_div(&two).ok()?;
    if cos2_coeff.is_zero() {
        return None;
    }
    let avg = cos_c.checked_add(&sin_c).ok()?.checked_div(&two).ok()?;
    let total_const = const_sum.checked_add(&avg).ok()?;
    let rhs = total_const
        .checked_mul(&neg_one())
        .ok()?
        .checked_div(&cos2_coeff)
        .ok()?;
    let eff_op = if cos2_coeff.sign_real().ok()? == Ordering::Less {
        flip(op)
    } else {
        op
    };
    let doubled = canon(&Expr::mul(vec![Expr::int(2), arg])).ok()?;
    Some((FuncKind::Cos, doubled, rhs, eff_op, TrigIneqMode::Plain))
}

/// Recognizes `a * sin(u) / (1 +- cos(u)) + c op d` via exact half-angle identities
/// `sin(u)/(1 + cos(u)) = tan(u/2)` and `sin(u)/(1 - cos(u)) = cot(u/2)`.
pub(super) fn extract_half_angle_trig(
    op: RelOp,
    left: &Expr,
    right: &Expr,
) -> Option<(FuncKind, Expr, QuadSurd, RelOp, TrigIneqMode)> {
    let mut terms = Vec::new();
    flatten_add_signed(left, 1, &mut terms);
    flatten_add_signed(right, -1, &mut terms);
    let mut found: Option<(QuadSurd, FuncKind, Expr)> = None;
    let mut const_sum = QuadSurd::from_rat(&Rat::zero());
    for (sign, term) in terms {
        if term.free_symbols().is_empty() {
            let v = QuadSurd::try_from_expr(&canon(term).ok()?).ok()??;
            const_sum = const_sum.checked_add(&signed_surd(v, sign)?).ok()?;
            continue;
        }
        let (c, kind, half_arg) = parse_half_angle_term(term)?;
        let ec = signed_surd(c, sign)?;
        match &mut found {
            None => found = Some((ec, kind, half_arg)),
            Some((fc, fk, fa)) if *fk == kind && *fa == half_arg => {
                *fc = fc.checked_add(&ec).ok()?;
            }
            _ => return None,
        }
    }
    let (coeff, kind, half_arg) = found?;
    let sign = coeff.sign_real().ok()?;
    if sign == Ordering::Equal {
        return None;
    }
    let rhs = const_sum
        .checked_mul(&neg_one())
        .ok()?
        .checked_div(&coeff)
        .ok()?;
    let eff_op = if sign == Ordering::Less { flip(op) } else { op };
    Some((kind, half_arg, rhs, eff_op, TrigIneqMode::Plain))
}

fn parse_half_angle_term(expr: &Expr) -> Option<(QuadSurd, FuncKind, Expr)> {
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut coeff = QuadSurd::from_rat(&Rat::one());
    let mut sin_arg: Option<Expr> = None;
    let mut denom_cos: Option<(Expr, i8)> = None;
    for item in items {
        if item.free_symbols().is_empty() {
            coeff = coeff
                .checked_mul(&QuadSurd::try_from_expr(&canon(item).ok()?).ok()??)
                .ok()?;
        } else if let Expr::Func(FuncKind::Sin, args) = item
            && let [arg] = args.as_slice()
            && sin_arg.is_none()
        {
            sin_arg = Some(arg.clone());
        } else if let Expr::Pow(base, exp) = item
            && **exp == Expr::int(-1)
            && denom_cos.is_none()
        {
            denom_cos = parse_one_pm_cos(base);
            denom_cos.as_ref()?;
        } else {
            return None;
        }
    }
    let u = sin_arg?;
    let (cu, cos_sign) = denom_cos?;
    if u != cu {
        return None;
    }
    let half_u = canon(&Expr::mul(vec![Expr::rat(1, 2), u])).ok()?;
    let kind = if cos_sign > 0 {
        FuncKind::Tan
    } else {
        FuncKind::Cot
    };
    Some((coeff, kind, half_u))
}

/// Matches `1 + cos(u)` (`+1`) or `1 - cos(u)` (`-1`).
fn parse_one_pm_cos(expr: &Expr) -> Option<(Expr, i8)> {
    let Expr::Add(items) = expr else {
        return None;
    };
    if items.len() != 2 {
        return None;
    }
    let mut has_one = false;
    let mut cos_part: Option<(Expr, i8)> = None;
    for item in items {
        if *item == Expr::int(1) && !has_one {
            has_one = true;
        } else if let Some((c, FuncKind::Cos, arg, false)) = scaled_trig(item) {
            if c == QuadSurd::from_rat(&Rat::one()) {
                cos_part = Some((arg, 1));
            } else if c == neg_one() {
                cos_part = Some((arg, -1));
            } else {
                return None;
            }
        } else {
            return None;
        }
    }
    has_one.then_some(cos_part?)
}

/// Recognizes `a*sin(u) + b*cos(u) + c op d` when `b/a` is a special tangent value
/// (`+-1`, `+-sqrt(3)`, `+-sqrt(3)/3`), reducing to `sin(u + phi) op' rhs`.
pub(super) fn extract_auxiliary_trig(
    op: RelOp,
    left: &Expr,
    right: &Expr,
) -> Option<(FuncKind, Expr, QuadSurd, RelOp, TrigIneqMode)> {
    let mut terms = Vec::new();
    flatten_add_signed(left, 1, &mut terms);
    flatten_add_signed(right, -1, &mut terms);
    let zero = QuadSurd::from_rat(&Rat::zero());
    let (mut a, mut b, mut c) = (zero.clone(), zero.clone(), zero);
    let mut arg: Option<Expr> = None;
    for (sign, term) in terms {
        if term.free_symbols().is_empty() {
            let v = QuadSurd::try_from_expr(&canon(term).ok()?).ok()??;
            c = c.checked_add(&signed_surd(v, sign)?).ok()?;
            continue;
        }
        let (coeff, kind, u, false) = scaled_trig(term)? else {
            return None;
        };
        if !matches!(kind, FuncKind::Sin | FuncKind::Cos) {
            return None;
        }
        if arg.as_ref().is_some_and(|prev| prev != &u) {
            return None;
        }
        arg.get_or_insert(u);
        let ec = signed_surd(coeff, sign)?;
        if kind == FuncKind::Sin {
            a = a.checked_add(&ec).ok()?;
        } else {
            b = b.checked_add(&ec).ok()?;
        }
    }
    let arg = arg?;
    if a.is_zero() || b.is_zero() {
        return None;
    }
    let (a, b, c, eff_op) = if a.sign_real().ok()? == Ordering::Less {
        (
            a.checked_mul(&neg_one()).ok()?,
            b.checked_mul(&neg_one()).ok()?,
            c.checked_mul(&neg_one()).ok()?,
            flip(op),
        )
    } else {
        (a, b, c, op)
    };
    let ratio = b.checked_div(&a).ok()?;
    let (phi_rat, amp_scale) = special_aux_phase(&ratio)?;
    let r = a.checked_mul(&amp_scale).ok()?;
    let rhs = c.checked_mul(&neg_one()).ok()?.checked_div(&r).ok()?;
    let shift = Expr::mul(vec![
        crate::engine::poly_extract::rat_expr(&phi_rat),
        Expr::constant(MathConst::Pi),
    ]);
    let shifted_arg = canon(&add(&arg, &shift)).ok()?;
    Some((FuncKind::Sin, shifted_arg, rhs, eff_op, TrigIneqMode::Plain))
}

fn special_aux_phase(ratio: &QuadSurd) -> Option<(Rat, QuadSurd)> {
    let one = QuadSurd::from_rat(&Rat::one());
    let two = QuadSurd::from_rat(&Rat::from_i64(2));
    let sqrt2 = QuadSurd::try_from_expr(&Expr::func(FuncKind::Sqrt, vec![Expr::int(2)])).ok()??;
    let sqrt3 = QuadSurd::try_from_expr(&Expr::func(FuncKind::Sqrt, vec![Expr::int(3)])).ok()??;
    let inv_sqrt3 = one.checked_div(&sqrt3).ok()?;
    let two_over_sqrt3 = two.checked_div(&sqrt3).ok()?;
    let neg_r = |s: &QuadSurd| s.checked_mul(&neg_one()).ok();
    let frac = |n: i64, d: i64| Rat::new(Int::from_i64(n), Int::from_i64(d)).ok();
    if *ratio == one {
        Some((frac(1, 4)?, sqrt2))
    } else if Some(ratio.clone()) == neg_r(&one) {
        Some((frac(-1, 4)?, sqrt2))
    } else if *ratio == sqrt3 {
        Some((frac(1, 3)?, two))
    } else if Some(ratio.clone()) == neg_r(&sqrt3) {
        Some((frac(-1, 3)?, two))
    } else if *ratio == inv_sqrt3 {
        Some((frac(1, 6)?, two_over_sqrt3))
    } else if Some(ratio.clone()) == neg_r(&inv_sqrt3) {
        Some((frac(-1, 6)?, two_over_sqrt3))
    } else {
        None
    }
}

/// Recognizes homogeneous double-angle `a*sin(u) + b*sin(2u) op 0` with `|a/(2b)| < 1`,
/// factoring as `2b * sin(u) * (cos(u) + a/(2b)) op 0`.
pub(super) fn extract_sin_double_sin(
    op: RelOp,
    left: &Expr,
    right: &Expr,
) -> Option<(FuncKind, Expr, QuadSurd, RelOp, TrigIneqMode)> {
    let mut terms = Vec::new();
    flatten_add_signed(left, 1, &mut terms);
    flatten_add_signed(right, -1, &mut terms);
    let mut sines: Vec<(QuadSurd, Expr)> = Vec::new();
    for (sign, term) in terms {
        if term.free_symbols().is_empty() {
            let v = QuadSurd::try_from_expr(&canon(term).ok()?).ok()??;
            if !v.is_zero() {
                return None;
            }
            continue;
        }
        let (c, FuncKind::Sin, u, false) = scaled_trig(term)? else {
            return None;
        };
        let ec = signed_surd(c, sign)?;
        if let Some((prev_c, _)) = sines.iter_mut().find(|(_, pu)| pu == &u) {
            *prev_c = prev_c.checked_add(&ec).ok()?;
        } else {
            sines.push((ec, u));
        }
    }
    let [(c1, u1), (c2, u2)] = sines.as_slice() else {
        return None;
    };
    let d1 = canon(&Expr::mul(vec![Expr::int(2), u1.clone()])).ok()?;
    let d2 = canon(&Expr::mul(vec![Expr::int(2), u2.clone()])).ok()?;
    let (a, b, base_u) = if d1 == *u2 {
        (c1.clone(), c2.clone(), u1.clone())
    } else if d2 == *u1 {
        (c2.clone(), c1.clone(), u2.clone())
    } else {
        return None;
    };
    if a.is_zero() || b.is_zero() {
        return None;
    }
    let two_b = b.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2))).ok()?;
    let c_val = a.checked_mul(&neg_one()).ok()?.checked_div(&two_b).ok()?;
    let one = QuadSurd::from_rat(&Rat::one());
    if c_val.cmp_real(&one).ok()? != Ordering::Less
        || c_val.cmp_real(&neg_one()).ok()? != Ordering::Greater
    {
        return None;
    }
    let eff_op = if two_b.sign_real().ok()? == Ordering::Less {
        flip(op)
    } else {
        op
    };
    Some((
        FuncKind::Sin,
        base_u,
        c_val,
        eff_op,
        TrigIneqMode::SinTimesCosShift,
    ))
}

/// Solves `sin(u) * (cos(u) - c) op 0` on `(-pi, pi]` for `c in (-1, 1)`.
pub(super) fn solve_sin_times_cos_shift(form: &TrigIneq) -> Option<IneqSolution> {
    let period = pi_times(2);
    let pi = pi_times(1);
    let neg_pi = neg(&pi);
    let alpha = principal_angle(FuncKind::Cos, &form.value);
    let neg_alpha = neg(&alpha);
    let zero = Expr::int(0);
    let closed = matches!(form.op, RelOp::Ge | RelOp::Le);
    let pairs = if matches!(form.op, RelOp::Gt | RelOp::Ge) {
        [(neg_pi, neg_alpha), (zero, alpha)]
    } else {
        [(neg_alpha, zero), (alpha, pi)]
    };
    let mut bounds = Vec::with_capacity(2);
    for (lo, hi) in pairs {
        bounds.push(Bound {
            lower: canon(&lo).ok()?,
            upper: canon(&hi).ok()?,
            lower_closed: closed,
            upper_closed: closed,
            period: period.clone(),
        });
    }
    Some(IneqSolution::Periodic(bounds))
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
