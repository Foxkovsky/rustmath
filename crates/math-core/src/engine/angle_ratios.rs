//! Half-angle ratios and complementary positive tangents in closed logarithms.

use super::kernels::{self, KernelOutcome};
use super::m3_trig_angles::{pi_expr, pi_rat};
use crate::ast::{Answer, Expr, FuncKind, Obligation};
use crate::num::Rat;

fn unary(e: &Expr, k: FuncKind) -> Option<&Expr> {
    let Expr::Func(kind, args) = e else {
        return None;
    };
    (*kind == k && args.len() == 1).then(|| &args[0])
}

fn half_angle(e: &Expr) -> Option<Expr> {
    let Expr::Mul(factors) = unary(e, FuncKind::Sqrt)? else {
        return None;
    };
    let Expr::Pow(den, exp) = factors.iter().find(|f| matches!(f, Expr::Pow(..)))? else {
        return None;
    };
    if **exp != Expr::int(-1) {
        return None;
    }
    let Expr::Add(parts) = den.as_ref() else {
        return None;
    };
    let cos = parts.iter().find(|t| unary(t, FuncKind::Cos).is_some())?;
    let angle = pi_rat(unary(cos, FuncKind::Cos)?)?;
    let sum = |sign| {
        Expr::add(vec![
            Expr::int(1),
            Expr::mul(vec![Expr::int(sign), cos.clone()]),
        ])
    };
    let ratio = Expr::mul(vec![sum(-1), Expr::pow(sum(1), Expr::int(-1))]);
    if crate::canon::canon(&ratio).ok()? != *unary(e, FuncKind::Sqrt)? {
        return None;
    }
    let half = angle.checked_div(&Rat::from_i64(2)).ok()?;
    let r = Rat::new(
        half.numer().checked_rem_euclid(&half.denom()).ok()?,
        half.denom(),
    )
    .ok()?;
    let acute = r.clone().min(Rat::one().checked_sub(&r).ok()?);
    if !acute.is_positive() || acute.checked_mul(&Rat::from_i64(2)).ok()? >= Rat::one() {
        return None;
    }
    Some(Expr::func(FuncKind::Tan, vec![pi_expr(&acute)]))
}

fn complementary(e: &Expr) -> Option<Expr> {
    let Expr::Add(items) = e else {
        return None;
    };
    let [a, b] = items.as_slice() else {
        return None;
    };
    let angle = |x: &Expr| pi_rat(unary(unary(x, FuncKind::Log10)?, FuncKind::Tan)?);
    let (a, b) = (angle(a)?, angle(b)?);
    (a.is_positive()
        && b.is_positive()
        && a.checked_add(&b)
            .ok()?
            .checked_mul(&Rat::from_i64(2))
            .ok()?
            .is_one())
    .then(|| Expr::int(0))
}

pub(super) fn evaluate(input: &Expr, canonical: &Expr) -> Option<KernelOutcome> {
    let value = half_angle(canonical).or_else(|| complementary(canonical))?;
    let mut out = kernels::outcome(
        value.clone(),
        Obligation::TrigIdentity,
        Some(Answer::Expr(value)),
        vec![],
    );
    out.step.rule = Some("kernel_trig_evaluate");
    if !crate::verify::is_no_op(input, canonical) {
        out.extra_steps.push((None, out.step.clone()));
        out.step.after = canonical.clone();
        out.step.rule = Some("trig_evaluate_special");
    }
    Some(out)
}
