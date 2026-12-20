//! Verify differentiability before substitution, including every original denominator.
use super::super::{
    calc_deriv_equiv, diff,
    domain_check::substitute_expr,
    exact_eval::{constant_expr_value as value, eval_at_point},
    trig_equiv,
};
use super::{Ctx, Expr, Step};
use crate::ast::{BaseSet, Domain, FuncKind, MathConst};
fn smooth(e: &Expr) -> Option<bool> {
    Some(match e {
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(MathConst::Pi | MathConst::E) => true,
        Expr::Add(v) | Expr::Mul(v) => v.iter().all(|a| smooth(a) == Some(true)),
        Expr::Pow(b, k) => {
            if matches!(b.as_ref(), Expr::Const(MathConst::E | MathConst::Pi))
                || value(b)
                    .and_then(|v| v.sign_real().ok())
                    .is_some_and(|s| s.is_gt())
            {
                return Some(smooth(b)? && smooth(k)?);
            }
            matches!(k.as_ref(), Expr::Int(i) if i.is_positive() || !value(b)?.is_zero())
                && smooth(b)?
        }
        Expr::Func(FuncKind::Sqrt, v) => {
            matches!(v.as_slice(), [a] if smooth(a)? && value(a)?.sign_real().ok()?.is_gt())
        }
        Expr::Func(FuncKind::Root, v) => {
            matches!(v.as_slice(), [deg, a]
                if matches!(deg, Expr::Int(d) if d.to_i64().is_some_and(|n| n >= 2))
                    && smooth(a)?
                    && value(a)?.sign_real().ok()?.is_gt())
        }
        Expr::Func(
            FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Sinh
            | FuncKind::Cosh
            | FuncKind::Atan
            | FuncKind::Asinh,
            v,
        ) => matches!(v.as_slice(), [a] if smooth(a)?),
        Expr::Func(FuncKind::Ln, v) => {
            matches!(v.as_slice(), [a] if smooth(a)? && value(a)?.sign_real().ok()?.is_gt())
        }
        _ => false,
    })
}
fn values_match(expected_expr: &Expr, claimed: &Expr) -> bool {
    if let (Some(e), Some(c)) = (value(expected_expr), value(claimed)) {
        return e == c;
    }
    trig_equiv::equivalent(expected_expr, claimed)
        || calc_deriv_equiv::equivalent_in_domain(expected_expr, claimed, &Domain::real())
}
pub(super) fn check(ctx: &Ctx<'_>, step: &Step) -> Option<bool> {
    let Expr::FuncCall { args, order: 0, .. } = ctx.original_problem else {
        return None;
    };
    let [
        Expr::Deriv {
            body,
            var: Some(x),
            order: 1,
        },
        v,
        a,
    ] = args.as_slice()
    else {
        return None;
    };
    if ctx.active_domain.base_set != BaseSet::Real
        || *v != Expr::Symbol(x.clone())
        || !smooth(&substitute_expr(body, x, a))?
    {
        return None;
    }
    let d = diff::differentiate(body, x).ok()?;
    let expected_expr = substitute_expr(&d, x, a);
    let expected_val = value(a).and_then(|pt| eval_at_point(&d, x, &pt));
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = &step.after
    {
        let [f, z, b] = args.as_slice() else {
            return None;
        };
        let deriv_eq = trig_equiv::equivalent(&d, f)
            || calc_deriv_equiv::equivalent_in_domain(&d, f, &Domain::real());
        let at_eq = match (
            &expected_val,
            value(a).and_then(|pt| eval_at_point(f, x, &pt)),
        ) {
            (Some(ev), Some(fv)) => ev == &fv,
            _ => values_match(&expected_expr, &substitute_expr(f, x, a)),
        };
        return Some(name.as_str() == "eval_at" && z == v && b == a && deriv_eq && at_eq);
    }
    Some(match (&expected_val, value(&step.after)) {
        (Some(ev), Some(av)) => ev == &av,
        _ => values_match(&expected_expr, &step.after),
    })
}
