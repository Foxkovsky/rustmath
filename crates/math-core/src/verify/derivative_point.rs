//! Verify differentiability before substitution, including every original denominator.
use super::super::{
    diff,
    domain_check::substitute_expr,
    exact_eval::{constant_expr_value as value, eval_at_point},
    trig_equiv,
};
use super::{Ctx, Expr, Step};
use crate::ast::{BaseSet, FuncKind};
fn smooth(e: &Expr) -> Option<bool> {
    Some(match e {
        Expr::Int(_) | Expr::Rat(_) => true,
        Expr::Add(v) | Expr::Mul(v) => v.iter().all(|a| smooth(a) == Some(true)),
        Expr::Pow(b, k) => {
            matches!(k.as_ref(),Expr::Int(i) if i.is_positive()||!value(b)?.is_zero()) && smooth(b)?
        }
        Expr::Func(FuncKind::Sqrt, v) => {
            matches!(v.as_slice(),[a] if smooth(a)?&&value(a)?.sign_real().ok()?.is_gt())
        }
        _ => false,
    })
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
    let expected = eval_at_point(&d, x, &value(a)?)?;
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = &step.after
    {
        let [f, z, b] = args.as_slice() else {
            return None;
        };
        return Some(
            name.as_str() == "eval_at"
                && z == v
                && b == a
                && trig_equiv::equivalent(&d, f)
                && eval_at_point(f, x, &value(a)?)? == expected,
        );
    }
    Some(value(&step.after)? == expected)
}
