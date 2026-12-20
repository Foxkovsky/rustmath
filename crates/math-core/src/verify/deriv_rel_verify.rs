//! Independent TCB verification for embedded-derivative relation expansion steps
//! (e.g., `d/dx(f(x)) + g(x) = 0 -> f'(x) + g(x) = 0`).
#![forbid(unsafe_code)]

use crate::ast::{Confidence, Expr, Step, VerifyFailure};

use super::obligations::VerificationContext;
use super::{calc_deriv_equiv, diff, domain_check, eval, trig_equiv};

const MAX_DEPTH: usize = 48;

fn has_deriv(expr: &Expr, depth: usize) -> bool {
    if depth > MAX_DEPTH {
        return true;
    }
    let next = depth + 1;
    match expr {
        Expr::Deriv { .. } => true,
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) | Expr::System(xs) => {
            xs.iter().any(|x| has_deriv(x, next))
        }
        Expr::Pow(b, e) | Expr::Rel(_, b, e) => has_deriv(b, next) || has_deriv(e, next),
        _ => false,
    }
}

fn expand_derivs(expr: &Expr, depth: usize) -> Option<Expr> {
    if depth > MAX_DEPTH {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::Deriv { body, var, order } => {
            if has_deriv(body, next) || matches!(body.as_ref(), Expr::Symbol(_)) {
                return None;
            }
            let sym = var.as_ref()?;
            if !body.free_symbols().contains(sym) {
                return None;
            }
            diff::differentiate_n(body, sym, *order).ok()
        }
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|x| expand_derivs(x, next))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|x| expand_derivs(x, next))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, e) => Some(Expr::pow(expand_derivs(b, next)?, expand_derivs(e, next)?)),
        Expr::Func(kind, xs) => Some(Expr::func(
            *kind,
            xs.iter()
                .map(|x| expand_derivs(x, next))
                .collect::<Option<Vec<_>>>()?,
        )),
        other => Some(other.clone()),
    }
}

fn side_equiv(expected: &Expr, claimed: &Expr, ctx: &VerificationContext<'_>) -> bool {
    if ctx.active_domain.base_set == crate::ast::BaseSet::Complex {
        eval::eval_diff_is_zero_in(expected, claimed, ctx.active_domain.base_set)
    } else {
        trig_equiv::equivalent(expected, claimed)
            || calc_deriv_equiv::equivalent_in_domain(expected, claimed, ctx.active_domain)
    }
}

/// Independently verifies that `step.after` equals `step.before` with every
/// embedded `Expr::Deriv` replaced by its exact derivative and all domain guards intact.
pub(super) fn check_deriv_rel(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Result<Confidence, VerifyFailure> {
    let (Expr::Rel(op1, l1, r1), Expr::Rel(op2, l2, r2)) = (&step.before, &step.after) else {
        return Err(VerifyFailure::DerivativeMismatch);
    };
    if op1 != op2
        || step.before.free_symbols().len() != 1
        || !(has_deriv(l1, 0) || has_deriv(r1, 0))
        || has_deriv(l2, 0)
        || has_deriv(r2, 0)
    {
        return Err(VerifyFailure::DerivativeMismatch);
    }
    domain_check::check_domain(ctx.active_domain, l1, r1)?;
    let exp_l = expand_derivs(l1, 0).ok_or(VerifyFailure::DerivativeMismatch)?;
    let exp_r = expand_derivs(r1, 0).ok_or(VerifyFailure::DerivativeMismatch)?;
    if side_equiv(&exp_l, l2, ctx) && side_equiv(&exp_r, r2, ctx) {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::DerivativeMismatch)
    }
}
