//! Independent TCB verifier for Wave T5-A4: parametric derivatives, set-logic,
//! `iff_rel`, 2D/3D parametric systems, and parametric optimization (`v4.3.0`).
//!
//! Strict TCB boundary: independent polynomial, surd, and exact-eval verification only.
#![forbid(unsafe_code)]

#[path = "param_v43_sys_deriv_verify_cad.rs"]
mod cad;
#[path = "param_v43_sys_deriv_verify_claim.rs"]
mod claim;
#[path = "param_v43_sys_deriv_verify_deriv.rs"]
mod deriv;
#[path = "param_v43_sys_deriv_verify_deriv_ext.rs"]
mod deriv_ext;
#[path = "param_v43_sys_deriv_verify_deriv_tan.rs"]
mod deriv_tan;
#[path = "param_v43_sys_deriv_verify_expr.rs"]
mod expr;
#[path = "param_v43_sys_deriv_verify_expr_ext.rs"]
mod expr_ext;
#[path = "param_v43_sys_deriv_verify_iff.rs"]
mod iff;
#[path = "param_v43_sys_deriv_verify_iff2d.rs"]
mod iff2d;
#[path = "param_v43_sys_deriv_verify_lattice.rs"]
mod lattice;
#[path = "param_v43_sys_deriv_verify_num.rs"]
mod num;
#[path = "param_v43_sys_deriv_verify_opt.rs"]
mod opt;
#[path = "param_v43_sys_deriv_verify_opt_ext.rs"]
mod opt_ext;
#[path = "param_v43_sys_deriv_verify_parse.rs"]
mod parse;
#[path = "param_v43_sys_deriv_verify_pred.rs"]
mod pred;
#[path = "param_v43_sys_deriv_verify_roots.rs"]
mod roots;
#[path = "param_v43_sys_deriv_verify_set.rs"]
mod set;
#[path = "param_v43_sys_deriv_verify_set_range.rs"]
mod set_range;
#[path = "param_v43_sys_deriv_verify_setop.rs"]
mod setop;
#[path = "param_v43_sys_deriv_verify_subst.rs"]
mod subst;
#[path = "param_v43_sys_deriv_verify_sys2d.rs"]
mod sys2d;
#[path = "param_v43_sys_deriv_verify_sys2d_elim.rs"]
mod sys2d_elim;
#[path = "param_v43_sys_deriv_verify_sys2d_ext.rs"]
mod sys2d_ext;
#[path = "param_v43_sys_deriv_verify_sys2d_lp.rs"]
mod sys2d_lp;
#[path = "param_v43_sys_deriv_verify_sys2d_sym.rs"]
mod sys2d_sym;
#[path = "param_v43_sys_deriv_verify_trans.rs"]
mod trans;

use crate::ast::{Answer, Confidence, Step, VerifyFailure};

use super::obligations::VerificationContext;

/// Independently verifies a Wave T5-A4 parametric derivative, set-logic,
/// `iff_rel`, 2D/3D system, or parametric optimization step.
///
/// Returns `None` for ordinary symbolic differentiation, non-parametric
/// optimization, or unrelated problems so dedicated verifiers handle them.
pub(crate) fn check(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if step.rule.as_str() == "param_v43_sys_deriv_expr" {
        return match ctx.answer {
            Some(Answer::Expr(val)) => Some(expr::verify_expr_step(ctx, step, val)),
            _ => Some(Err(VerifyFailure::NonZeroResidual)),
        };
    }
    if step.rule.as_str() != "param_v43_sys_deriv_solve" {
        return None;
    }
    deriv::try_verify(ctx, step)
        .or_else(|| iff::try_verify(ctx, step))
        .or_else(|| opt::try_verify(ctx, step))
        .or_else(|| sys2d::try_verify(ctx, step))
        .or_else(|| set::try_verify(ctx, step))
}
