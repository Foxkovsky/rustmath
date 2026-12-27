//! Route a claimed empty set to the checker for the original problem.
use super::{Step, VerificationContext, VerifyFailure, calc_gate};
use crate::verify;

pub(super) fn check_no_solution(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<VerifyFailure> {
    if let Some(ok) = verify::ineq_chart::rational_proof(ctx, step) {
        return (!ok).then_some(VerifyFailure::NoSolutionUnproved);
    }
    if let Some(ok) = verify::equation_coordinates::empty(ctx, step) {
        return (!ok).then_some(VerifyFailure::NoSolutionUnproved);
    }
    if let Some(result) = verify::ode_step::reduction::no_solution(ctx, step) {
        return calc_gate(step, result);
    }
    if verify::ineq_union_verify::is_union(ctx.original_problem) {
        return verify::ineq_union_verify::check(ctx, step);
    }
    if verify::lin_elim_ineq_verify::is_lin_elim_system(ctx.original_problem) {
        return verify::lin_elim_ineq_verify::check(ctx, step);
    }
    if let Some(result) = verify::trig_v43_dispatch::check_sys_no_solution(ctx, step) {
        return calc_gate(step, result);
    }
    if verify::ineq_sys_verify::is_system(ctx.original_problem) {
        if !verify::ineq_sys_verify::bound_members(ctx, step) {
            return Some(VerifyFailure::NoSolutionUnproved);
        }
        return verify::ineq_sys_verify::check_no_solution(ctx, Some(step));
    }
    if verify::sos_quad_eq_verify::check(ctx, step)
        || verify::alg_eq_v43_verify::check(ctx, step)
        || verify::rad_eq_v43_verify::check(ctx, step)
        || verify::exp_eq_v43_verify::check(ctx, step)
        || verify::trig_v43_dispatch::check_no_solution(ctx, step)
    {
        return None;
    }
    match verify::trig_eq_verify::check_no_solution(ctx) {
        Some(result) => calc_gate(step, result),
        None => verify::solution::check_no_solution(ctx),
    }
}
