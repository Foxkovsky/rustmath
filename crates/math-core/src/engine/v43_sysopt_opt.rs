//! Family C1 (part 1): weighted AM-GM power extrema, 2D piecewise-linear
//! `abs` LP-dual minimization, `min2`/`max2` inequalities.
#![forbid(unsafe_code)]

use crate::ast::{Expr, Opts, RelOp, Report, Solution, Unsupported};

use crate::poly::unipoly::UniPoly;

use super::common::{diff_expr, func_args, intersect_intervals, solve_poly_ineq, union_intervals};

use super::build_interval_sol;

pub(super) use crate::ast::optimization::OptKind;

/// Entrypoint for Family C1 extended optimization & `min2`/`max2` inequalities.
pub(super) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if let Some(res) = try_solve_minmax2_ineq(input, opts)? {
        return Ok(Some(res));
    }
    if let Some(res) = super::opt_bound::try_solve_amgm_pow_opt(input) {
        return Ok(Some(res));
    }
    if let Some(res) = super::opt_bound::try_solve_abs_2d_opt(input) {
        return Ok(Some(res));
    }
    Ok(super::opt_cs::try_solve_two_circle_cs(input))
}

/// O9: `min2(A, B) op min2(C, D)` and `max2(A, B) op max2(C, D)`.
fn try_solve_minmax2_ineq(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Expr::Rel(op, l, r) = input else {
        return Ok(None);
    };
    if matches!(op, RelOp::Eq | RelOp::Neq) {
        return Ok(None);
    }
    let (is_min, [a, b], [c, d]) =
        if let (Some(la), Some(ra)) = (func_args(l, "min2", 2), func_args(r, "min2", 2)) {
            (true, [&la[0], &la[1]], [&ra[0], &ra[1]])
        } else if let (Some(la), Some(ra)) = (func_args(l, "max2", 2), func_args(r, "max2", 2)) {
            (false, [&la[0], &la[1]], [&ra[0], &ra[1]])
        } else {
            return Ok(None);
        };
    let syms = input.free_symbols();
    let (1, Some(var)) = (syms.len(), syms.into_iter().next()) else {
        return Ok(None);
    };
    if opts.target_var().is_some_and(|tv| tv != &var) {
        return Ok(None);
    }
    let Some(ivs) = solve_minmax2_branches(is_min, *op, &var, (a, b), (c, d)) else {
        return Ok(None);
    };
    Ok(build_interval_sol(input, var, ivs, "ineq_system_intersect"))
}

fn solve_minmax2_branches(
    is_min: bool,
    op: RelOp,
    var: &crate::ast::SymbolId,
    lhs: (&Expr, &Expr),
    rhs: (&Expr, &Expr),
) -> Option<Vec<crate::ast::Interval>> {
    let (a, b) = lhs;
    let (c, d) = rhs;
    let pair = |x: &Expr, y: &Expr| -> Option<Vec<crate::ast::Interval>> {
        solve_poly_ineq(&UniPoly::from_expr(&diff_expr(x, y), var).ok()??, op)
    };
    let left_or = (is_min && matches!(op, RelOp::Lt | RelOp::Le))
        || (!is_min && matches!(op, RelOp::Gt | RelOp::Ge));
    let (b1, b2) = if left_or {
        (
            intersect_intervals(&pair(a, c)?, &pair(a, d)?)?,
            intersect_intervals(&pair(b, c)?, &pair(b, d)?)?,
        )
    } else {
        (
            intersect_intervals(&pair(a, c)?, &pair(b, c)?)?,
            intersect_intervals(&pair(a, d)?, &pair(b, d)?)?,
        )
    };
    let mut combined = b1;
    combined.extend(b2);
    union_intervals(combined)
}
