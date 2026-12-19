//! Bind the displayed stationary equation, slopes and point to the checked analysis.

use crate::ast::{
    CalcKind, CalcLine, Expr, Extremum, ExtremumKind, FunctionAnalysis, LimitDir, RelOp,
    StepDetail, SymbolId,
};

use super::domain_check::substitute_expr;
use super::exact_eval::constant_rational;
use super::func_verify_poles::local_abs_branch;
use super::{diff, eval, rational_eval};

pub(super) fn property_detail(
    function: &Expr,
    analysis: &FunctionAnalysis,
    detail: Option<&StepDetail>,
) -> Option<()> {
    let var = &analysis.var;
    let quadratic = analysis.domain.constraints.is_empty()
        && rational_eval::univariate_fraction(function, &Expr::int(0), var)
            .is_some_and(|(n, d)| n.degree() == Some(2) && d.degree() == Some(0));
    if quadratic
        && !matches!((&analysis.extrema[..], &analysis.critical_points[..]),
        ([point], [root]) if &point.x == root)
    {
        return None;
    }
    let Some(detail) = detail else {
        return Some(());
    };
    let StepDetail::Calculations(lines) = detail else {
        return None;
    };
    match (lines.as_slice(), analysis.extrema.as_slice()) {
        ([zero, root, value, second, sign], [point]) if quadratic => {
            let [Expr::Rel(RelOp::Eq, first, rhs)] = plain(zero, None)? else {
                return None;
            };
            let [quotient, x] = plain(root, Some(Expr::Symbol(var.clone())))? else {
                return None;
            };
            let derivative = f(2, Expr::Symbol(var.clone()));
            let op = match point.kind {
                ExtremumKind::LocalMin => RelOp::Gt,
                ExtremumKind::LocalMax => RelOp::Lt,
            };
            if **rhs != Expr::int(0)
                || !eval::equivalent(first, &diff::differentiate(function, var).ok()?)
                || x != &point.x
                || constant_rational(quotient)? != constant_rational(x)?
                || second.kind != CalcKind::Deriv
                || second.var.as_ref() != Some(var)
                || second.lhs.as_ref() != Some(&derivative)
                || second.formula != Some(Expr::deriv(function.clone(), Some(var.clone()), 2))
                || second.chain.len() != 1
                || plain(sign, None)? != [Expr::rel(op, derivative, Expr::int(0))]
            {
                return None;
            }
            point_value(function, var, point, value)
        }
        ([left, right, value], [point]) => {
            branch_slope(function, var, &point.x, left, LimitDir::Left)?;
            branch_slope(function, var, &point.x, right, LimitDir::Right)?;
            point_value(function, var, point, value)
        }
        _ => super::func_verify_samples::asymptote_detail(function, analysis, detail),
    }
}

fn branch_slope(
    function: &Expr,
    var: &SymbolId,
    x: &Expr,
    row: &CalcLine,
    dir: LimitDir,
) -> Option<()> {
    let branch = local_abs_branch(function, var, x, dir == LimitDir::Right, 0)?;
    let (n, d) = rational_eval::univariate_fraction(&branch, &Expr::int(0), var)?;
    let slope = Expr::limit(
        f(1, Expr::Symbol(var.clone())),
        Some(var.clone()),
        x.clone(),
        dir,
    );
    let [number] = plain(row, Some(slope))? else {
        return None;
    };
    (n.degree() == Some(1)
        && d.degree() == Some(0)
        && constant_rational(number)? == n.coeff(1).checked_div(&d.coeff(0)).ok()?)
    .then_some(())
}

fn f(order: u8, arg: Expr) -> Expr {
    Expr::func_call(SymbolId::new("f"), order, vec![arg])
}

fn plain(row: &CalcLine, lhs: Option<Expr>) -> Option<&[Expr]> {
    (row.kind == CalcKind::ExprChain
        && row.lhs == lhs
        && row.formula.is_none()
        && row.var.is_none())
    .then_some(&row.chain)
}

fn point_value(function: &Expr, var: &SymbolId, point: &Extremum, row: &CalcLine) -> Option<()> {
    let [substitution, y] = plain(row, Some(f(0, point.x.clone())))? else {
        return None;
    };
    (substitution == &substitute_expr(function, var, &point.x) && y == &point.y).then_some(())
}
