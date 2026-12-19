//! Independent M4 function-analysis certificates: intercepts, parity,
//! extrema, inflection points, and deterministic graph samples.

use core::cmp::Ordering;

use crate::ast::{
    Answer, Confidence, Expr, ExtremumKind, FuncKind, Parity, RelOp, Step, SymbolId, VerifyFailure,
};

use super::domain_check::substitute_expr;
use super::func_verify_poles::local_abs_branch;
use super::func_verify_samples::{check_asymptotes, check_samples};
use super::m4_support::{gate, sign_of};
use super::obligations::VerificationContext;
use super::{diff, domain_check, eval};

type Check = Result<Confidence, VerifyFailure>;

/// Entry point for the `FunctionAnalysisCheck` obligation.
pub(super) fn check_func_analysis(ctx: &VerificationContext<'_>, step: &Step) -> Check {
    gate(func(ctx, step), step)
}

fn func(ctx: &VerificationContext<'_>, step: &Step) -> Check {
    let analysis = match ctx.answer {
        Some(Answer::FunctionAnalysis(value)) => value,
        _ => return Err(VerifyFailure::FunctionAnalysisMismatch),
    };
    let function =
        function_expr(ctx.original_problem).ok_or(VerifyFailure::FunctionAnalysisMismatch)?;
    if ctx.active_domain.base_set != crate::ast::BaseSet::Real
        || analysis.domain.base_set != crate::ast::BaseSet::Real
        || contains_sign(&function)
    {
        return Err(VerifyFailure::FunctionAnalysisMismatch);
    }
    let var = analysis.var.clone();
    check_domain_constraints(&function, analysis)?;
    if let Some(detail) = &step.detail
        && super::func_verify_samples::asymptote_detail(&function, analysis, detail).is_none()
    {
        return Err(VerifyFailure::FunctionAnalysisMismatch);
    }
    let function = check_distances(function, analysis)?;
    super::func_verify_samples::check_intercepts(&function, &var, analysis)?;
    check_parity(&function, &var, analysis.parity)?;
    if let Some(q) = super::func_radical::quadratic(&function, &var) {
        if !super::func_radical::valid(&q, &function, analysis, ctx.active_domain).unwrap_or(false)
        {
            return Err(VerifyFailure::FunctionAnalysisMismatch);
        }
    } else {
        let derivative = diff::differentiate(&function, &var)
            .map_err(|_| VerifyFailure::FunctionAnalysisMismatch)?;
        let second = diff::differentiate(&derivative, &var)
            .map_err(|_| VerifyFailure::FunctionAnalysisMismatch)?;
        check_critical_points(
            &analysis.domain,
            &function,
            &derivative,
            &var,
            &analysis.critical_points,
        )?;
        super::func_verify_samples::check_inflections(
            &analysis.domain,
            &function,
            &second,
            &var,
            &analysis.inflection_points,
        )?;
        check_extrema(
            &analysis.domain,
            &function,
            &var,
            &derivative,
            &second,
            analysis.extrema.as_slice(),
        )?;
        check_asymptotes(ctx, &function, &var, analysis.asymptotes.as_slice())?;
    }
    check_samples(&function, &var, analysis)?;
    Ok(Confidence::Proved)
}

fn check_distances(
    function: Expr,
    analysis: &crate::ast::FunctionAnalysis,
) -> Result<Expr, VerifyFailure> {
    let Some(pair) = crate::poly::unipoly::Distances::parse(&function, &analysis.var) else {
        return Ok(function);
    };
    // Distinct centers give two corners and, for opposite signs only, one zero.
    if analysis.critical_points.len() != 2
        || analysis.x_intercepts.len() != usize::from(pair.opposite)
        || pair.centers.iter().any(|c| {
            !analysis
                .critical_points
                .contains(&crate::canon::surd::QuadSurd::from_rat(c).to_expr())
        })
    {
        return Err(VerifyFailure::FunctionAnalysisMismatch);
    }
    Ok(pair.expression)
}

fn function_expr(problem: &Expr) -> Option<Expr> {
    match problem {
        Expr::Rel(RelOp::Eq, left, right) => {
            if matches!(left.as_ref(), Expr::Symbol(_))
                && !matches!(right.as_ref(), Expr::Symbol(_))
            {
                Some(right.as_ref().clone())
            } else if matches!(right.as_ref(), Expr::Symbol(_))
                && !matches!(left.as_ref(), Expr::Symbol(_))
            {
                Some(left.as_ref().clone())
            } else {
                None
            }
        }
        other => Some(other.clone()),
    }
}

fn check_domain_constraints(
    function: &Expr,
    analysis: &crate::ast::FunctionAnalysis,
) -> Result<(), VerifyFailure> {
    domain_check::check_domain(&analysis.domain, function, function)
}

pub(super) fn value_is(function: &Expr, var: &SymbolId, point: &Expr, target: &Expr) -> bool {
    let value = substitute_expr(function, var, point);
    if let (Some(actual), Some(expected)) = (
        super::exact_eval::constant_expr_value(&value),
        super::exact_eval::constant_expr_value(target),
    ) && actual == expected
    {
        return true;
    }
    matches!(eval::constant_value(&value), Some(coefficient) if coefficient.is_zero() && target == &Expr::int(0))
        || eval::equivalent(&value, target)
        || super::trig_equiv::equivalent(&value, target)
        || super::func_verify_cusp::value_matches_with_roots(&value, target)
}

fn negate(expr: &Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), expr.clone()])
}

fn check_parity(function: &Expr, var: &SymbolId, parity: Parity) -> Result<(), VerifyFailure> {
    if structural_parity(function, var, 0) == Some(parity) {
        return Ok(());
    }
    let reflected = substitute_expr(function, var, &negate(&Expr::Symbol(var.clone())));
    let real = crate::ast::Domain::real();
    let even = eval::equivalent(&reflected, function)
        || super::trig_equiv::equivalent(&reflected, function)
        || super::calc_deriv_equiv::equivalent_in_domain(&reflected, function, &real);
    let odd = eval::equivalent(&reflected, &negate(function))
        || super::trig_equiv::equivalent(&reflected, &negate(function))
        || super::calc_deriv_equiv::equivalent_in_domain(&reflected, &negate(function), &real);
    let ok = match parity {
        Parity::Even => even,
        Parity::Odd => odd,
        Parity::Neither => !even && !odd,
    };
    if ok {
        Ok(())
    } else {
        Err(VerifyFailure::FunctionAnalysisMismatch)
    }
}

fn exponent_even(exponent: &Expr) -> Option<bool> {
    let value = match exponent {
        Expr::Int(value) => value.to_i64()?,
        Expr::Rat(value) if value.is_integer() => value.numer().to_i64()?,
        _ => return None,
    };
    Some(value % 2 == 0)
}

fn structural_parity(expr: &Expr, var: &SymbolId, depth: usize) -> Option<Parity> {
    if depth > 64 {
        return None;
    }
    if !expr.free_symbols().contains(var) {
        return Some(Parity::Even);
    }
    let next = depth + 1;
    match expr {
        Expr::Symbol(name) if name == var => Some(Parity::Odd),
        Expr::Add(items) => {
            let parities = items
                .iter()
                .map(|item| structural_parity(item, var, next))
                .collect::<Option<Vec<_>>>()?;
            if parities.iter().all(|item| *item == Parity::Even) {
                Some(Parity::Even)
            } else if parities.iter().all(|item| *item == Parity::Odd) {
                Some(Parity::Odd)
            } else {
                None
            }
        }
        Expr::Mul(items) => mul_parity(items, var, next),
        Expr::Pow(base, exponent) => {
            if !base.free_symbols().contains(var) {
                return (structural_parity(exponent, var, next) == Some(Parity::Even))
                    .then_some(Parity::Even);
            }
            let base_parity = structural_parity(base, var, next)?;
            match exponent_even(exponent) {
                Some(true) if matches!(base_parity, Parity::Even | Parity::Odd) => {
                    Some(Parity::Even)
                }
                Some(false) if matches!(base_parity, Parity::Even | Parity::Odd) => {
                    Some(base_parity)
                }
                _ => None,
            }
        }
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            match structural_parity(&args[0], var, next)? {
                Parity::Even | Parity::Odd => Some(Parity::Even),
                Parity::Neither => None,
            }
        }
        Expr::Func(kind, args) => func_parity(*kind, args, var, next),
        _ => None,
    }
}

fn mul_parity(items: &[Expr], var: &SymbolId, depth: usize) -> Option<Parity> {
    let mut odd = 0usize;
    for item in items {
        if !item.free_symbols().contains(var) {
            continue;
        }
        match structural_parity(item, var, depth)? {
            Parity::Even => {}
            Parity::Odd => odd += 1,
            Parity::Neither => return None,
        }
    }
    Some(if odd % 2 == 1 {
        Parity::Odd
    } else {
        Parity::Even
    })
}

fn func_parity(kind: FuncKind, args: &[Expr], var: &SymbolId, depth: usize) -> Option<Parity> {
    if args.len() != 1 {
        let parities = args
            .iter()
            .map(|arg| structural_parity(arg, var, depth))
            .collect::<Option<Vec<_>>>()?;
        return parities
            .iter()
            .all(|item| *item == Parity::Even)
            .then_some(Parity::Even);
    }
    let inner = structural_parity(&args[0], var, depth)?;
    let odd = matches!(
        kind,
        FuncKind::Sin
            | FuncKind::Tan
            | FuncKind::Cot
            | FuncKind::Sinh
            | FuncKind::Tanh
            | FuncKind::Asin
            | FuncKind::Atan
            | FuncKind::Csc
            | FuncKind::Sign
    );
    let even = matches!(kind, FuncKind::Cos | FuncKind::Sec | FuncKind::Cosh);
    if odd {
        return matches!(inner, Parity::Even | Parity::Odd).then_some(inner);
    }
    if even {
        return matches!(inner, Parity::Even | Parity::Odd).then_some(Parity::Even);
    }
    (inner == Parity::Even).then_some(Parity::Even)
}

pub(super) fn exact_sign(expr: &Expr) -> Option<Ordering> {
    if let Some(sign) = sign_of(expr) {
        return Some(sign);
    }
    if super::domain_filter_log_ext::is_interval_positive(expr) {
        return Some(Ordering::Greater);
    }
    if super::domain_filter_log_ext::is_interval_negative(expr) {
        return Some(Ordering::Less);
    }
    None
}

pub(super) fn point_in_domain(domain: &crate::ast::Domain, var: &SymbolId, point: &Expr) -> bool {
    if !super::func_verify_poles::is_well_defined_real_point(point) {
        return false;
    }
    domain.constraints.iter().all(|constraint| {
        let inner = match constraint {
            crate::ast::Constraint::NonZero(e)
            | crate::ast::Constraint::Positive(e)
            | crate::ast::Constraint::NonNegative(e)
            | crate::ast::Constraint::Negative(e)
            | crate::ast::Constraint::Zero(e) => e,
        };
        let sign = exact_sign(&substitute_expr(inner, var, point));
        match constraint {
            crate::ast::Constraint::NonZero(_) => sign.is_some_and(|s| s != Ordering::Equal),
            crate::ast::Constraint::Positive(_) => sign == Some(Ordering::Greater),
            crate::ast::Constraint::NonNegative(_) => {
                matches!(sign, Some(Ordering::Greater | Ordering::Equal))
            }
            crate::ast::Constraint::Negative(_) => sign == Some(Ordering::Less),
            crate::ast::Constraint::Zero(_) => sign == Some(Ordering::Equal),
        }
    })
}

fn check_critical_points(
    domain: &crate::ast::Domain,
    function: &Expr,
    derivative: &Expr,
    var: &SymbolId,
    points: &[Expr],
) -> Result<(), VerifyFailure> {
    for point in points {
        if !point_in_domain(domain, var, point) {
            return Err(VerifyFailure::FunctionAnalysisMismatch);
        }
        if value_is(derivative, var, point, &Expr::int(0)) {
            continue;
        }
        if !is_true_abs_corner(function, var, point)
            && !super::func_verify_cusp::is_verified_non_smooth_critical(function, var, point)
        {
            return Err(VerifyFailure::FunctionAnalysisMismatch);
        }
    }
    Ok(())
}

pub(super) fn is_abs_corner(expr: &Expr, var: &SymbolId, point: &Expr, depth: usize) -> bool {
    if depth > 64 {
        return false;
    }
    match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            value_is(&args[0], var, point, &Expr::int(0))
                || is_abs_corner(&args[0], var, point, depth + 1)
        }
        other => other.any_child(|child| is_abs_corner(child, var, point, depth + 1)),
    }
}

fn is_true_abs_corner(function: &Expr, var: &SymbolId, point: &Expr) -> bool {
    if !is_abs_corner(function, var, point, 0) {
        return false;
    }
    let (Some(left), Some(right)) = (
        local_abs_branch(function, var, point, false, 0),
        local_abs_branch(function, var, point, true, 0),
    ) else {
        return false;
    };
    if !(super::func_verify_cusp::is_side_defined(&left, var, point, false, 0)
        && super::func_verify_cusp::is_side_defined(&right, var, point, true, 0))
    {
        return false;
    }
    let (Ok(dl), Ok(dr)) = (
        diff::differentiate(&left, var),
        diff::differentiate(&right, var),
    ) else {
        return false;
    };
    if !(super::func_verify_cusp::is_side_defined(&dl, var, point, false, 0)
        && super::func_verify_cusp::is_side_defined(&dr, var, point, true, 0))
    {
        return false;
    }
    let diff_at = substitute_expr(&Expr::add(vec![dl, negate(&dr)]), var, point);
    sign_of(&diff_at).is_some_and(|s| s != Ordering::Equal)
        || super::domain_filter_log_ext::is_interval_nonzero(&diff_at)
}

fn contains_sign(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Sign, _)) || expr.any_child(contains_sign)
}

fn check_extrema(
    domain: &crate::ast::Domain,
    function: &Expr,
    var: &SymbolId,
    first: &Expr,
    second: &Expr,
    extrema: &[crate::ast::Extremum],
) -> Result<(), VerifyFailure> {
    for extremum in extrema {
        if !point_in_domain(domain, var, &extremum.x)
            || !super::func_verify_poles::is_well_defined_real_point(&extremum.y)
            || !value_is(function, var, &extremum.x, &extremum.y)
        {
            return Err(VerifyFailure::FunctionAnalysisMismatch);
        }
        let min = extremum.kind == ExtremumKind::LocalMin;
        let ok = if super::func_verify_cusp::is_non_smooth_site(function, var, &extremum.x, 0) {
            corner_extremum(function, var, &extremum.x, min)
                || super::func_verify_cusp::verified_non_smooth_extremum(
                    function,
                    var,
                    &extremum.x,
                    min,
                )
        } else {
            if !value_is(first, var, &extremum.x, &Expr::int(0)) {
                return Err(VerifyFailure::FunctionAnalysisMismatch);
            }
            match sign_of(&substitute_expr(second, var, &extremum.x)) {
                Some(Ordering::Greater) => min,
                Some(Ordering::Less) => !min,
                Some(Ordering::Equal) => higher_derivative_extremum(second, var, &extremum.x, min),
                None => false,
            }
        };
        if !ok {
            return Err(VerifyFailure::FunctionAnalysisMismatch);
        }
    }
    Ok(())
}

fn corner_extremum(function: &Expr, var: &SymbolId, point: &Expr, minimum: bool) -> bool {
    let (Some(fl), Some(fr)) = (
        local_abs_branch(function, var, point, false, 0),
        local_abs_branch(function, var, point, true, 0),
    ) else {
        return false;
    };
    if !(super::func_verify_cusp::is_side_defined(&fl, var, point, false, 0)
        && super::func_verify_cusp::is_side_defined(&fr, var, point, true, 0))
    {
        return false;
    }
    let (Some(sl), Some(sr)) = (
        branch_slope_sign(&fl, var, point, false),
        branch_slope_sign(&fr, var, point, true),
    ) else {
        return false;
    };
    if minimum {
        sl == Ordering::Less && sr == Ordering::Greater
    } else {
        sl == Ordering::Greater && sr == Ordering::Less
    }
}

fn higher_derivative_extremum(second: &Expr, var: &SymbolId, point: &Expr, minimum: bool) -> bool {
    let mut current = second.clone();
    for order in 3..=8usize {
        let Ok(next) = diff::differentiate(&current, var) else {
            return false;
        };
        current = next;
        match sign_of(&substitute_expr(&current, var, point)) {
            Some(Ordering::Equal) => continue,
            Some(sign) if order % 2 == 0 => {
                return (minimum && sign == Ordering::Greater)
                    || (!minimum && sign == Ordering::Less);
            }
            _ => return false,
        }
    }
    false
}

fn branch_slope_sign(branch: &Expr, var: &SymbolId, point: &Expr, right: bool) -> Option<Ordering> {
    let mut current = branch.clone();
    for order in 1..=6usize {
        current = diff::differentiate(&current, var).ok()?;
        let sign = sign_of(&substitute_expr(&current, var, point))?;
        if sign == Ordering::Equal {
            continue;
        }
        return Some(if !right && order % 2 == 0 {
            sign.reverse()
        } else {
            sign
        });
    }
    None
}
