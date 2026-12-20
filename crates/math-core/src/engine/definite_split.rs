//! Interior integrable-singularity splitting for definite integrals
//! (`∫_a^b f(x) dx = ∫_a^c f(x) dx + ∫_c^b f(x) dx` when `c ∈ (a, b)` is a single
//! integrable singularity whose left and right improper limits converge).

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, CalcKind, CalcLine, Confidence, Expr, LimitDir, Obligation, Step, StepDetail, StepKind,
    SymbolId, Unsupported,
};
use crate::canon::eval::{as_rat, rat_to_expr};
use crate::canon::{canon, canon_expand};
use crate::poly::rational;
use crate::poly::unipoly::UniPoly;

use super::area;
use super::definite_endpoint::{Endpoint, endpoint_limit};
use super::integrate;
use super::kernels::{KernelOutcome, KernelStep};

/// Finds a unique interior polynomial singularity `c ∈ (lower, upper)` and
/// evaluates `∫_a^b f = (F(c-) - F(a+)) + (F(b-) - F(c+))` if both halves converge.
pub(super) fn split_interior_singularity(
    current: &Expr,
    body: &Expr,
    var: &SymbolId,
    lower: &Expr,
    upper: &Expr,
    risky: &[Expr],
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(split) = unique_interior_singularity(body, var, lower, upper, risky)? else {
        return Ok(None);
    };
    let (primitive, _method) = integrate::find_antiderivative(body, var)?;
    let forward = match (as_rat(lower), as_rat(upper)) {
        (Some(a), Some(b)) => a <= b,
        _ => area::approximate(lower)
            .zip(area::approximate(upper))
            .is_none_or(|(a, b)| a <= b),
    };
    let (dir_lo, dir_cl, dir_cr, dir_hi) = if forward {
        (
            LimitDir::Right,
            LimitDir::Left,
            LimitDir::Right,
            LimitDir::Left,
        )
    } else {
        (
            LimitDir::Left,
            LimitDir::Right,
            LimitDir::Left,
            LimitDir::Right,
        )
    };
    let (Endpoint::Finite(a), Endpoint::Finite(cl), Endpoint::Finite(cr), Endpoint::Finite(b)) = (
        endpoint_limit(&primitive, var, lower, dir_lo)?.unwrap_or(Endpoint::DoesNotExist),
        endpoint_limit(&primitive, var, &split, dir_cl)?.unwrap_or(Endpoint::DoesNotExist),
        endpoint_limit(&primitive, var, &split, dir_cr)?.unwrap_or(Endpoint::DoesNotExist),
        endpoint_limit(&primitive, var, upper, dir_hi)?.unwrap_or(Endpoint::DoesNotExist),
    ) else {
        return Ok(None);
    };
    let (a, b) = (even_power_value(a), even_power_value(b));
    let left_val = canon_expand(&Expr::add(vec![cl, Expr::mul(vec![Expr::int(-1), a])]))?;
    let right_val = canon_expand(&Expr::add(vec![b, Expr::mul(vec![Expr::int(-1), cr])]))?;
    let total = canon_expand(&Expr::add(vec![left_val.clone(), right_val.clone()]))
        .or_else(|_| canon(&Expr::add(vec![left_val.clone(), right_val.clone()])))?;
    let mut guards = Vec::new();
    super::m3_trig_fallback::collect_eval_guards(body, &mut guards);
    Ok(Some(build_split_outcome(
        current, body, var, lower, upper, split, primitive, left_val, right_val, total, guards,
    )))
}

// Even powers of a real odd root agree at opposite arguments.
fn even_power_value(expr: Expr) -> Expr {
    if let Expr::Mul(items) = expr {
        return Expr::mul(items.into_iter().map(even_power_value).collect());
    }
    if let Expr::Pow(base, exponent) = &expr
        && let Some(v) = as_rat(base)
        && v.is_negative()
        && let Some(e) = as_rat(exponent)
        && e.numer().to_i64().is_some_and(|n| n % 2 == 0)
        && e.denom().to_i64().is_some_and(|d| d % 2 != 0)
    {
        return Expr::pow(rat_to_expr(&v.abs()), (**exponent).clone());
    }
    expr
}

fn unique_interior_singularity(
    body: &Expr,
    var: &SymbolId,
    lower: &Expr,
    upper: &Expr,
    risky: &[Expr],
) -> Result<Option<Expr>, Unsupported> {
    let mut points = Vec::new();
    for candidate in risky {
        let Ok(Some(poly)) = UniPoly::from_expr(candidate, var) else {
            continue;
        };
        let Some(roots) = area::polynomial_roots(&poly) else {
            return Ok(None);
        };
        for root in roots {
            let expr = root.to_expr();
            if area::strictly_inside(&expr, lower, upper) && !points.contains(&expr) {
                points.push(expr);
            }
        }
    }
    if let Some(form) = rational::extract_rational(body, var)? {
        let Some(roots) = area::polynomial_roots(&form.denom) else {
            return Ok(None);
        };
        for root in roots {
            let expr = root.to_expr();
            if area::strictly_inside(&expr, lower, upper) && !points.contains(&expr) {
                points.push(expr);
            }
        }
    }
    Ok((points.len() == 1).then(|| points.remove(0)))
}

fn expr_chain_line(lhs: Expr, var: &SymbolId, rhs: Expr) -> CalcLine {
    CalcLine {
        kind: CalcKind::ExprChain,
        lhs: Some(lhs),
        var: Some(var.clone()),
        formula: None,
        chain: vec![rhs],
        confidence: Confidence::Proved,
    }
}

#[allow(clippy::too_many_arguments)]
fn build_split_outcome(
    current: &Expr,
    body: &Expr,
    var: &SymbolId,
    lower: &Expr,
    upper: &Expr,
    split: Expr,
    primitive: Expr,
    left_val: Expr,
    right_val: Expr,
    total: Expr,
    guards: Vec<crate::ast::Constraint>,
) -> KernelOutcome {
    let split_sum = Expr::add(vec![
        Expr::integral(
            body.clone(),
            Some(var.clone()),
            Some((lower.clone(), split.clone())),
        ),
        Expr::integral(
            body.clone(),
            Some(var.clone()),
            Some((split.clone(), upper.clone())),
        ),
    ]);
    let split_line = expr_chain_line(current.clone(), var, split_sum);
    let sum_line = expr_chain_line(Expr::add(vec![left_val, right_val]), var, total.clone());
    let first = KernelStep {
        after: current.clone(),
        obligation: Obligation::ExprIdentity,
        args: vec![split.clone()],
        kind: StepKind::Conclusion,
        rule: Some("area_find_zeros"),
        detail: Some(StepDetail::Calculations(vec![split_line])),
        substeps: Vec::new(),
    };
    let last = KernelStep {
        after: total.clone(),
        obligation: Obligation::DefiniteIntegralCheck,
        args: vec![primitive, split],
        kind: Step::default_kind_for(&Obligation::DefiniteIntegralCheck),
        rule: Some("integrate_improper"),
        detail: Some(StepDetail::Calculations(vec![sum_line])),
        substeps: Vec::new(),
    };
    KernelOutcome {
        step: first,
        answer: Some(Answer::Expr(total)),
        guards,
        extra_steps: vec![(None, last)],
    }
}

pub(super) fn is_damped_exp_trig_zero(expr: &Expr, var: &SymbolId) -> bool {
    let Expr::Mul(items) = expr else {
        return false;
    };
    let mut has_decay = false;
    for item in items {
        if let Expr::Pow(base, exp) = item
            && matches!(base.as_ref(), Expr::Const(crate::ast::MathConst::E))
            && is_total_real_poly(exp, var, 0)
            && let Ok((d, _)) = super::deriv_rules::differentiate(exp, var)
            && d.free_symbols().is_empty()
            && canon(&d)
                .ok()
                .and_then(|c| crate::canon::eval::as_rat(&c))
                .is_some_and(|r| r.is_negative())
        {
            has_decay = true;
        } else if !is_bounded_trig(item, var, 0) {
            return false;
        }
    }
    has_decay
}

fn is_bounded_trig(expr: &Expr, var: &SymbolId, depth: usize) -> bool {
    if depth > 16 {
        return false;
    }
    match expr {
        Expr::Int(_)
        | Expr::Rat(_)
        | Expr::Const(crate::ast::MathConst::Pi | crate::ast::MathConst::E) => true,
        Expr::Func(crate::ast::FuncKind::Sin | crate::ast::FuncKind::Cos, args)
            if args.len() == 1 =>
        {
            is_total_real_poly(&args[0], var, 0)
        }
        Expr::Add(items) | Expr::Mul(items) => {
            items.iter().all(|i| is_bounded_trig(i, var, depth + 1))
        }
        Expr::Pow(b, e) => {
            crate::canon::eval::as_rat(e).is_some_and(|r| r.is_integer() && r.is_positive())
                && is_bounded_trig(b, var, depth + 1)
        }
        _ => false,
    }
}

fn is_total_real_poly(expr: &Expr, var: &SymbolId, depth: usize) -> bool {
    if depth > 16 {
        return false;
    }
    match expr {
        Expr::Int(_)
        | Expr::Rat(_)
        | Expr::Const(crate::ast::MathConst::Pi | crate::ast::MathConst::E) => true,
        Expr::Symbol(s) => s == var,
        Expr::Add(items) | Expr::Mul(items) => {
            items.iter().all(|i| is_total_real_poly(i, var, depth + 1))
        }
        Expr::Pow(b, e) => {
            crate::canon::eval::as_rat(e).is_some_and(|r| r.is_integer() && r.is_positive())
                && is_total_real_poly(b, var, depth + 1)
        }
        _ => false,
    }
}
