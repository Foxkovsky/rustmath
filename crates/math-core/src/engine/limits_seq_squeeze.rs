#![forbid(unsafe_code)]
//! Exponential-ratio sequences and bounded-oscillation squeeze limits at `±inf`.

use crate::ast::{
    CalcKind, CalcLine, Confidence, Expr, FuncKind, IndeterminateForm, StepDetail, SymbolId,
    Unsupported,
};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::num::Rat;

use super::kernels::KernelOutcome;
use super::limits_asym_dom::asym_dom;
use super::limits_helpers::{self, LimitData, LimitValue};
use super::limits_nested_rad::{
    finish_outcome, flatten_add, flatten_mul, form_detail, limit_expr, transform_step,
};
use super::m3_limit_forms::{ratio, split_quotient_factors};

/// Solves rational-base exponential ratios and bounded-oscillation squeeze limits at `±inf`.
pub(super) fn solve_seq_or_squeeze(
    current: &Expr,
    data: &LimitData,
    positive: bool,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if let Some(out) = solve_exp_ratio(current, data, positive)? {
        return Ok(Some(out));
    }
    if let Some(out) = solve_exp_poly_decay(current, data, positive)? {
        return Ok(Some(out));
    }
    solve_squeeze_zero(current, data, positive)
}

fn solve_exp_poly_decay(
    current: &Expr,
    data: &LimitData,
    positive: bool,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(term) = asym_dom(&data.body, &data.var, positive, 0) else {
        return Ok(None);
    };
    if term.exp_base.is_one() || (term.exp_base, term.poly) >= (Rat::one(), Rat::zero()) {
        return Ok(None);
    }
    Ok(Some(finish_outcome(
        Vec::new(),
        LimitValue::Finite(Expr::int(0)),
        current,
        data,
    )))
}

fn solve_exp_ratio(
    current: &Expr,
    data: &LimitData,
    positive: bool,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let (num, den) = split_quotient_factors(&data.body);
    let (Some(nt), Some(dt)) = (
        extract_exp_sum(&num, &data.var),
        extract_exp_sum(&den, &data.var),
    ) else {
        return Ok(None);
    };
    if nt.is_empty() || dt.is_empty() {
        return Ok(None);
    }
    let Some(dom_base) = dominant_exp_base(&nt, &dt, positive) else {
        return Ok(None);
    };
    let has_exp = nt.iter().chain(dt.iter()).any(|(_, b)| !b.is_one());
    if !has_exp {
        return Ok(None);
    }
    let Some(lead_n) = sum_coeff_for_base(&nt, &dom_base) else {
        return Ok(None);
    };
    let Some(lead_d) = sum_coeff_for_base(&dt, &dom_base) else {
        return Ok(None);
    };
    if lead_d.is_zero() {
        return Ok(None);
    }
    let Ok(val_rat) = lead_n.checked_div(&lead_d) else {
        return Ok(None);
    };
    let mut steps = Vec::new();
    if !dom_base.is_one() {
        let div_n = divide_exp_sum(&nt, &dom_base, &data.var)?;
        let div_d = divide_exp_sum(&dt, &dom_base, &data.var)?;
        let rewritten = canon(&ratio(div_n, div_d))?;
        steps.push(transform_step(
            limit_expr(rewritten, data),
            "limit_divide_power",
            Some(form_detail(
                IndeterminateForm::InfinityOverInfinity,
                current,
                &data.var,
            )),
        ));
    }
    Ok(Some(finish_outcome(
        steps,
        LimitValue::Finite(limits_helpers::rat_expr(&val_rat)),
        current,
        data,
    )))
}

fn split_osc_env(body: &Expr, var: &SymbolId) -> Option<(Vec<Expr>, Expr)> {
    let mut factors = Vec::new();
    flatten_mul(body, &mut factors);
    let (mut osc, mut env) = (Vec::new(), Vec::new());
    for f in factors {
        if is_bounded_osc(f, var, 0) {
            osc.push(f.clone());
        } else {
            env.push(f.clone());
        }
    }
    if osc.is_empty() || env.is_empty() {
        return None;
    }
    let env_raw = if env.len() == 1 {
        env.remove(0)
    } else {
        Expr::mul(env)
    };
    Some((osc, env_raw))
}

fn solve_squeeze_zero(
    current: &Expr,
    data: &LimitData,
    positive: bool,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((osc, env_raw)) = split_osc_env(&data.body, &data.var) else {
        return Ok(None);
    };
    let Some(term) = asym_dom(&env_raw, &data.var, positive, 0) else {
        return Ok(None);
    };
    if (term.exp_base, term.poly) >= (Rat::one(), Rat::zero()) {
        return Ok(None);
    }
    let env_clean = canon(&rewrite_var_roots(&env_raw, &data.var, positive, 0))?;
    let mut body_parts = vec![env_clean.clone()];
    body_parts.extend(osc);
    let separated = Expr::mul(body_parts);
    let env_lim = limit_expr(env_clean, data);
    let detail = StepDetail::Calculations(vec![CalcLine {
        kind: CalcKind::Limit {
            indeterminate: None,
        },
        lhs: None,
        var: Some(data.var.clone()),
        formula: Some(env_lim),
        chain: vec![Expr::int(0)],
        confidence: Confidence::Proved,
    }]);
    let next_expr = limit_expr(separated, data);
    if crate::verify::is_no_op(current, &next_expr)
        || crate::display_ast::expr_to_display(current)
            == crate::display_ast::expr_to_display(&next_expr)
    {
        let mut outcome =
            finish_outcome(Vec::new(), LimitValue::Finite(Expr::int(0)), current, data);
        outcome.step.detail = Some(detail);
        return Ok(Some(outcome));
    }
    let step1 = transform_step(next_expr, "limit_algebraic", Some(detail));
    Ok(Some(finish_outcome(
        vec![step1],
        LimitValue::Finite(Expr::int(0)),
        current,
        data,
    )))
}

fn rewrite_var_roots(expr: &Expr, var: &SymbolId, positive: bool, depth: usize) -> Expr {
    if depth > 48 {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Func(FuncKind::Root, args) if args.len() == 2 && positive => {
            if let Some(k) = as_rat(&args[0]).filter(Rat::is_integer)
                && let Ok(inv) = k.checked_recip()
            {
                if let Expr::Pow(b, e) = &args[1]
                    && matches!(b.as_ref(), Expr::Symbol(s) if s == var)
                    && let Some(m) = as_rat(e).filter(Rat::is_integer)
                    && let Ok(frac) = m.checked_mul(&inv)
                {
                    return Expr::pow(Expr::Symbol(var.clone()), limits_helpers::rat_expr(&frac));
                }
                if matches!(&args[1], Expr::Symbol(s) if s == var) {
                    return Expr::pow(Expr::Symbol(var.clone()), limits_helpers::rat_expr(&inv));
                }
            }
            expr.clone()
        }
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|i| rewrite_var_roots(i, var, positive, next))
                .collect(),
        ),
        Expr::Pow(b, e) => Expr::pow(
            rewrite_var_roots(b, var, positive, next),
            e.as_ref().clone(),
        ),
        _ => expr.clone(),
    }
}

fn extract_exp_sum(expr: &Expr, var: &SymbolId) -> Option<Vec<(Rat, Rat)>> {
    let mut items = Vec::new();
    flatten_add(expr, &mut items);
    let mut out = Vec::new();
    for item in items {
        out.push(extract_exp_term(item, var)?);
    }
    Some(out)
}

fn extract_exp_term(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let (mut coeff, mut base) = (Rat::one(), None);
    for f in factors {
        if let Some(r) = as_rat(&canon(f).ok()?) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if let Expr::Pow(b, e) = f
            && let Some(b_rat) = as_rat(&canon(b).ok()?)
            && b_rat.is_positive()
            && !b_rat.is_one()
            && let Ok(Some(ep)) = crate::poly::unipoly::UniPoly::from_expr(e, var)
            && ep.degree() == Some(1)
            && base.is_none()
        {
            let a = ep
                .coeff(1)
                .is_integer()
                .then(|| ep.coeff(1).numer().to_i64())??;
            let d = ep
                .coeff(0)
                .is_integer()
                .then(|| ep.coeff(0).numer().to_i64())??;
            let (a32, d32) = (i32::try_from(a).ok()?, i32::try_from(d).ok()?);
            if a32.unsigned_abs() > 8 || d32.unsigned_abs() > 16 {
                return None;
            }
            coeff = coeff.checked_mul(&b_rat.checked_pow(d32).ok()?).ok()?;
            base = Some(b_rat.checked_pow(a32).ok()?);
        } else {
            return None;
        }
    }
    Some((coeff, base.unwrap_or_else(Rat::one)))
}

fn dominant_exp_base(nt: &[(Rat, Rat)], dt: &[(Rat, Rat)], positive: bool) -> Option<Rat> {
    let bases = nt.iter().chain(dt.iter()).map(|(_, b)| b);
    if positive {
        bases.max().cloned()
    } else {
        bases.min().cloned()
    }
}

fn sum_coeff_for_base(terms: &[(Rat, Rat)], base: &Rat) -> Option<Rat> {
    let mut acc = Rat::zero();
    for (c, b) in terms {
        if b == base {
            acc = acc.checked_add(c).ok()?;
        }
    }
    Some(acc)
}

fn divide_exp_sum(terms: &[(Rat, Rat)], dom: &Rat, var: &SymbolId) -> Result<Expr, Unsupported> {
    let mut out = Vec::new();
    for (c, b) in terms {
        let Ok(ratio_b) = b.checked_div(dom) else {
            return Err(Unsupported::OutOfScope("exp_base_divide"));
        };
        let term = if ratio_b.is_one() {
            limits_helpers::rat_expr(c)
        } else {
            let pow = Expr::pow(
                limits_helpers::rat_expr(&ratio_b),
                Expr::Symbol(var.clone()),
            );
            if c.is_one() {
                pow
            } else {
                Expr::mul(vec![limits_helpers::rat_expr(c), pow])
            }
        };
        out.push(term);
    }
    canon(&if out.len() == 1 {
        out.remove(0)
    } else {
        Expr::add(out)
    })
}

fn is_bounded_osc(expr: &Expr, var: &SymbolId, depth: usize) -> bool {
    if depth > 32 {
        return false;
    }
    match expr {
        Expr::Func(FuncKind::Sin | FuncKind::Cos, args) if args.len() == 1 => {
            is_total_real_poly(&args[0], var, 0)
        }
        Expr::Pow(b, e) => {
            as_rat(e).is_some_and(|r| r.is_integer() && r.is_positive())
                && is_bounded_osc(b, var, depth + 1)
        }
        _ => false,
    }
}

fn is_total_real_poly(expr: &Expr, var: &SymbolId, depth: usize) -> bool {
    if depth > 32 {
        return false;
    }
    match expr {
        Expr::Int(_) | Expr::Rat(_) => true,
        Expr::Symbol(s) => s == var,
        Expr::Add(items) | Expr::Mul(items) => {
            items.iter().all(|i| is_total_real_poly(i, var, depth + 1))
        }
        Expr::Pow(b, e) => {
            as_rat(e).is_some_and(|r| r.is_integer() && r.is_positive())
                && is_total_real_poly(b, var, depth + 1)
        }
        _ => false,
    }
}
