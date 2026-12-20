//! Bounded algebraic expansion for elementary integrands such as
//! `x^2*(2*x^2 + x)^2`, `sqrt(x)*(x^2 + 1)`, `(x^2 + 1)/sqrt(x)`, and `(x + e^x)^2`.

use crate::ast::{Expr, FuncKind, MathConst, SymbolId, Unsupported};
use crate::canon::canon;

use super::integrate_parts::merge_powers;

const MAX_EXPAND_POWER: i64 = 4;
const MAX_EXPAND_TERMS: usize = 16;
const MAX_EXPAND_NODES: usize = 160;

/// Expands products and small integer powers of sums into a flat sum when the
/// result stays within the integration expansion budget and differs from input.
pub(crate) fn expand_for_integration(
    expr: &Expr,
    var: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    if expr.node_count() > MAX_EXPAND_NODES
        || !has_expandable_structure(expr, var)
        || has_direct_power_usub(expr, var)
    {
        return Ok(None);
    }
    let Some(terms) = expand_terms(expr, 0)? else {
        return Ok(None);
    };
    if terms.len() < 2 || terms.len() > MAX_EXPAND_TERMS {
        return Ok(None);
    }
    let mut normalized = Vec::with_capacity(terms.len());
    for term in terms {
        let merged = merge_powers(&canon(&term)?)?;
        normalized.push(canon(&flatten_exp_powers(&merged))?);
    }
    let expanded = canon(&Expr::add(normalized))?;
    if expanded == *expr || expanded.node_count() > MAX_EXPAND_NODES {
        return Ok(None);
    }
    if !matches!(expanded, Expr::Add(_)) {
        return Ok(None);
    }
    Ok(Some(expanded))
}

fn has_direct_power_usub(expr: &Expr, var: &SymbolId) -> bool {
    let Expr::Mul(items) = expr else {
        return false;
    };
    for item in items {
        if let Expr::Pow(base, exp) = item
            && matches!(base.as_ref(), Expr::Add(_))
            && small_expand_power(exp).is_some()
            && let Ok((deriv, _)) = super::deriv_rules::differentiate(base, var)
            && deriv.free_symbols().contains(var)
            && let Ok(d_canon) = canon(&deriv)
            && let Some(quot) = super::integrate_usub::divide_by_derivative(expr, &d_canon, var)
            && !super::integrate::replace(&quot, base, &Expr::int(1))
                .free_symbols()
                .contains(var)
        {
            return true;
        }
    }
    false
}

fn has_expandable_structure(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Add(items) => items.iter().any(|item| has_expandable_structure(item, var)),
        Expr::Mul(items) => {
            items.len() >= 2
                && items.iter().any(|item| contains_var_sum_or_pow(item, var))
                && items.iter().any(|item| item.free_symbols().contains(var))
        }
        Expr::Pow(base, exp) => {
            matches!(base.as_ref(), Expr::Add(items) if items.len() >= 2 && items.len() <= 4)
                && base.free_symbols().contains(var)
                && small_expand_power(exp).is_some()
        }
        _ => false,
    }
}

fn contains_var_sum_or_pow(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Add(items) => items.len() >= 2 && expr.free_symbols().contains(var),
        Expr::Pow(base, exp) => {
            matches!(base.as_ref(), Expr::Add(items) if items.len() >= 2 && items.len() <= 4)
                && base.free_symbols().contains(var)
                && small_expand_power(exp).is_some()
        }
        _ => false,
    }
}

fn small_expand_power(exp: &Expr) -> Option<usize> {
    let Expr::Int(v) = exp else {
        return None;
    };
    let n = v.to_i64()?;
    if (2..=MAX_EXPAND_POWER).contains(&n) {
        usize::try_from(n).ok()
    } else {
        None
    }
}

fn expand_terms(expr: &Expr, depth: usize) -> Result<Option<Vec<Expr>>, Unsupported> {
    if depth > 8 {
        return Ok(None);
    }
    match expr {
        Expr::Add(items) => {
            let mut out = Vec::new();
            for item in items {
                let Some(sub) = expand_terms(item, depth + 1)? else {
                    return Ok(None);
                };
                out.extend(sub);
                if out.len() > MAX_EXPAND_TERMS {
                    return Ok(None);
                }
            }
            Ok(Some(out))
        }
        Expr::Mul(items) => {
            let mut acc = vec![Expr::int(1)];
            for item in items {
                let Some(factor_terms) = expand_terms(item, depth + 1)? else {
                    return Ok(None);
                };
                let Some(next) = multiply_term_lists(&acc, &factor_terms)? else {
                    return Ok(None);
                };
                acc = next;
            }
            Ok(Some(acc))
        }
        Expr::Pow(base, exp) => {
            if let Some(power) = small_expand_power(exp)
                && matches!(base.as_ref(), Expr::Add(_))
            {
                let Some(base_terms) = expand_terms(base, depth + 1)? else {
                    return Ok(None);
                };
                let mut acc = base_terms.clone();
                for _ in 1..power {
                    let Some(next) = multiply_term_lists(&acc, &base_terms)? else {
                        return Ok(None);
                    };
                    acc = next;
                }
                return Ok(Some(acc));
            }
            Ok(Some(vec![rewrite_sqrt_power(expr)]))
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            Ok(Some(vec![Expr::pow(args[0].clone(), Expr::rat(1, 2))]))
        }
        other => Ok(Some(vec![other.clone()])),
    }
}

fn is_pos_const_exp_base(expr: &Expr) -> bool {
    matches!(expr, Expr::Const(MathConst::E | MathConst::Pi))
        || crate::canon::eval::as_rat(expr).is_some_and(|r| r.is_positive() && !r.is_one())
}

fn flatten_exp_powers(expr: &Expr) -> Expr {
    match expr {
        Expr::Pow(base, exp) => {
            if let Expr::Pow(inner, inner_exp) = base.as_ref()
                && is_pos_const_exp_base(inner)
            {
                return Expr::pow(
                    inner.as_ref().clone(),
                    Expr::mul(vec![inner_exp.as_ref().clone(), exp.as_ref().clone()]),
                );
            }
            Expr::pow(flatten_exp_powers(base), flatten_exp_powers(exp))
        }
        Expr::Mul(items) => flatten_exp_mul(items),
        Expr::Add(items) => Expr::add(items.iter().map(flatten_exp_powers).collect()),
        other => other.clone(),
    }
}

fn flatten_exp_mul(items: &[Expr]) -> Expr {
    let mut by_base: std::collections::BTreeMap<Expr, Vec<Expr>> =
        std::collections::BTreeMap::new();
    let mut rest = Vec::new();
    for item in items {
        let item = flatten_exp_powers(item);
        if matches!(&item, Expr::Const(MathConst::E)) {
            by_base.entry(item).or_default().push(Expr::int(1));
        } else if let Expr::Pow(base, power) = &item
            && is_pos_const_exp_base(base)
        {
            by_base
                .entry(base.as_ref().clone())
                .or_default()
                .push(power.as_ref().clone());
        } else {
            rest.push(item);
        }
    }
    for (base, mut exps) in by_base {
        if exps.len() >= 2 {
            rest.push(Expr::pow(base, Expr::add(exps)));
        } else if let Some(p) = exps.pop() {
            rest.push(Expr::pow(base, p));
        }
    }
    match rest.len() {
        0 => Expr::int(1),
        1 => rest.remove(0),
        _ => Expr::mul(rest),
    }
}

/// Rewrites reciprocal trig/hyperbolic atoms (`cos(u)^(-1) -> sec(u)`, etc.).
pub(crate) fn reciprocal_trig_func(expr: &Expr) -> Option<Expr> {
    let Expr::Func(kind, args) = expr else {
        return None;
    };
    let mapped = match kind {
        FuncKind::Cos => FuncKind::Sec,
        FuncKind::Sin => FuncKind::Csc,
        FuncKind::Tan => FuncKind::Cot,
        FuncKind::Cot => FuncKind::Tan,
        FuncKind::Cosh => FuncKind::Sech,
        FuncKind::Sinh => FuncKind::Csch,
        FuncKind::Tanh => FuncKind::Coth,
        FuncKind::Coth => FuncKind::Tanh,
        _ => return None,
    };
    Some(Expr::func(mapped, args.clone()))
}

/// Rewrites a product of positive-constant-base exponentials `b_1^(a_1*x+c_1) * ...`
/// into a single scaled exponential `K * B^x` for a visible rewrite step.
pub(crate) fn exp_product_rewrite(expr: &Expr, var: &SymbolId) -> Option<Expr> {
    let Expr::Mul(items) = expr else {
        return None;
    };
    let (mut consts, mut vars) = (Vec::new(), Vec::new());
    for item in items {
        if item.free_symbols().contains(var) {
            vars.push(item.clone());
        } else {
            consts.push(item.clone());
        }
    }
    let (mut c_facs, base) = combined_exp_parts(&vars, var)?;
    consts.append(&mut c_facs);
    consts.push(Expr::pow(base, Expr::Symbol(var.clone())));
    canon(&Expr::mul(consts)).ok()
}

fn combined_exp_parts(factors: &[Expr], var: &SymbolId) -> Option<(Vec<Expr>, Expr)> {
    if factors.len() < 2 {
        return None;
    }
    let (mut const_factors, mut base_factors) = (Vec::new(), Vec::new());
    for factor in factors {
        let Expr::Pow(base, exp) = factor else {
            return None;
        };
        if !is_pos_const_exp_base(base) {
            return None;
        }
        let (slope, intercept) = super::integrate::linear_slope(exp, var)?;
        if !intercept.is_zero() {
            const_factors.push(Expr::pow(
                base.as_ref().clone(),
                crate::canon::eval::rat_to_expr(&intercept),
            ));
        }
        let scaled = if slope.is_one() {
            base.as_ref().clone()
        } else {
            Expr::pow(
                base.as_ref().clone(),
                crate::canon::eval::rat_to_expr(&slope),
            )
        };
        base_factors.push(scaled);
    }
    let combined_base = canon(&Expr::mul(base_factors)).ok()?;
    (combined_base != Expr::int(1)).then_some((const_factors, combined_base))
}

/// Combines products of positive-constant-base exponentials `b_1^(a_1*x + c_1) * ...`
/// into a single exponential `(prod b_i^a_i)^x` scaled by constant factors.
pub(crate) fn combine_exp_product(
    factors: &[Expr],
    var: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    let Some((mut const_factors, combined_base)) = combined_exp_parts(factors, var) else {
        return Ok(None);
    };
    let exp_term = Expr::pow(combined_base.clone(), Expr::Symbol(var.clone()));
    let prim = Expr::mul(vec![
        exp_term,
        Expr::pow(Expr::ln(combined_base), Expr::int(-1)),
    ]);
    const_factors.push(prim);
    Ok(Some(canon(&Expr::mul(const_factors))?))
}

fn rewrite_sqrt_power(expr: &Expr) -> Expr {
    if let Expr::Pow(base, exp) = expr
        && let Expr::Func(FuncKind::Sqrt, args) = base.as_ref()
        && args.len() == 1
        && matches!(exp.as_ref(), Expr::Int(v) if v.to_i64() == Some(-1))
    {
        return Expr::pow(args[0].clone(), Expr::rat(-1, 2));
    }
    expr.clone()
}

fn multiply_term_lists(a: &[Expr], b: &[Expr]) -> Result<Option<Vec<Expr>>, Unsupported> {
    if a.len().saturating_mul(b.len()) > MAX_EXPAND_TERMS {
        return Ok(None);
    }
    let mut out = Vec::with_capacity(a.len() * b.len());
    for left in a {
        for right in b {
            let product = if *left == Expr::int(1) {
                right.clone()
            } else if *right == Expr::int(1) {
                left.clone()
            } else {
                Expr::mul(vec![left.clone(), right.clone()])
            };
            out.push(merge_powers(&canon(&product)?)?);
        }
    }
    Ok(Some(out))
}
