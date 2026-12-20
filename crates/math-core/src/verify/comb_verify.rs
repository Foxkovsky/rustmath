//! Independent combinatorics verifier using exact `Int` helpers only.

#![forbid(unsafe_code)]

use crate::ast::{
    Confidence, Expr, FuncKind, MAX_BINOMIAL_EXP, MAX_FACTORIAL_N, Step, SymbolId, VerifyFailure,
};
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::eval;
use super::obligations::VerificationContext;

const BUDGET_REASON: &str = "combinatorics_budget";

/// Verifies a factorial/binomial/permutation or binomial-expansion step.
pub(super) fn check_combinatorics(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Result<Confidence, VerifyFailure> {
    if matches!((&step.before, &step.after), (Expr::Rel(..), Expr::Rel(..))) {
        return super::comb_eq_verify::check_comb_eq(ctx, step);
    }
    if binomial_shape(&step.before).is_some() {
        if let Some(failure) = check_power_expansion(&step.before, &step.after)? {
            return Err(failure);
        }
        return Ok(Confidence::Proved);
    }
    if binomial_shape(&step.after).is_some() {
        if let Some(failure) = check_power_expansion(&step.after, &step.before)? {
            return Err(failure);
        }
        return Ok(Confidence::Proved);
    }
    if !step.before.free_symbols().is_empty() || !step.after.free_symbols().is_empty() {
        return check_symbolic_factorial(&step.before, &step.after);
    }
    let before = exact_value(&step.before)?;
    let after = exact_value(&step.after)?;
    match (before, after) {
        (Some(left), Some(right)) if left == right => Ok(Confidence::Proved),
        (Some(_), Some(_)) => Err(VerifyFailure::CombinatoricsMismatch),
        _ => Err(VerifyFailure::CombinatoricsMismatch),
    }
}

fn check_power_expansion(
    before: &Expr,
    after: &Expr,
) -> Result<Option<VerifyFailure>, VerifyFailure> {
    let Some((base, exponent)) = binomial_shape(before) else {
        return Ok(None);
    };
    if exponent > MAX_BINOMIAL_EXP {
        return Err(VerifyFailure::BudgetExceeded(BUDGET_REASON));
    }
    let expansion = expand(base, exponent)?;
    if eval::eval_diff_is_zero(&expansion, after) {
        Ok(None)
    } else {
        Err(VerifyFailure::CombinatoricsMismatch)
    }
}

fn binomial_shape(expr: &Expr) -> Option<(&[Expr], u32)> {
    let Expr::Pow(base, exponent) = expr else {
        return None;
    };
    let Expr::Add(terms) = base.as_ref() else {
        return None;
    };
    if terms.len() != 2 {
        return None;
    }
    let power = int_u32(exponent)?;
    Some((terms.as_slice(), power))
}

fn expand(base: &[Expr], exponent: u32) -> Result<Expr, VerifyFailure> {
    let mut result = Vec::new();
    for k in 0..=exponent {
        let coefficient =
            Int::choose(exponent, k).map_err(|_| VerifyFailure::BudgetExceeded(BUDGET_REASON))?;
        let left = power(&base[0], exponent - k);
        let right = power(&base[1], k);
        let mut factors = vec![Expr::Int(coefficient)];
        if let Some(left) = left {
            factors.push(left);
        }
        if let Some(right) = right {
            factors.push(right);
        }
        result.push(Expr::mul(factors));
    }
    Ok(Expr::add(result))
}

fn power(base: &Expr, exponent: u32) -> Option<Expr> {
    match exponent {
        0 => None,
        1 => Some(base.clone()),
        _ => Some(Expr::pow(
            base.clone(),
            Expr::Int(Int::from_u64(u64::from(exponent))),
        )),
    }
}

fn exact_value(expr: &Expr) -> Result<Option<Rat>, VerifyFailure> {
    let mut depth = 0usize;
    exact_value_depth(expr, &mut depth)
}

fn exact_value_depth(expr: &Expr, depth: &mut usize) -> Result<Option<Rat>, VerifyFailure> {
    if *depth > 64 {
        return Ok(None);
    }
    *depth += 1;
    let value = match expr {
        Expr::Int(value) => Ok(Some(Rat::from_int(value.clone()))),
        Expr::Rat(value) => Ok(Some(value.clone())),
        Expr::Add(items) => fold_sum(items, depth),
        Expr::Mul(items) => fold_product(items, depth),
        Expr::Pow(base, exponent) => fold_power(base, exponent, depth),
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            match exact_value_depth(&args[0], depth)? {
                Some(v) => v
                    .checked_exact_sqrt()
                    .map_err(|_| VerifyFailure::BudgetExceeded(BUDGET_REASON)),
                None => Ok(None),
            }
        }
        Expr::Func(kind, args) => Ok(fold_func(*kind, args)?.map(Rat::from_int)),
        _ => Ok(None),
    };
    *depth -= 1;
    value
}

fn fold_sum(items: &[Expr], depth: &mut usize) -> Result<Option<Rat>, VerifyFailure> {
    let mut total = Rat::zero();
    for item in items {
        let Some(value) = exact_value_depth(item, depth)? else {
            return Ok(None);
        };
        total = total
            .checked_add(&value)
            .map_err(|_| VerifyFailure::BudgetExceeded(BUDGET_REASON))?;
    }
    Ok(Some(total))
}

fn fold_product(items: &[Expr], depth: &mut usize) -> Result<Option<Rat>, VerifyFailure> {
    let mut total = Rat::one();
    for item in items {
        let Some(value) = exact_value_depth(item, depth)? else {
            return Ok(None);
        };
        total = total
            .checked_mul(&value)
            .map_err(|_| VerifyFailure::BudgetExceeded(BUDGET_REASON))?;
    }
    Ok(Some(total))
}

fn fold_power(
    base: &Expr,
    exponent: &Expr,
    depth: &mut usize,
) -> Result<Option<Rat>, VerifyFailure> {
    let Some(power) = int_i32(exponent) else {
        return Ok(None);
    };
    let Some(value) = exact_value_depth(base, depth)? else {
        return Ok(None);
    };
    if value.is_zero() && power <= 0 {
        return Ok(None);
    }
    value
        .checked_pow(power)
        .map(Some)
        .map_err(|_| VerifyFailure::BudgetExceeded(BUDGET_REASON))
}

fn int_i32(expr: &Expr) -> Option<i32> {
    match expr {
        Expr::Int(value) => i32::try_from(value.to_i64()?).ok(),
        Expr::Rat(value) if value.is_integer() => i32::try_from(value.numer().to_i64()?).ok(),
        _ => None,
    }
}

fn fold_func(kind: FuncKind, args: &[Expr]) -> Result<Option<Int>, VerifyFailure> {
    match kind {
        FuncKind::Factorial if args.len() == 1 => {
            let Some(n) = int_u32(&args[0]) else {
                return Ok(None);
            };
            if u64::from(n) > MAX_FACTORIAL_N {
                return Err(VerifyFailure::BudgetExceeded(BUDGET_REASON));
            }
            Int::factorial(n)
                .map(Some)
                .map_err(|_| VerifyFailure::BudgetExceeded(BUDGET_REASON))
        }
        FuncKind::Choose | FuncKind::Perm if args.len() == 2 => {
            let (Some(n), Some(k)) = (int_u32(&args[0]), int_u32(&args[1])) else {
                return Ok(None);
            };
            if u64::from(n) > MAX_FACTORIAL_N {
                return Err(VerifyFailure::BudgetExceeded(BUDGET_REASON));
            }
            let value = if kind == FuncKind::Choose {
                Int::choose(n, k)
            } else {
                Int::perm(n, k)
            };
            value
                .map(Some)
                .map_err(|_| VerifyFailure::BudgetExceeded(BUDGET_REASON))
        }
        _ => Ok(None),
    }
}

fn int_u32(expr: &Expr) -> Option<u32> {
    match expr {
        Expr::Int(value) => u32::try_from(value.to_i64()?).ok(),
        Expr::Rat(value) if value.is_integer() => u32::try_from(value.numer().to_i64()?).ok(),
        _ => None,
    }
}

/// Independently proves a symbolic shifted-factorial identity by rewriting every
/// `(v + k)!` as `F * prod_{j = k_min + 1}^{k} (v + j)` for a fresh symbol `F`
/// and checking exact rational-function equality over `Q(v, F)`.
fn check_symbolic_factorial(before: &Expr, after: &Expr) -> Result<Confidence, VerifyFailure> {
    let mut syms = before.free_symbols();
    syms.extend(after.free_symbols());
    if syms.len() != 1 {
        return Err(VerifyFailure::CombinatoricsMismatch);
    }
    let Some(var) = syms.into_iter().next() else {
        return Err(VerifyFailure::CombinatoricsMismatch);
    };
    let mut shifts = Vec::new();
    if !collect_verify_shifts(before, &var, 0, &mut shifts)
        || !collect_verify_shifts(after, &var, 0, &mut shifts)
        || shifts.is_empty()
    {
        return Err(VerifyFailure::CombinatoricsMismatch);
    }
    let Some(&k_min) = shifts.iter().min() else {
        return Err(VerifyFailure::CombinatoricsMismatch);
    };
    let Some(&k_max) = shifts.iter().max() else {
        return Err(VerifyFailure::CombinatoricsMismatch);
    };
    if k_max - k_min > 12 {
        return Err(VerifyFailure::BudgetExceeded(BUDGET_REASON));
    }
    let base_sym = SymbolId::new(format!("__fact_base_{}", var.as_str()));
    let lhs = expand_verify_fact(before, &var, k_min, &base_sym);
    let rhs = expand_verify_fact(after, &var, k_min, &base_sym);
    if eval::eval_diff_is_zero(&lhs, &rhs) {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::CombinatoricsMismatch)
    }
}

fn collect_verify_shifts(expr: &Expr, var: &SymbolId, depth: usize, out: &mut Vec<i64>) -> bool {
    if depth > 48 {
        return false;
    }
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Symbol(_) => true,
        Expr::Add(xs) | Expr::Mul(xs) => xs
            .iter()
            .all(|x| collect_verify_shifts(x, var, depth + 1, out)),
        Expr::Pow(b, e) => int_i32(e).is_some() && collect_verify_shifts(b, var, depth + 1, out),
        Expr::Func(FuncKind::Factorial, args) if args.len() == 1 => {
            if let Some(k) = verify_affine_shift(&args[0], var) {
                out.push(k);
                true
            } else {
                false
            }
        }
        _ => false,
    }
}

fn verify_affine_shift(expr: &Expr, var: &SymbolId) -> Option<i64> {
    let poly = UniPoly::from_expr(expr, var).ok()??;
    if poly.degree() != Some(1) || !poly.coeff(1).is_one() {
        return None;
    }
    let c0 = poly.coeff(0);
    if !c0.is_integer() {
        return None;
    }
    let k = c0.numer().to_i64()?;
    (-32..=32).contains(&k).then_some(k)
}

fn expand_verify_fact(expr: &Expr, var: &SymbolId, k_min: i64, base_sym: &SymbolId) -> Expr {
    match expr {
        Expr::Add(xs) => Expr::add(
            xs.iter()
                .map(|x| expand_verify_fact(x, var, k_min, base_sym))
                .collect(),
        ),
        Expr::Mul(xs) => Expr::mul(
            xs.iter()
                .map(|x| expand_verify_fact(x, var, k_min, base_sym))
                .collect(),
        ),
        Expr::Pow(b, e) => Expr::pow(expand_verify_fact(b, var, k_min, base_sym), (**e).clone()),
        Expr::Func(FuncKind::Factorial, args) if args.len() == 1 => {
            let Some(k) = verify_affine_shift(&args[0], var) else {
                return expr.clone();
            };
            let mut factors = vec![Expr::Symbol(base_sym.clone())];
            for j in (k_min + 1)..=k {
                let v = Expr::Symbol(var.clone());
                factors.push(if j == 0 {
                    v
                } else {
                    Expr::add(vec![v, Expr::int(j)])
                });
            }
            Expr::mul(factors)
        }
        _ => expr.clone(),
    }
}
