//! Independent checks for common-base exponential products.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::domain_filter::rel_parts;
use super::exp_subst_common::{factor_rational, flatten_signed, poly_ratio, prime_terms};
use super::{exact_eval, rational_eval};
use crate::poly::unipoly::UniPoly;

/// Verifies a common-base reduction or an exponential substitution.
pub(crate) fn check_exp_same_base(
    left: &Expr,
    right: &Expr,
    after: &Expr,
) -> Option<VerifyFailure> {
    let Some((RelOp::Eq, after_l, after_r)) = rel_parts(after) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let mut syms = left.free_symbols();
    syms.extend(right.free_symbols());
    let Some(var) = (syms.len() == 1).then(|| syms.into_iter().next()).flatten() else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    if let Some((num, den)) = exponent_fraction(left, right, &var) {
        let diff_expr = if den.degree().is_none_or(|d| d == 0) {
            num.to_expr(&var)
        } else {
            Expr::mul(vec![
                num.to_expr(&var),
                Expr::pow(den.to_expr(&var), Expr::int(-1)),
            ])
        };
        if rational_eval::numerators_equal((&diff_expr, &Expr::int(0)), (after_l, after_r)) {
            return None;
        }
    }
    super::exp_subst_verify::check_exp_subst_step(left, right, after_l, after_r, &var)
}

/// For positive rational bases and real exponents, equality holds
/// exactly at zeros of the reference exponent on the original domain.
/// If it is nonzero, clearing the rational proportionality constants
/// leaves a nonzero valuation at its prime.
pub(super) fn exponent_fraction(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<(UniPoly, UniPoly)> {
    let pair = signed_products(left, right);
    let (a, b) = pair.as_ref().map_or((left, right), |(a, b)| (a, b));
    let mut reference: Option<(UniPoly, UniPoly)> = None;
    for terms in prime_terms(a, b, |_| true)?.into_values() {
        let (n, d) = rational_eval::univariate_fraction(&Expr::add(terms), &Expr::int(0), var)?;
        if d.is_zero() {
            return None;
        }
        if n.is_zero() {
            continue;
        }
        if let Some((n0, d0)) = &reference {
            poly_ratio(&n.checked_mul(d0).ok()?, &d.checked_mul(n0).ok()?)?;
        } else {
            reference = Some((n, d));
        }
    }
    reference
}

/// Proves substituted constant exponential product equality `left == right` (or `A - B == 0`)
/// by comparing exact prime-exponent maps `BTreeMap<i64, QuadSurd>`.
pub(crate) fn substituted_exp_zero(left: &Expr, right: &Expr) -> bool {
    if prime_product_equal(left, right) {
        return true;
    }
    if let Some((a, b)) = signed_products(left, right)
        && prime_product_equal(&a, &b)
    {
        return true;
    }
    false
}

fn prime_product_equal(left: &Expr, right: &Expr) -> bool {
    let one = QuadSurd::from_rat(&Rat::one());
    let (mut ml, mut mr) = (BTreeMap::new(), BTreeMap::new());
    if !const_prime_exponents(left, &one, &mut ml) || !const_prime_exponents(right, &one, &mut mr) {
        return false;
    }
    ml.retain(|_, v| !v.is_zero());
    mr.retain(|_, v| !v.is_zero());
    ml == mr
}

fn const_prime_exponents(expr: &Expr, scale: &QuadSurd, out: &mut BTreeMap<i64, QuadSurd>) -> bool {
    if let Some(r) = exact_eval::constant_rational(expr) {
        return r.is_positive() && add_const_primes(&r, scale, out);
    }
    match expr {
        Expr::Mul(items) => items.iter().all(|i| const_prime_exponents(i, scale, out)),
        Expr::Pow(base, exp) => {
            let Some(e) = exact_eval::constant_expr_value(exp) else {
                return false;
            };
            let Ok(next) = scale.checked_mul(&e) else {
                return false;
            };
            const_prime_exponents(base, &next, out)
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let Ok(half) = Rat::new(Int::from_i64(1), Int::from_i64(2)) else {
                return false;
            };
            let Ok(next) = scale.checked_mul(&QuadSurd::from_rat(&half)) else {
                return false;
            };
            const_prime_exponents(&args[0], &next, out)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let Some(n) = exact_eval::constant_rational(&args[0])
                .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
                .filter(|&n| (2..=12).contains(&n))
            else {
                return false;
            };
            let Ok(inv) = Rat::new(Int::from_i64(1), Int::from_i64(n)) else {
                return false;
            };
            let Ok(next) = scale.checked_mul(&QuadSurd::from_rat(&inv)) else {
                return false;
            };
            const_prime_exponents(&args[1], &next, out)
        }
        _ => false,
    }
}

fn add_const_primes(r: &Rat, scale: &QuadSurd, out: &mut BTreeMap<i64, QuadSurd>) -> bool {
    let Some(factors) = factor_rational(r) else {
        return false;
    };
    for (p, e) in factors {
        let Ok(delta) = scale.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(e))) else {
            return false;
        };
        let cur = out
            .entry(p)
            .or_insert_with(|| QuadSurd::from_rat(&Rat::zero()));
        let Ok(next) = cur.checked_add(&delta) else {
            return false;
        };
        *cur = next;
    }
    true
}

// Accumulate the raw terms without the solver's canonicalizer. Every
// product must remain present, including products with a restricted domain.
fn signed_products(left: &Expr, right: &Expr) -> Option<(Expr, Expr)> {
    if !matches!(left, Expr::Add(_)) && !matches!(right, Expr::Add(_)) {
        return None;
    }
    let mut terms = Vec::new();
    flatten_signed(left, 1, &mut terms);
    flatten_signed(right, -1, &mut terms);
    let mut grouped = BTreeMap::new();
    for (sign, term) in terms {
        if matches!(term, Expr::Int(n) if n.is_zero())
            || matches!(term, Expr::Rat(r) if r.is_zero())
        {
            continue;
        }
        let mut factors = Vec::new();
        let k = coefficient(term, &mut factors)?;
        if k.is_zero() {
            return None;
        }
        factors.sort();
        let c = grouped.entry(factors).or_insert_with(Rat::zero);
        *c = if sign < 0 {
            c.checked_sub(&k)
        } else {
            c.checked_add(&k)
        }
        .ok()?;
        if grouped.len() > 2 {
            return None;
        }
    }
    let (mut positive, mut negative) = (None, None);
    for (factors, k) in grouped {
        if k.is_zero() {
            return None;
        }
        let (slot, magnitude) = if k.is_positive() {
            (&mut positive, k)
        } else {
            (&mut negative, k.neg_val())
        };
        let mut product = vec![Expr::Rat(magnitude)];
        product.extend(factors.into_iter().cloned());
        *slot = Some(Expr::mul(product));
    }
    Some((positive?, negative?))
}

fn coefficient<'a>(term: &'a Expr, factors: &mut Vec<&'a Expr>) -> Option<Rat> {
    match term {
        Expr::Int(i) => Some(Rat::from_int(i.clone())),
        Expr::Rat(r) => Some(r.clone()),
        Expr::Mul(items) => items.iter().try_fold(Rat::one(), |c, x| {
            c.checked_mul(&coefficient(x, factors)?).ok()
        }),
        _ => {
            factors.push(term);
            Some(Rat::one())
        }
    }
}
