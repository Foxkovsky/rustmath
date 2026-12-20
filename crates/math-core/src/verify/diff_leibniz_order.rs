//! Independent TCB higher-order derivative verifier for Leibniz products and linear partial fractions.
//!
//! Zero `canon::eval` imports: independently decomposes `body` and verifies
//! exact high-order pole sums without expanding `(a*x + b)^n` binomials.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, MAX_DERIV_ORDER, MathConst, SymbolId, Unsupported};
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::eval;
use super::exact_eval::constant_rational;
use super::numeric_eval::rat_expr;
use super::rational_eval;

const MAX_LEIBNIZ_ORDER: u8 = 100;
const MAX_POLY_DEG: usize = 4;
const MAX_LINEAR_POLES: usize = 3;

#[derive(Clone, Copy)]
enum BasisKind {
    Exp,
    Sin,
    Cos,
    Sinh,
    Cosh,
}

/// Independently computes the exact `order`-th derivative for supported closed-form families.
pub(super) fn closed_form_nth_deriv(
    expr: &Expr,
    var: &SymbolId,
    order: u8,
) -> Result<Expr, Unsupported> {
    if order <= MAX_DERIV_ORDER || order > MAX_LEIBNIZ_ORDER {
        return Err(Unsupported::OutOfScope("deriv_order_budget"));
    }
    if let Some(res) = leibniz_poly_basis(expr, var, order)? {
        return Ok(res);
    }
    if let Some(res) = partial_fraction_nth_deriv(expr, var, order)? {
        return Ok(res);
    }
    Err(Unsupported::OutOfScope("deriv_order_budget"))
}

/// Exact structural equivalence for sums of negative integer powers of linear polynomials
/// `sum c_i * (a_i * x + b_i)^(-k_i)` without expanding high-degree binomials.
pub(crate) fn equivalent_linear_pole_sum(left: &Expr, right: &Expr, var: &SymbolId) -> bool {
    let (Some(l_map), Some(r_map)) = (
        collect_linear_pole_map(left, var),
        collect_linear_pole_map(right, var),
    ) else {
        return false;
    };
    l_map == r_map
}

fn leibniz_poly_basis(expr: &Expr, var: &SymbolId, order: u8) -> Result<Option<Expr>, Unsupported> {
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let mut basis_hit: Option<(BasisKind, Rat, Rat)> = None;
    let mut poly_factors = Vec::new();
    for f in factors {
        if basis_hit.is_none()
            && let Some(hit) = match_basis_factor(f, var)
        {
            basis_hit = Some(hit);
        } else {
            poly_factors.push(f.clone());
        }
    }
    let Some((basis, a, b)) = basis_hit else {
        return Ok(None);
    };
    let poly_expr = match poly_factors.len() {
        0 => Expr::int(1),
        1 => poly_factors.remove(0),
        _ => Expr::mul(poly_factors),
    };
    let Some(poly) = UniPoly::from_expr(&poly_expr, var)? else {
        return Ok(None);
    };
    let deg = poly.degree().unwrap_or(0);
    if deg > MAX_POLY_DEG {
        return Ok(None);
    }
    let arg = linear_expr(&a, &b, var);
    let mut deriv_p = poly;
    let mut terms = Vec::new();
    for k in 0..=deg.min(usize::from(order)) {
        if !deriv_p.is_zero() {
            let binom = binomial_int(u64::from(order), k as u64)?;
            let g_expr = basis_nth_deriv(basis, &a, &arg, u32::from(order) - (k as u32))?;
            terms.push(Expr::mul(vec![
                Expr::Int(binom),
                deriv_p.to_expr(var),
                g_expr,
            ]));
        }
        deriv_p = deriv_p.derivative()?;
    }
    Ok(Some(sum_vec(terms)))
}

fn partial_fraction_nth_deriv(
    expr: &Expr,
    var: &SymbolId,
    order: u8,
) -> Result<Option<Expr>, Unsupported> {
    let Some((split, resid_rows)) = extract_linear_residues(expr, var)? else {
        return Ok(None);
    };
    // Independently certify the partial-fraction decomposition before differentiating termwise.
    if !eval::eval_diff_is_zero(expr, &split) {
        return Ok(None);
    }
    let fact_n = factorial_int(u64::from(order))?;
    let sign_n = if order.is_multiple_of(2) {
        Int::one()
    } else {
        Int::from_i64(-1)
    };
    let mut deriv_terms = Vec::with_capacity(resid_rows.len());
    for (c, a, lin) in resid_rows {
        let a_pow = a
            .checked_pow(i32::from(order))
            .map_err(|_| Unsupported::OutOfScope("deriv_order_budget"))?;
        let coeff = c
            .checked_mul(&Rat::from_int(sign_n.clone()))
            .and_then(|v| v.checked_mul(&Rat::from_int(fact_n.clone())))
            .and_then(|v| v.checked_mul(&a_pow))
            .map_err(|_| Unsupported::OutOfScope("deriv_order_budget"))?;
        deriv_terms.push(Expr::mul(vec![
            rat_expr(&coeff),
            Expr::pow(lin, Expr::int(-(i64::from(order) + 1))),
        ]));
    }
    Ok(Some(sum_vec(deriv_terms)))
}

type LinearResidues = (Expr, Vec<(Rat, Rat, Expr)>);

fn extract_linear_residues(
    expr: &Expr,
    var: &SymbolId,
) -> Result<Option<LinearResidues>, Unsupported> {
    let Some((numer, denom)) = rational_eval::univariate_fraction(expr, &Expr::int(0), var) else {
        return Ok(None);
    };
    let Some(deg_d) = denom.degree() else {
        return Ok(None);
    };
    if deg_d == 0 || deg_d > MAX_LINEAR_POLES || numer.degree().is_some_and(|dn| dn >= deg_d) {
        return Ok(None);
    }
    let Some(roots) = split_distinct_linear_roots(&denom)? else {
        return Ok(None);
    };
    let d_prime = denom.derivative()?;
    let mut split_terms = Vec::new();
    let mut resid_rows = Vec::new();
    for root in roots {
        let a = Rat::from_int(root.denom());
        let b = Rat::from_int(root.numer().neg_val());
        if a.numer().abs() > Int::from_i64(10) {
            return Ok(None);
        }
        let n_val = numer.eval_rat(&root)?;
        let dp_val = d_prime.eval_rat(&root)?;
        if dp_val.is_zero() {
            return Ok(None);
        }
        let c = a
            .checked_mul(&n_val)
            .and_then(|v| v.checked_div(&dp_val))
            .map_err(|_| Unsupported::OutOfScope("deriv_order_budget"))?;
        if !c.is_zero() {
            let lin = linear_expr(&a, &b, var);
            split_terms.push(Expr::mul(vec![
                rat_expr(&c),
                Expr::pow(lin.clone(), Expr::int(-1)),
            ]));
            resid_rows.push((c, a, lin));
        }
    }
    Ok((!resid_rows.is_empty()).then(|| (sum_vec(split_terms), resid_rows)))
}

/// Factors a low-degree polynomial into distinct rational roots via the Rational Root Theorem.
fn split_distinct_linear_roots(poly: &UniPoly) -> Result<Option<Vec<Rat>>, Unsupported> {
    let mut rem = poly.clone();
    let mut roots = Vec::new();
    while let Some(deg) = rem.degree() {
        if deg == 0 {
            break;
        }
        let Some(root) = find_one_rational_root(&rem)? else {
            return Ok(None);
        };
        let lin = UniPoly::from_coeffs(vec![root.neg_val(), Rat::one()])?;
        let (q, r) = rem.checked_div_rem(&lin)?;
        if !r.is_zero() || roots.contains(&root) {
            return Ok(None);
        }
        roots.push(root);
        rem = q;
    }
    Ok(Some(roots))
}

fn find_one_rational_root(poly: &UniPoly) -> Result<Option<Rat>, Unsupported> {
    if poly.degree() == Some(1) {
        return Ok(poly.coeff(0).neg_val().checked_div(&poly.coeff(1)).ok());
    }
    if poly.coeff(0).is_zero() {
        return Ok(Some(Rat::zero()));
    }
    let (_, ints) = poly.primitive_int_coeffs()?;
    let (Some(c0), Some(cd)) = (ints.first(), ints.last()) else {
        return Ok(None);
    };
    let (Some(p_abs), Some(q_abs)) = (c0.abs().to_i64(), cd.abs().to_i64()) else {
        return Ok(None);
    };
    if p_abs > 10_000 || q_abs > 10_000 {
        return Ok(None);
    }
    for p in divisors(p_abs) {
        for q in divisors(q_abs) {
            for sign in [1i64, -1i64] {
                let Ok(cand) = Rat::new(Int::from_i64(sign * p), Int::from_i64(q)) else {
                    continue;
                };
                if poly.eval_rat(&cand)?.is_zero() {
                    return Ok(Some(cand));
                }
            }
        }
    }
    Ok(None)
}

fn divisors(n: i64) -> Vec<i64> {
    let mut out = Vec::new();
    let mut d = 1i64;
    while d * d <= n {
        if n % d == 0 {
            out.push(d);
            if d * d != n {
                out.push(n / d);
            }
        }
        d += 1;
    }
    out
}

fn collect_linear_pole_map(expr: &Expr, var: &SymbolId) -> Option<BTreeMap<(Rat, i64), Rat>> {
    let mut map = BTreeMap::new();
    accumulate_pole_terms(expr, &Rat::one(), var, &mut map, 0)?;
    map.retain(|_, coeff| !coeff.is_zero());
    (!map.is_empty()).then_some(map)
}

fn accumulate_pole_terms(
    expr: &Expr,
    scale: &Rat,
    var: &SymbolId,
    map: &mut BTreeMap<(Rat, i64), Rat>,
    depth: usize,
) -> Option<()> {
    if depth > 24 {
        return None;
    }
    match expr {
        Expr::Add(items) => {
            for item in items {
                accumulate_pole_terms(item, scale, var, map, depth + 1)?;
            }
            Some(())
        }
        Expr::Mul(items) => {
            let mut coeff = scale.clone();
            let mut pole: Option<(Rat, i64)> = None;
            let mut sum_factor: Option<&Expr> = None;
            for item in items {
                if let Some(r) = constant_rational(item) {
                    coeff = coeff.checked_mul(&r).ok()?;
                } else if pole.is_none()
                    && let Some((c_extra, root, exp)) = parse_linear_neg_pow(item, var)
                {
                    coeff = coeff.checked_mul(&c_extra).ok()?;
                    pole = Some((root, exp));
                } else if sum_factor.is_none() && matches!(item, Expr::Add(_)) {
                    sum_factor = Some(item);
                } else {
                    return None;
                }
            }
            if let Some(add_expr) = sum_factor {
                if pole.is_some() {
                    return None;
                }
                return accumulate_pole_terms(add_expr, &coeff, var, map, depth + 1);
            }
            let key = pole?;
            let slot = map.entry(key).or_insert_with(Rat::zero);
            *slot = slot.checked_add(&coeff).ok()?;
            Some(())
        }
        Expr::Pow(_, _) => {
            let (c_extra, root, exp) = parse_linear_neg_pow(expr, var)?;
            let coeff = scale.checked_mul(&c_extra).ok()?;
            let slot = map.entry((root, exp)).or_insert_with(Rat::zero);
            *slot = slot.checked_add(&coeff).ok()?;
            Some(())
        }
        _ => None,
    }
}

/// Parses `(a*x + b)^(-k)` (`k >= 1`) as `(a^(-k), -b/a, k)` so equivalent linear bases match.
fn parse_linear_neg_pow(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat, i64)> {
    let Expr::Pow(base, exp) = expr else {
        return None;
    };
    let k_rat = constant_rational(exp)?;
    if !k_rat.is_integer() || !k_rat.is_negative() {
        return None;
    }
    let k = k_rat.numer().neg_val().to_i64()?;
    if !(1..=105).contains(&k) {
        return None;
    }
    let lin = UniPoly::from_expr(base, var).ok()??;
    if lin.degree() != Some(1) {
        return None;
    }
    let a = lin.coeff(1);
    let b = lin.coeff(0);
    let root = b.neg_val().checked_div(&a).ok()?;
    let a_inv_k = a
        .checked_recip()
        .ok()?
        .checked_pow(i32::try_from(k).ok()?)
        .ok()?;
    Some((a_inv_k, root, k))
}

fn flatten_mul<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::Mul(items) = expr {
        for item in items {
            flatten_mul(item, out);
        }
    } else {
        out.push(expr);
    }
}

fn match_basis_factor(expr: &Expr, var: &SymbolId) -> Option<(BasisKind, Rat, Rat)> {
    let (kind, arg) = match expr {
        Expr::Pow(base, exp) if matches!(base.as_ref(), Expr::Const(MathConst::E)) => {
            (BasisKind::Exp, exp.as_ref())
        }
        Expr::Func(FuncKind::Sin, args) if args.len() == 1 => (BasisKind::Sin, &args[0]),
        Expr::Func(FuncKind::Cos, args) if args.len() == 1 => (BasisKind::Cos, &args[0]),
        Expr::Func(FuncKind::Sinh, args) if args.len() == 1 => (BasisKind::Sinh, &args[0]),
        Expr::Func(FuncKind::Cosh, args) if args.len() == 1 => (BasisKind::Cosh, &args[0]),
        _ => return None,
    };
    let lin = UniPoly::from_expr(arg, var).ok()??;
    if lin.degree() != Some(1) {
        return None;
    }
    let a = lin.coeff(1);
    let b = lin.coeff(0);
    if a.is_zero() || a.numer().abs() > Int::from_i64(10) || a.denom() > Int::from_i64(10) {
        return None;
    }
    Some((kind, a, b))
}

fn basis_nth_deriv(basis: BasisKind, a: &Rat, arg: &Expr, n: u32) -> Result<Expr, Unsupported> {
    let a_pow = a
        .checked_pow(i32::try_from(n).map_err(|_| Unsupported::OutOfScope("deriv_order_budget"))?)
        .map_err(|_| Unsupported::OutOfScope("deriv_order_budget"))?;
    let (sign, core) = match basis {
        BasisKind::Exp => (1i64, Expr::pow(Expr::constant(MathConst::E), arg.clone())),
        BasisKind::Sin => match n % 4 {
            0 => (1, Expr::func(FuncKind::Sin, vec![arg.clone()])),
            1 => (1, Expr::func(FuncKind::Cos, vec![arg.clone()])),
            2 => (-1, Expr::func(FuncKind::Sin, vec![arg.clone()])),
            _ => (-1, Expr::func(FuncKind::Cos, vec![arg.clone()])),
        },
        BasisKind::Cos => match n % 4 {
            0 => (1, Expr::func(FuncKind::Cos, vec![arg.clone()])),
            1 => (-1, Expr::func(FuncKind::Sin, vec![arg.clone()])),
            2 => (-1, Expr::func(FuncKind::Cos, vec![arg.clone()])),
            _ => (1, Expr::func(FuncKind::Sin, vec![arg.clone()])),
        },
        BasisKind::Sinh => (
            1,
            Expr::func(
                if n.is_multiple_of(2) {
                    FuncKind::Sinh
                } else {
                    FuncKind::Cosh
                },
                vec![arg.clone()],
            ),
        ),
        BasisKind::Cosh => (
            1,
            Expr::func(
                if n.is_multiple_of(2) {
                    FuncKind::Cosh
                } else {
                    FuncKind::Sinh
                },
                vec![arg.clone()],
            ),
        ),
    };
    let factor = if sign < 0 { a_pow.neg_val() } else { a_pow };
    if factor.is_one() {
        Ok(core)
    } else {
        Ok(Expr::mul(vec![rat_expr(&factor), core]))
    }
}

fn linear_expr(a: &Rat, b: &Rat, var: &SymbolId) -> Expr {
    let x_term = if a.is_one() {
        Expr::Symbol(var.clone())
    } else {
        Expr::mul(vec![rat_expr(a), Expr::Symbol(var.clone())])
    };
    if b.is_zero() {
        x_term
    } else {
        Expr::add(vec![x_term, rat_expr(b)])
    }
}

fn sum_vec(mut items: Vec<Expr>) -> Expr {
    match items.len() {
        0 => Expr::int(0),
        1 => items.remove(0),
        _ => Expr::add(items),
    }
}

fn binomial_int(n: u64, k: u64) -> Result<Int, Unsupported> {
    let k = k.min(n - k);
    let mut acc = Int::one();
    for i in 0..k {
        let num = Int::from_i64((n - i) as i64);
        let den = Int::from_i64((i + 1) as i64);
        acc = acc
            .checked_mul(&num)
            .and_then(|v| v.checked_div_exact(&den))
            .map_err(|_| Unsupported::OutOfScope("deriv_order_budget"))?
            .ok_or(Unsupported::OutOfScope("deriv_order_budget"))?;
    }
    Ok(acc)
}

fn factorial_int(n: u64) -> Result<Int, Unsupported> {
    let mut acc = Int::one();
    for i in 2..=n {
        acc = acc
            .checked_mul(&Int::from_i64(i as i64))
            .map_err(|_| Unsupported::OutOfScope("deriv_order_budget"))?;
    }
    Ok(acc)
}
