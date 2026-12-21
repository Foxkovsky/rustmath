//! Rational-in-fractional-power equation reduction via `u = x^(a/L)` (`L in 2..=12`).
//! Covers equations like `3*x^(1/3) - 5*x^(-1/3) = 2/x`, `x*x^(1/3) - 4*x^(2/3) + 4 = 0`,
//! `sqrt(x*root(5, x)) - root(5, x*sqrt(x)) = 56`, and rational combinations of `x^(1/4)`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

use super::alg_eq::{difference, real_roots};
use super::poly_extract::{num_error, rat_expr};

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn lcm_i64(a: i64, b: i64) -> Option<i64> {
    if a == 0 || b == 0 {
        return Some(0);
    }
    let g = gcd_i64(a, b);
    (a / g).checked_mul(b.abs())
}

/// If `expr` is a pure monomial `c * x^q` (including nested roots of `x`), returns `(c, q, even_rad)`.
fn pure_x_power(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat, bool)> {
    if let Some(r) = as_rat(expr) {
        return Some((r, Rat::zero(), false));
    }
    match expr {
        Expr::Symbol(s) if s == var => Some((Rat::one(), Rat::one(), false)),
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let (c, q, _) = pure_x_power(&args[0], var)?;
            let c_sq = c.checked_exact_sqrt().ok()??;
            let half = Rat::from_i64(1).checked_div(&Rat::from_i64(2)).ok()?;
            Some((c_sq, q.checked_mul(&half).ok()?, true))
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let n = as_rat(&args[0])
                .filter(Rat::is_integer)
                .and_then(|r| r.numer().to_i64())
                .filter(|&n| (2..=12).contains(&n))?;
            let (c, q, ev) = pure_x_power(&args[1], var)?;
            if !c.is_one() {
                return None;
            }
            let inv = Rat::from_i64(1).checked_div(&Rat::from_i64(n)).ok()?;
            Some((Rat::one(), q.checked_mul(&inv).ok()?, ev || n % 2 == 0))
        }
        Expr::Pow(b, e) => {
            let exp = as_rat(e)?;
            let (c, q, ev) = pure_x_power(b, var)?;
            let den = exp.denom().to_i64()?;
            if !c.is_one() {
                if !exp.is_integer() {
                    return None;
                }
                let k = i32::try_from(exp.numer().to_i64()?).ok()?;
                let cp = c.checked_pow(k).ok()?;
                return Some((cp, q.checked_mul(&exp).ok()?, ev));
            }
            Some((Rat::one(), q.checked_mul(&exp).ok()?, ev || den % 2 == 0))
        }
        Expr::Mul(xs) => {
            let mut coeff = Rat::one();
            let mut exp = Rat::zero();
            let mut ev = false;
            for x in xs {
                let (c, q, e2) = pure_x_power(x, var)?;
                coeff = coeff.checked_mul(&c).ok()?;
                exp = exp.checked_add(&q).ok()?;
                ev |= e2;
            }
            Some((coeff, exp, ev))
        }
        _ => None,
    }
}

/// Collects every fractional exponent of `var` inside a rational expression in `x^(p/q)`.
fn collect_exponents(expr: &Expr, var: &SymbolId, exps: &mut Vec<Rat>, even: &mut bool) -> bool {
    if !expr.free_symbols().contains(var) {
        return as_rat(expr).is_some();
    }
    if let Some((_, q, ev)) = pure_x_power(expr, var) {
        if !q.is_zero() {
            exps.push(q);
        }
        *even |= ev;
        return true;
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) => xs.iter().all(|x| collect_exponents(x, var, exps, even)),
        Expr::Pow(b, e) => {
            as_rat(e).is_some_and(|r| r.is_integer()) && collect_exponents(b, var, exps, even)
        }
        _ => false,
    }
}

/// Rewrites `expr` by substituting `x^(a/L) -> u`.
fn rewrite_to_u(expr: &Expr, var: &SymbolId, u: &SymbolId, step: &Rat) -> Option<Expr> {
    if !expr.free_symbols().contains(var) {
        return Some(expr.clone());
    }
    if let Some((c, q, _)) = pure_x_power(expr, var) {
        let ratio = q.checked_div(step).ok()?;
        if !ratio.is_integer() {
            return None;
        }
        let k = ratio.numer().to_i64()?;
        let pow_u = if k == 0 {
            Expr::int(1)
        } else {
            Expr::pow(Expr::Symbol(u.clone()), Expr::int(k))
        };
        return Some(if c.is_one() {
            pow_u
        } else {
            Expr::mul(vec![rat_expr(&c), pow_u])
        });
    }
    match expr {
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|x| rewrite_to_u(x, var, u, step))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|x| rewrite_to_u(x, var, u, step))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, e) => Some(Expr::pow(
            rewrite_to_u(b, var, u, step)?,
            e.as_ref().clone(),
        )),
        _ => None,
    }
}

/// Computes exact rational `n`-th root of `r` when it exists (`n >= 1`).
fn exact_rat_nth_root(r: &Rat, n: u32) -> Option<Rat> {
    if n == 1 {
        return Some(r.clone());
    }
    if r.is_zero() {
        return Some(Rat::zero());
    }
    if r.is_negative() && n.is_multiple_of(2) {
        return None;
    }
    let sign = r.is_negative();
    let abs = if sign { r.neg_val() } else { r.clone() };
    let num = exact_int_nth_root(&abs.numer(), n)?;
    let den = exact_int_nth_root(&abs.denom(), n)?;
    let out = Rat::from_int(num).checked_div(&Rat::from_int(den)).ok()?;
    Some(if sign { out.neg_val() } else { out })
}

fn exact_int_nth_root(val: &Int, n: u32) -> Option<Int> {
    let target = val.to_i64()?;
    if target < 0 {
        return None;
    }
    let approx = (target as f64).powf(1.0 / f64::from(n)).round() as i64;
    for cand in approx.saturating_sub(2)..=approx.saturating_add(2) {
        if cand >= 0 && cand.checked_pow(n) == Some(target) {
            return Some(Int::from_i64(cand));
        }
    }
    None
}

fn exponent_step(exps: &[Rat]) -> Option<(i64, i64, Rat)> {
    let mut lcm_den = 1i64;
    for q in exps {
        lcm_den = lcm_i64(lcm_den, q.denom().to_i64()?)?;
        if lcm_den > 12 {
            return None;
        }
    }
    let mut num_gcd = 0i64;
    for q in exps {
        let n = q
            .checked_mul(&Rat::from_i64(lcm_den))
            .ok()?
            .numer()
            .to_i64()?;
        num_gcd = gcd_i64(num_gcd, n);
    }
    if num_gcd <= 0 {
        return None;
    }
    let step = Rat::from_i64(num_gcd)
        .checked_div(&Rat::from_i64(lcm_den))
        .ok()?;
    Some((num_gcd, lcm_den, step))
}

/// Builds the exact polynomial consequence `P(x)` for a rational-in-fractional-power equation.
pub(super) fn power_subst_poly(left: &Expr, right: &Expr) -> Option<Expr> {
    let diff = canon(&difference(left, right)).ok()?;
    let syms = diff.free_symbols();
    if syms.len() != 1 {
        return None;
    }
    let var = syms.into_iter().next()?;
    let (mut exps, mut has_even) = (Vec::new(), false);
    if !collect_exponents(&diff, &var, &mut exps, &mut has_even)
        || exps.is_empty()
        || exps.iter().all(Rat::is_integer)
    {
        return None;
    }
    let (num_gcd, lcm_den, step) = exponent_step(&exps)?;
    let u_sym = SymbolId::new("#pow_u");
    let u_expr = canon(&rewrite_to_u(&diff, &var, &u_sym, &step)?).ok()?;
    let form = extract_rational(&u_expr, &u_sym).ok()??;
    if form.numer.is_zero() || form.numer.degree().is_none_or(|d| d == 0 || d > 6) {
        return None;
    }
    let extraction = real_roots(&form.numer).ok()?;
    if extraction.unresolved_real {
        return None;
    }
    let even_u = has_even || num_gcd % 2 == 0;
    let mut factors: Vec<UniPoly> = Vec::new();
    for (root_expr, _) in extraction.roots {
        let surd = QuadSurd::try_from_expr(&root_expr).ok()??;
        if even_u && surd.sign_real().ok()? == core::cmp::Ordering::Less {
            continue;
        }
        if form.denom.eval_surd(&surd).ok()?.is_zero() {
            continue;
        }
        let fac = factor_for_u_root(&surd, num_gcd as u32, lcm_den as u32)?;
        if !factors.contains(&fac) {
            factors.push(fac);
        }
    }
    if factors.is_empty() {
        return Some(Expr::int(1));
    }
    let mut acc = UniPoly::one();
    for f in factors {
        acc = acc.checked_mul(&f).ok()?;
    }
    canon(&acc.to_expr(&var)).ok()
}

fn factor_for_u_root(u: &QuadSurd, a: u32, l: u32) -> Option<UniPoly> {
    if u.b().is_zero() {
        let r = u.a();
        if let Some(root_a) = exact_rat_nth_root(r, a) {
            let x_val = root_a.checked_pow(i32::try_from(l).ok()?).ok()?;
            return if a.is_multiple_of(2) {
                let x2 = x_val.checked_mul(&x_val).ok()?;
                UniPoly::from_coeffs(vec![x2.neg_val(), Rat::zero(), Rat::one()]).ok()
            } else {
                UniPoly::from_coeffs(vec![x_val.neg_val(), Rat::one()]).ok()
            };
        }
        let r_l = r.checked_pow(i32::try_from(l).ok()?).ok()?;
        let mut coeffs = vec![Rat::zero(); (a as usize) + 1];
        coeffs[0] = r_l.neg_val();
        coeffs[a as usize] = Rat::one();
        return UniPoly::from_coeffs(coeffs).ok();
    }
    if a != 1 {
        return None;
    }
    // u = alpha + beta*sqrt(d); x = u^l is a QuadSurd with minimal quadratic over Q.
    let w = u.checked_pow(l).ok()?;
    if w.b().is_zero() {
        return UniPoly::from_coeffs(vec![w.a().neg_val(), Rat::one()]).ok();
    }
    let alpha = w.a();
    let beta = w.b();
    let d = Rat::from_int(w.d().clone());
    let two_alpha = alpha.checked_mul(&Rat::from_i64(2)).ok()?;
    let norm = alpha
        .checked_mul(alpha)
        .ok()?
        .checked_sub(&beta.checked_mul(beta).ok()?.checked_mul(&d).ok()?)
        .ok()?;
    UniPoly::from_coeffs(vec![norm, two_alpha.neg_val(), Rat::one()]).ok()
}

pub(super) fn check_power_subst_surd(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    point: &QuadSurd,
) -> Result<bool, Unsupported> {
    let diff = canon(&difference(left, right))?;
    let mut exps = Vec::new();
    let mut has_even = false;
    if !collect_exponents(&diff, var, &mut exps, &mut has_even) {
        return Ok(false);
    }
    if has_even && point.sign_real()? == core::cmp::Ordering::Less {
        return Ok(false);
    }
    let (Some(lv), Some(rv)) = (
        crate::verify::eval_at_point(left, var, point),
        crate::verify::eval_at_point(right, var, point),
    ) else {
        // Fallback: evaluate in `u` coordinate when `x = point` is irrational like `2*sqrt(2)`.
        return check_via_u(&diff, var, point);
    };
    Ok(lv == rv)
}

fn check_via_u(diff: &Expr, var: &SymbolId, point: &QuadSurd) -> Result<bool, Unsupported> {
    let mut exps = Vec::new();
    let mut has_even = false;
    if !collect_exponents(diff, var, &mut exps, &mut has_even) || exps.is_empty() {
        return Ok(false);
    }
    let mut lcm_den = 1i64;
    for q in &exps {
        let Some(d) = q.denom().to_i64() else {
            return Ok(false);
        };
        let Some(next) = lcm_i64(lcm_den, d) else {
            return Ok(false);
        };
        lcm_den = next;
    }
    let mut num_gcd = 0i64;
    for q in &exps {
        let scaled = q.checked_mul(&Rat::from_i64(lcm_den)).map_err(num_error)?;
        let Some(n) = scaled.numer().to_i64() else {
            return Ok(false);
        };
        num_gcd = gcd_i64(num_gcd, n);
    }
    let step = Rat::from_i64(num_gcd)
        .checked_div(&Rat::from_i64(lcm_den))
        .map_err(num_error)?;
    let u_sym = SymbolId::new("#pow_u");
    let Some(u_raw) = rewrite_to_u(diff, var, &u_sym, &step) else {
        return Ok(false);
    };
    let u_expr = canon(&u_raw)?;
    let Some(form) = extract_rational(&u_expr, &u_sym)? else {
        return Ok(false);
    };
    let extraction = real_roots(&form.numer)?;
    let even_u = has_even || num_gcd % 2 == 0;
    for (root_expr, _) in extraction.roots {
        let Some(u_surd) = QuadSurd::try_from_expr(&root_expr)? else {
            continue;
        };
        if even_u && u_surd.sign_real()? == core::cmp::Ordering::Less {
            continue;
        }
        if form.denom.eval_surd(&u_surd)?.is_zero() {
            continue;
        }
        let lhs_p = point.checked_pow(num_gcd as u32)?;
        let rhs_u = u_surd.checked_pow(lcm_den as u32)?;
        if lhs_p == rhs_u {
            return Ok(true);
        }
    }
    Ok(false)
}
