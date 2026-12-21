//! Independent TCB algebraic implication check for rational-in-fractional-power equations
//! reduced via `u = x^(a/L)` (`L in 2..=12`).
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::interval_scan::roots_of;
use super::numeric_eval::rat_expr;
use super::solution::difference_expr;
use super::{exact_eval, rational_eval};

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

fn pure_x_power(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat, bool)> {
    if let Some(r) = exact_eval::constant_rational(expr) {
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
            let n = exact_eval::constant_rational(&args[0])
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
            let exp = exact_eval::constant_rational(e)?;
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
            let (mut coeff, mut exp, mut ev) = (Rat::one(), Rat::zero(), false);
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

fn collect_exps(expr: &Expr, var: &SymbolId, exps: &mut Vec<Rat>, even: &mut bool) -> bool {
    if !expr.free_symbols().contains(var) {
        return exact_eval::constant_rational(expr).is_some();
    }
    if let Some((_, q, ev)) = pure_x_power(expr, var) {
        if !q.is_zero() {
            exps.push(q);
        }
        *even |= ev;
        return true;
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) => xs.iter().all(|x| collect_exps(x, var, exps, even)),
        Expr::Pow(b, e) => {
            exact_eval::constant_rational(e).is_some_and(|r| r.is_integer())
                && collect_exps(b, var, exps, even)
        }
        _ => false,
    }
}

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

fn poly_from_rat_map(
    map: &std::collections::BTreeMap<std::collections::BTreeMap<SymbolId, i32>, QuadSurd>,
    var: &SymbolId,
) -> Option<UniPoly> {
    let mut deg = 0usize;
    for m in map.keys() {
        for (v, &p) in m {
            if v != var || p < 0 {
                return None;
            }
            deg = deg.max(p as usize);
        }
    }
    let mut coeffs = vec![Rat::zero(); deg + 1];
    for (m, val) in map {
        if !val.b().is_zero() {
            return None;
        }
        let p = usize::try_from(m.get(var).copied().unwrap_or(0)).ok()?;
        coeffs[p] = coeffs[p].checked_add(val.a()).ok()?;
    }
    UniPoly::from_coeffs(coeffs).ok()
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

/// Independently derives `P(x)` such that `l1 = r1 => P(x) = 0` for fractional-power equations.
pub(super) fn consequence_poly(l1: &Expr, r1: &Expr) -> Option<Expr> {
    let diff = difference_expr(l1, r1);
    let syms = diff.free_symbols();
    if syms.len() != 1 {
        return None;
    }
    let var = syms.into_iter().next()?;
    let (mut exps, mut has_even) = (Vec::new(), false);
    if !collect_exps(&diff, &var, &mut exps, &mut has_even)
        || exps.is_empty()
        || exps.iter().all(Rat::is_integer)
    {
        return None;
    }
    let (num_gcd, lcm_den, step) = exponent_step(&exps)?;
    let u_sym = SymbolId::new("#pow_u");
    let u_expr = rewrite_to_u(&diff, &var, &u_sym, &step)?;
    let (num_map, den_map) = rational_eval::fraction(&u_expr)?;
    let numer = poly_from_rat_map(&num_map, &u_sym)?;
    let denom = poly_from_rat_map(&den_map, &u_sym)?;
    if numer.is_zero() || numer.degree().is_none_or(|d| d == 0 || d > 6) {
        return None;
    }
    let roots = roots_of(&numer)?;
    let even_u = has_even || num_gcd % 2 == 0;
    let mut factors: Vec<UniPoly> = Vec::new();
    for surd in roots {
        if even_u && surd.sign_real().ok()? == core::cmp::Ordering::Less {
            continue;
        }
        if denom.eval_surd(&surd).ok()?.is_zero() {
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
    Some(acc.to_expr(&var))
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
    let w = u.checked_pow(l).ok()?;
    if w.b().is_zero() {
        return UniPoly::from_coeffs(vec![w.a().neg_val(), Rat::one()]).ok();
    }
    let (alpha, beta, d) = (w.a(), w.b(), Rat::from_int(w.d().clone()));
    let two_alpha = alpha.checked_mul(&Rat::from_i64(2)).ok()?;
    let norm = alpha
        .checked_mul(alpha)
        .ok()?
        .checked_sub(&beta.checked_mul(beta).ok()?.checked_mul(&d).ok()?)
        .ok()?;
    UniPoly::from_coeffs(vec![norm, two_alpha.neg_val(), Rat::one()]).ok()
}
