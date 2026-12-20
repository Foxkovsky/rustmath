//! Symbolic closed-form finite sums: generalized rational telescoping,
//! factorial telescoping, and polynomial + geometric combinations.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId, Unsupported};
use crate::canon::eval::as_rat;
use crate::canon::{canon, canon_expand};
use crate::num::Rat;
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

use super::limits_helpers::{rat_expr, substitute};
use super::series::poly_closed;

/// Computes an exact symbolic closed form for `sum_{var=lower}^{upper} body`.
pub(super) fn symbolic_closed(
    body: &Expr,
    var: &SymbolId,
    upper: &SymbolId,
    lower: i64,
) -> Option<Expr> {
    if let Some(expr) = tele_closed_int(body, var, upper, lower) {
        return Some(expr);
    }
    if let Some(expr) = rational_telescope(body, var, upper, lower) {
        return Some(expr);
    }
    if let Some(expr) = factorial_telescope(body, var, upper, lower) {
        return Some(expr);
    }
    poly_geo_closed(body, var, upper, lower)
}

fn tele_closed_int(body: &Expr, var: &SymbolId, upper: &SymbolId, lower: i64) -> Option<Expr> {
    let parts = super::series_power::telescope_parts(body, var)?;
    let (scale, head) = super::series_geo::telescope_head(&parts, lower)?;
    let gap = parts.shift_b.checked_sub(parts.shift_a)?;
    let point = Expr::Symbol(upper.clone());
    let mut tail = vec![rat_expr(&head)];
    for offset in 1..=gap {
        let shifted = Expr::add(vec![
            point.clone(),
            Expr::int(parts.shift_a.checked_add(offset)?),
        ]);
        tail.push(Expr::mul(vec![
            Expr::int(-1),
            Expr::pow(shifted, Expr::int(-1)),
        ]));
    }
    canon(&Expr::mul(vec![rat_expr(&scale), Expr::add(tail)])).ok()
}

/// Rational long division + generalized telescoping for 2-factor, 3-factor, and squared-pair denominators.
fn rational_telescope(body: &Expr, var: &SymbolId, upper: &SymbolId, lower: i64) -> Option<Expr> {
    let form = extract_rational(body, var).ok()??;
    if form.denom.degree().is_none_or(|d| d < 2) {
        return None;
    }
    let (quot, rem) = form.numer.checked_div_rem(&form.denom).ok()?;
    if rem.is_zero() {
        return None;
    }
    let lead = form.denom.leading_coeff()?.clone();
    let monic = form.denom.monic().ok()?;
    let rem_scaled = scale_poly(&rem, &Rat::one().checked_div(&lead).ok()?)?;
    let tele = two_factor_tele(&rem_scaled, &monic, upper, lower)
        .or_else(|| three_factor_tele(&rem_scaled, &monic, upper, lower))
        .or_else(|| sq_diff_tele(&rem_scaled, &monic, upper, lower))?;
    if quot.is_zero() {
        return canon(&tele).ok();
    }
    let poly_part = poly_closed(&quot.to_expr(var), var, upper, lower)?;
    canon(&Expr::add(vec![poly_part, tele])).ok()
}

/// `c / ((k + r1)(k + r2))` where `r2 - r1 = d in 1..=6` (rational shifts `r1, r2`).
fn two_factor_tele(rem: &UniPoly, monic: &UniPoly, upper: &SymbolId, lower: i64) -> Option<Expr> {
    if rem.degree().is_some_and(|d| d > 0) || monic.degree() != Some(2) {
        return None;
    }
    let c = rem.coeff(0);
    let b = monic.coeff(1);
    let c0 = monic.coeff(0);
    let disc = b
        .checked_mul(&b)
        .ok()?
        .checked_sub(&c0.checked_mul(&Rat::from_i64(4)).ok()?)
        .ok()?;
    let root = disc.checked_exact_sqrt().ok()??;
    let two = Rat::from_i64(2);
    // monic = (k + r1)(k + r2), so r1 + r2 = b and r1, r2 = (b ± root) / 2.
    let r1 = b.checked_sub(&root).ok()?.checked_div(&two).ok()?;
    let r2 = b.checked_add(&root).ok()?.checked_div(&two).ok()?;
    let gap = r2.checked_sub(&r1).ok()?;
    let d = gap.is_integer().then(|| gap.numer().to_i64()).flatten()?;
    if !(1..=6).contains(&d) {
        return None;
    }
    // Reject if any shift hits zero at or above `lower`.
    let lo_rat = Rat::from_i64(lower);
    if !r1.checked_add(&lo_rat).ok()?.is_positive() {
        return None;
    }
    let scale = c.checked_div(&Rat::from_i64(d)).ok()?;
    let n = Expr::Symbol(upper.clone());
    let mut terms = Vec::new();
    for j in 0..d {
        let lo_den = lo_rat
            .checked_add(&r1)
            .ok()?
            .checked_add(&Rat::from_i64(j))
            .ok()?;
        let lo_term = Rat::one().checked_div(&lo_den).ok()?;
        terms.push(rat_expr(&lo_term));
        let hi_shift = r1.checked_add(&Rat::from_i64(j + 1)).ok()?;
        let hi_den = Expr::add(vec![n.clone(), rat_expr(&hi_shift)]);
        terms.push(Expr::mul(vec![
            Expr::int(-1),
            Expr::pow(hi_den, Expr::int(-1)),
        ]));
    }
    Some(Expr::mul(vec![rat_expr(&scale), Expr::add(terms)]))
}

/// `c / ((k + r)(k + r + 1)(k + r + 2))` for rational `r`.
fn three_factor_tele(rem: &UniPoly, monic: &UniPoly, upper: &SymbolId, lower: i64) -> Option<Expr> {
    if rem.degree().is_some_and(|d| d > 0) || monic.degree() != Some(3) {
        return None;
    }
    let c = rem.coeff(0);
    // (k+r)(k+r+1)(k+r+2) has k^2 coeff = 3r + 3.
    let r = monic
        .coeff(2)
        .checked_sub(&Rat::from_i64(3))
        .ok()?
        .checked_div(&Rat::from_i64(3))
        .ok()?;
    let r1 = r.checked_add(&Rat::one()).ok()?;
    let r2 = r.checked_add(&Rat::from_i64(2)).ok()?;
    let p0 = UniPoly::from_coeffs(vec![r.clone(), Rat::one()]).ok()?;
    let p1 = UniPoly::from_coeffs(vec![r1.clone(), Rat::one()]).ok()?;
    let p2 = UniPoly::from_coeffs(vec![r2.clone(), Rat::one()]).ok()?;
    let expected = p0.checked_mul(&p1).ok()?.checked_mul(&p2).ok()?;
    if expected != *monic {
        return None;
    }
    let lo = Rat::from_i64(lower);
    let lo0 = lo.checked_add(&r).ok()?;
    let lo1 = lo.checked_add(&r1).ok()?;
    if !lo0.is_positive() {
        return None;
    }
    let scale = c.checked_div(&Rat::from_i64(2)).ok()?;
    let head = Rat::one().checked_div(&lo0.checked_mul(&lo1).ok()?).ok()?;
    let n = Expr::Symbol(upper.clone());
    let tail_den = Expr::mul(vec![
        Expr::add(vec![n.clone(), rat_expr(&r1)]),
        Expr::add(vec![n, rat_expr(&r2)]),
    ]);
    Some(Expr::mul(vec![
        rat_expr(&scale),
        Expr::add(vec![
            rat_expr(&head),
            Expr::mul(vec![Expr::int(-1), Expr::pow(tail_den, Expr::int(-1))]),
        ]),
    ]))
}

/// `c * (2(k+r) + 1) / ((k+r)^2 * (k+r+1)^2)` = `c * (1/(k+r)^2 - 1/(k+r+1)^2)`.
fn sq_diff_tele(rem: &UniPoly, monic: &UniPoly, upper: &SymbolId, lower: i64) -> Option<Expr> {
    if rem.degree() != Some(1) || monic.degree() != Some(4) {
        return None;
    }
    // (k+r)^2 * (k+r+1)^2 has k^3 coeff = 4r + 2.
    let r = monic
        .coeff(3)
        .checked_sub(&Rat::from_i64(2))
        .ok()?
        .checked_div(&Rat::from_i64(4))
        .ok()?;
    let r1 = r.checked_add(&Rat::one()).ok()?;
    let p0 = UniPoly::from_coeffs(vec![r.clone(), Rat::one()]).ok()?;
    let p1 = UniPoly::from_coeffs(vec![r1.clone(), Rat::one()]).ok()?;
    let expected = p0
        .checked_mul(&p0)
        .ok()?
        .checked_mul(&p1)
        .ok()?
        .checked_mul(&p1)
        .ok()?;
    if expected != *monic {
        return None;
    }
    // rem must be c * (2k + 2r + 1)
    let c = rem.coeff(1).checked_div(&Rat::from_i64(2)).ok()?;
    let expected_c0 = c
        .checked_mul(
            &r.checked_mul(&Rat::from_i64(2))
                .ok()?
                .checked_add(&Rat::one())
                .ok()?,
        )
        .ok()?;
    if rem.coeff(0) != expected_c0 {
        return None;
    }
    let lo0 = Rat::from_i64(lower).checked_add(&r).ok()?;
    if !lo0.is_positive() {
        return None;
    }
    let head = Rat::one().checked_div(&lo0.checked_mul(&lo0).ok()?).ok()?;
    let tail_base = Expr::add(vec![Expr::Symbol(upper.clone()), rat_expr(&r1)]);
    Some(Expr::mul(vec![
        rat_expr(&c),
        Expr::add(vec![
            rat_expr(&head),
            Expr::mul(vec![Expr::int(-1), Expr::pow(tail_base, Expr::int(-2))]),
        ]),
    ]))
}

/// Handles `c * k * k!` (`c*((N+1)! - lower!)`) and `c * k / (k+1)!` (`c*(1/lower! - 1/(N+1)!)`).
fn factorial_telescope(body: &Expr, var: &SymbolId, upper: &SymbolId, lower: i64) -> Option<Expr> {
    if lower < 1 {
        return None;
    }
    let factors = flatten_mul(body);
    let (mut coeff, mut k_pow, mut fact_kind) = (Rat::one(), 0i32, 0i8);
    for f in factors {
        if let Some(r) = as_rat(f) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if matches!(f, Expr::Symbol(s) if s == var) {
            k_pow += 1;
        } else if let Expr::Func(FuncKind::Factorial, args) = f
            && let [arg] = args.as_slice()
            && matches!(arg, Expr::Symbol(s) if s == var)
            && fact_kind == 0
        {
            fact_kind = 1;
        } else if let Expr::Pow(base, exp) = f
            && matches!(exp.as_ref(), Expr::Int(v) if v.to_i64() == Some(-1))
            && let Expr::Func(FuncKind::Factorial, args) = base.as_ref()
            && let [arg] = args.as_slice()
            && is_var_plus_one(arg, var)
            && fact_kind == 0
        {
            fact_kind = -1;
        } else {
            return None;
        }
    }
    if k_pow != 1 || fact_kind == 0 {
        return None;
    }
    let lo_fact = small_fact(lower)?;
    let n_plus_1 = Expr::add(vec![Expr::Symbol(upper.clone()), Expr::int(1)]);
    let n1_fact = Expr::func(FuncKind::Factorial, vec![n_plus_1]);
    let raw = if fact_kind == 1 {
        Expr::add(vec![
            n1_fact,
            Expr::mul(vec![Expr::int(-1), Expr::int(lo_fact)]),
        ])
    } else {
        let inv_lo = Rat::one().checked_div(&Rat::from_i64(lo_fact)).ok()?;
        Expr::add(vec![
            rat_expr(&inv_lo),
            Expr::mul(vec![Expr::int(-1), Expr::pow(n1_fact, Expr::int(-1))]),
        ])
    };
    let scaled = if coeff.is_one() {
        raw
    } else {
        Expr::mul(vec![rat_expr(&coeff), raw])
    };
    canon(&scaled).ok()
}

/// Sums linear combinations of polynomial terms and rational-base geometric terms `a * r^k`.
fn poly_geo_closed(body: &Expr, var: &SymbolId, upper: &SymbolId, lower: i64) -> Option<Expr> {
    let expanded = canon_expand(body).ok()?;
    let mut items = Vec::new();
    flatten_add(&expanded, &mut items);
    let (mut poly_terms, mut geo_terms) = (Vec::new(), Vec::new());
    for item in items {
        if UniPoly::from_expr(item, var).ok().flatten().is_some() {
            poly_terms.push(item.clone());
        } else if let Some((coeff, ratio)) = extract_geo_term(item, var) {
            geo_terms.push((coeff, ratio));
        } else {
            return None;
        }
    }
    if geo_terms.is_empty() {
        return None;
    }
    let mut sum_parts = Vec::new();
    if !poly_terms.is_empty() {
        let poly_expr = if poly_terms.len() == 1 {
            poly_terms.remove(0)
        } else {
            Expr::add(poly_terms)
        };
        sum_parts.push(poly_closed(&poly_expr, var, upper, lower)?);
    }
    let n_plus_1 = Expr::add(vec![Expr::Symbol(upper.clone()), Expr::int(1)]);
    for (coeff, ratio) in geo_terms {
        let lo_i32 = i32::try_from(lower).ok()?;
        let first_val = coeff.checked_mul(&ratio.checked_pow(lo_i32).ok()?).ok()?;
        let denom = ratio.checked_sub(&Rat::one()).ok()?;
        let scale = Rat::one().checked_div(&denom).ok()?;
        let hi_term = Expr::mul(vec![
            rat_expr(&coeff),
            Expr::pow(rat_expr(&ratio), n_plus_1.clone()),
        ]);
        let term = Expr::mul(vec![
            rat_expr(&scale),
            Expr::add(vec![hi_term, rat_expr(&first_val.neg_val())]),
        ]);
        sum_parts.push(term);
    }
    let combined = if sum_parts.len() == 1 {
        sum_parts.remove(0)
    } else {
        Expr::add(sum_parts)
    };
    let _ = substitute(&combined, upper, &Expr::int(lower));
    canon(&combined).ok()
}

fn extract_geo_term(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    let factors = flatten_mul(expr);
    let (mut coeff, mut ratio) = (Rat::one(), None);
    for f in factors {
        if let Some(r) = as_rat(f) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if let Expr::Pow(b, e) = f
            && let Some(br) = as_rat(&canon(b).ok()?)
            && br.is_positive()
            && !br.is_one()
            && let Ok(Some(ep)) = UniPoly::from_expr(e, var)
            && ep.degree() == Some(1)
            && ratio.is_none()
        {
            let slope = ep.coeff(1);
            let shift = ep.coeff(0);
            let si = slope
                .is_integer()
                .then(|| slope.numer().to_i64())
                .flatten()?;
            let sh = shift
                .is_integer()
                .then(|| shift.numer().to_i64())
                .flatten()?;
            let si32 = i32::try_from(si).ok().filter(|v| v.unsigned_abs() <= 8)?;
            let sh32 = i32::try_from(sh).ok().filter(|v| v.unsigned_abs() <= 16)?;
            coeff = coeff.checked_mul(&br.checked_pow(sh32).ok()?).ok()?;
            let eff_r = br.checked_pow(si32).ok()?;
            if eff_r.is_one() {
                return None;
            }
            ratio = Some(eff_r);
        } else {
            return None;
        }
    }
    Some((coeff, ratio?))
}

fn scale_poly(poly: &UniPoly, factor: &Rat) -> Option<UniPoly> {
    let coeffs: Result<Vec<Rat>, Unsupported> = poly
        .coeffs()
        .iter()
        .map(|c| {
            c.checked_mul(factor)
                .map_err(|_| Unsupported::OutOfScope("overflow"))
        })
        .collect();
    UniPoly::from_coeffs(coeffs.ok()?).ok()
}

fn is_var_plus_one(expr: &Expr, var: &SymbolId) -> bool {
    UniPoly::from_expr(expr, var)
        .ok()
        .flatten()
        .is_some_and(|p| p.degree() == Some(1) && p.coeff(1).is_one() && p.coeff(0).is_one())
}

fn small_fact(n: i64) -> Option<i64> {
    if !(0..=12).contains(&n) {
        return None;
    }
    let mut acc = 1_i64;
    for k in 2..=n {
        acc = acc.checked_mul(k)?;
    }
    Some(acc)
}

fn flatten_mul(expr: &Expr) -> Vec<&Expr> {
    let mut out = Vec::new();
    fn rec<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
        match e {
            Expr::Mul(items) => items.iter().for_each(|i| rec(i, out)),
            other => out.push(other),
        }
    }
    rec(expr, &mut out);
    out
}

fn flatten_add<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Add(items) => items.iter().for_each(|i| flatten_add(i, out)),
        other => out.push(other),
    }
}
