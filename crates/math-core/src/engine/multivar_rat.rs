//! Sparse multivariate polynomial and rational expression simplification.
//!
//! Handles arbitrary-variable polynomial expansion, high-degree monomial power
//! reduction, and exact multivariate rational cancellation (content, common
//! monomials, exact multivariate division, difference of squares/cubes, and
//! subexpression factor hints). Every rewrite preserves domain guards and is
//! independently checked by `verify`.

#![forbid(unsafe_code)]

use crate::ast::{Constraint, Expr, Unsupported};
use crate::canon::canon;
use crate::canon::eval::{as_rat, to_unsupported};
use crate::num::{Int, Rat};
use crate::poly::mfactor::{MultiFactorization, factor_multipoly};
use crate::poly::mgcd::{cancel_monomial, poly_gcd_pair};
use crate::poly::multivar::MultiPoly;

pub(crate) use crate::poly::rational::is_pure_algebraic_expr;
use crate::poly::rational::{MAX_MONOMIAL_EXP, signed_int_i64};

const MAX_POLY_POW: u32 = 12;
const MAX_TERMS: usize = 256;

/// True when `expr` contains nested/product/sum symbolic powers that need expansion.
pub(crate) fn needs_algebraic_expand(expr: &Expr) -> bool {
    match expr {
        Expr::Pow(base, exp) => {
            let nested = !base.free_symbols().is_empty()
                && ((matches!(base.as_ref(), Expr::Pow(_, _) | Expr::Mul(_))
                    && signed_int_i64(exp).is_some())
                    || (matches!(base.as_ref(), Expr::Add(_))
                        && signed_int_i64(exp).is_some_and(|n| n >= 3)));
            nested || needs_algebraic_expand(base) || needs_algebraic_expand(exp)
        }
        Expr::Add(items) | Expr::Mul(items) => items.iter().any(needs_algebraic_expand),
        _ => false,
    }
}

/// True when `expr` contains a negative integer power of a symbolic base.
pub(crate) fn has_symbolic_denom(expr: &Expr) -> bool {
    match expr {
        Expr::Pow(base, exp) => {
            let neg = signed_int_i64(exp).is_some_and(|n| n < 0)
                || as_rat(exp).is_some_and(|r| r.is_negative());
            (neg && !base.free_symbols().is_empty())
                || has_symbolic_denom(base)
                || has_symbolic_denom(exp)
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::Func(_, items) => {
            items.iter().any(has_symbolic_denom)
        }
        _ => false,
    }
}

/// Collects `base != 0` guards for every symbolic zero or negative power in `expr`.
pub(crate) fn collect_denom_guards(expr: &Expr) -> Vec<Constraint> {
    let mut guards = Vec::new();
    collect_denoms(expr, &mut guards);
    guards
}

fn collect_denoms(expr: &Expr, out: &mut Vec<Constraint>) {
    match expr {
        Expr::Pow(base, exp) => {
            let needs_nonzero = signed_int_i64(exp).is_some_and(|n| n <= 0)
                || as_rat(exp).is_some_and(|r| !r.is_positive());
            if !base.free_symbols().is_empty() && needs_nonzero {
                let norm = canon(base).unwrap_or_else(|_| base.as_ref().clone());
                let guard = Constraint::non_zero(norm);
                if !out.contains(&guard) {
                    out.push(guard);
                }
            }
            collect_denoms(base, out);
            collect_denoms(exp, out);
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::Func(_, items) => {
            for item in items {
                collect_denoms(item, out);
            }
        }
        _ => {}
    }
}

/// Extracts `(numerator, denominator)` polynomials for a pure rational expression.
pub(crate) fn extract_fraction(expr: &Expr) -> Result<Option<(MultiPoly, MultiPoly)>, Unsupported> {
    if !is_pure_algebraic_expr(expr) {
        return Ok(None);
    }
    to_fraction(expr, 0)
}

/// Simplifies a pure multivariate/high-degree algebraic or rational expression.
pub(crate) fn simplify(expr: &Expr) -> Result<Option<(Expr, Vec<Constraint>)>, Unsupported> {
    let Some((num, den)) = extract_fraction(expr)? else {
        return Ok(None);
    };
    let guards = collect_denom_guards(expr);
    let after = reduce_fraction(num, den, &guards)?;
    Ok(Some((canon(&after)?, guards)))
}

fn to_fraction(expr: &Expr, depth: usize) -> Result<Option<(MultiPoly, MultiPoly)>, Unsupported> {
    if depth > 48 {
        return Ok(None);
    }
    match expr {
        Expr::Int(v) => Ok(Some((
            MultiPoly::constant(Rat::from_int(v.clone())),
            MultiPoly::one(),
        ))),
        Expr::Rat(r) => Ok(Some((MultiPoly::constant(r.clone()), MultiPoly::one()))),
        Expr::Symbol(s) => Ok(Some((MultiPoly::var(s.clone()), MultiPoly::one()))),
        Expr::Add(items) => add_fractions(items, depth + 1),
        Expr::Mul(items) => mul_fractions(items, depth + 1),
        Expr::Pow(base, exp) => pow_fraction(base, exp, depth + 1),
        _ => Ok(None),
    }
}

fn add_fractions(
    items: &[Expr],
    depth: usize,
) -> Result<Option<(MultiPoly, MultiPoly)>, Unsupported> {
    let (mut num, mut den) = (MultiPoly::zero(), MultiPoly::one());
    for item in items {
        let Some((n, d)) = to_fraction(item, depth)? else {
            return Ok(None);
        };
        if d == den {
            num = num.checked_add(&n)?;
        } else if let Some(q) = den.exact_div(&d)? {
            num = num.checked_add(&n.checked_mul(&q)?)?;
        } else if let Some(q) = d.exact_div(&den)? {
            num = num.checked_mul(&q)?.checked_add(&n)?;
            den = d;
        } else {
            num = num.checked_mul(&d)?.checked_add(&n.checked_mul(&den)?)?;
            den = den.checked_mul(&d)?;
        }
        if num.terms().len() > MAX_TERMS || den.terms().len() > MAX_TERMS {
            return Ok(None);
        }
    }
    Ok(Some((num, den)))
}

fn mul_fractions(
    items: &[Expr],
    depth: usize,
) -> Result<Option<(MultiPoly, MultiPoly)>, Unsupported> {
    let (mut num, mut den) = (MultiPoly::one(), MultiPoly::one());
    for item in items {
        let Some((n, d)) = to_fraction(item, depth)? else {
            return Ok(None);
        };
        (num, den) = (num.checked_mul(&n)?, den.checked_mul(&d)?);
        if num.terms().len() > MAX_TERMS || den.terms().len() > MAX_TERMS {
            return Ok(None);
        }
    }
    Ok(Some((num, den)))
}

fn pow_fraction(
    base: &Expr,
    exp: &Expr,
    depth: usize,
) -> Result<Option<(MultiPoly, MultiPoly)>, Unsupported> {
    let Some(n) = signed_int_i64(exp) else {
        return Ok(None);
    };
    let abs = u32::try_from(n.unsigned_abs()).ok();
    let Some(abs) = abs.filter(|&k| k <= MAX_MONOMIAL_EXP) else {
        return Ok(None);
    };
    let Some((num, den)) = to_fraction(base, depth)? else {
        return Ok(None);
    };
    if n == 0 {
        return Ok((!num.is_zero()).then_some((MultiPoly::one(), MultiPoly::one())));
    }
    let (b_num, b_den) = if n > 0 { (num, den) } else { (den, num) };
    if b_den.is_zero() {
        return Err(Unsupported::OutOfScope("division_by_zero"));
    }
    if (b_num.terms().len() > 1 || b_den.terms().len() > 1) && abs > MAX_POLY_POW {
        return Ok(None);
    }
    let p_num = checked_pow_capped(&b_num, abs)?;
    let p_den = checked_pow_capped(&b_den, abs)?;
    Ok(p_num.zip(p_den))
}

fn checked_pow_capped(poly: &MultiPoly, exp: u32) -> Result<Option<MultiPoly>, Unsupported> {
    let (mut res, mut base, mut p) = (MultiPoly::one(), poly.clone(), exp);
    while p > 0 {
        if p & 1 == 1 {
            res = res.checked_mul(&base)?;
            if res.terms().len() > MAX_TERMS {
                return Ok(None);
            }
        }
        p >>= 1;
        if p > 0 {
            base = base.checked_mul(&base)?;
            if base.terms().len() > MAX_TERMS {
                return Ok(None);
            }
        }
    }
    Ok(Some(res))
}

/// Render n/d on a branch where the *original* d is known to be nonzero.
/// Never use the reduced denominator to infer the domain of the branch.
pub(super) fn guarded_ratio(n: &MultiPoly, d: &MultiPoly) -> Result<Expr, Unsupported> {
    reduce_fraction(n.clone(), d.clone(), &[])
}

fn reduce_fraction(
    num: MultiPoly,
    den: MultiPoly,
    guards: &[Constraint],
) -> Result<Expr, Unsupported> {
    if den.is_zero() {
        return Err(Unsupported::OutOfScope("division_by_zero"));
    }
    if den.as_constant().is_some() {
        return Ok(normalize_unit_den(num, den)?.0.to_expr());
    }
    if let Some(q) = num.exact_div(&den)? {
        return Ok(q.to_expr());
    }
    let (mut num, mut den) = cancel_monomial_and_content(num, den)?;
    let hints = denominator_factors(guards);
    let common = if den.as_constant().is_none() && num.as_constant().is_none() {
        poly_gcd_pair(&num, &den)
            .ok()
            .filter(|g| g.as_constant().is_none())
    } else {
        None
    };
    // The GCD algorithm is bounded. An input factor may still prove a
    // cancellation by two exact divisions when that budget was exhausted.
    let mut reduced = false;
    for factor in common.iter().chain(&hints) {
        while let (Ok(Some(a)), Ok(Some(b))) = (num.exact_div(factor), den.exact_div(factor)) {
            (num, den) = (a, b);
            reduced = true;
        }
    }
    if reduced {
        (num, den) = cancel_monomial_and_content(num, den)?;
    }
    if den == MultiPoly::one() {
        return Ok(num.to_expr());
    }
    // Keep supplied denominator factors in their original orientation.
    // Without such hints a homogeneous difference has no preferred sign
    // by degree, so avoid a leading minus on a single-term numerator.
    if hints.is_empty() && negative_over_difference(&num, &den) {
        num = num.checked_neg()?;
        den = den.checked_neg()?;
    }
    let bottom = compact_form(&den, &hints);
    let top = compact_form(&num, &hints);
    canon(&Expr::mul(vec![top, Expr::pow(bottom, Expr::int(-1))]))
}

fn negative_over_difference(n: &MultiPoly, d: &MultiPoly) -> bool {
    use crate::poly::multivar::total_degree;
    let Some((lead, _)) = d.graded_leading_term() else {
        return false;
    };
    n.terms().len() == 1
        && n.as_constant().is_none()
        && n.terms().values().any(Rat::is_negative)
        && d.terms().values().any(Rat::is_negative)
        && d.terms()
            .keys()
            .all(|m| total_degree(m) == total_degree(lead))
}

/// Recover factors from the original denominators, including bases of powers.
/// These are only hints. Rewrites require exact divisibility and keep all guards.
fn denominator_factors(guards: &[Constraint]) -> Vec<MultiPoly> {
    let mut hints = Vec::new();
    for guard in guards {
        let Constraint::NonZero(e) = guard else {
            continue;
        };
        collect_factors(e, &mut hints);
    }
    hints.sort_by_key(|p| {
        p.graded_leading_term()
            .map(|(m, _)| crate::poly::multivar::total_degree(m))
    });
    hints
}

fn collect_factors(e: &Expr, hints: &mut Vec<MultiPoly>) {
    match e {
        Expr::Pow(base, _) => collect_factors(base, hints),
        Expr::Mul(items) => {
            for item in items {
                collect_factors(item, hints);
            }
        }
        _ => {
            let Ok(Some(p)) = MultiPoly::from_expr(e) else {
                return;
            };
            add_factors(&p, hints);
        }
    }
}

fn add_factors(p: &MultiPoly, hints: &mut Vec<MultiPoly>) {
    if p.terms().len() < 2 {
        return;
    }
    let factors = match factor_multipoly(p) {
        Ok(Some(f)) => f.factors,
        _ => vec![(p.clone(), 1)],
    };
    for (f, _) in factors {
        // A monic factor over Q can introduce a fraction within a
        // fraction, e.g. 2(n+1/2). Prefer its primitive integral associate.
        if f.terms().len() > 1
            && let Ok((_, primitive)) = f.primitive_canonical()
            && let Ok(f) = crate::poly::mgcd::normalize_sign(&primitive)
            && !hints.contains(&f)
        {
            hints.push(f);
        }
    }
}

/// Show repeated factors as powers when this shortens a fraction.
/// Check the expression after canonicalization, independently of the hints.
fn compact_form(p: &MultiPoly, hints: &[MultiPoly]) -> Expr {
    let expanded = p.to_expr();
    if hints.is_empty() || p.terms().len() < 2 {
        return expanded;
    }
    let mut factors = Vec::new();
    let mut rem = p.clone();
    let mut candidates = hints.to_vec();
    add_factors(p, &mut candidates);
    for f in &candidates {
        let mut count = 0;
        while let Ok(Some(q)) = rem.exact_div(f) {
            count += 1;
            rem = q;
        }
        if count > 0 {
            factors.push((f.clone(), count));
        }
    }
    if factors.is_empty() {
        return expanded;
    }
    if rem != MultiPoly::one() {
        factors.push((rem, 1));
    }
    let product = MultiFactorization { factors }.to_expr();
    if let Ok(value) = canon(&product)
        && value.node_count() < expanded.node_count()
        && MultiPoly::from_expr(&value).ok().flatten().as_ref() == Some(p)
    {
        value
    } else {
        expanded
    }
}

fn normalize_unit_den(
    num: MultiPoly,
    den: MultiPoly,
) -> Result<(MultiPoly, MultiPoly), Unsupported> {
    match den.as_constant().filter(|c| !c.is_zero()) {
        Some(c) => Ok((
            num.checked_scale(&c.checked_recip().map_err(to_unsupported)?)?,
            MultiPoly::one(),
        )),
        None => Ok((num, den)),
    }
}

fn cancel_monomial_and_content(
    num: MultiPoly,
    den: MultiPoly,
) -> Result<(MultiPoly, MultiPoly), Unsupported> {
    let (num, den, _) = cancel_monomial(num, den)?;
    let (num, den) = clear_rational_denoms(num, den)?;
    if den.as_constant().is_some() {
        return normalize_unit_den(num, den);
    }
    if den
        .graded_leading_term()
        .is_some_and(|(_, l)| l.is_negative())
    {
        return Ok((num.checked_neg()?, den.checked_neg()?));
    }
    Ok((num, den))
}

fn clear_rational_denoms(
    num: MultiPoly,
    den: MultiPoly,
) -> Result<(MultiPoly, MultiPoly), Unsupported> {
    let mut lcm_den = Int::one();
    for c in num.terms().values().chain(den.terms().values()) {
        let d = c.denom();
        let g = lcm_den.gcd(&d);
        if let Some(red) = lcm_den.checked_div_exact(&g).map_err(to_unsupported)? {
            lcm_den = red.checked_mul(&d).map_err(to_unsupported)?;
        }
    }
    let scale = Rat::from_int(lcm_den);
    let num = num.checked_scale(&scale)?;
    let den = den.checked_scale(&scale)?;
    let mut g = Int::zero();
    for c in num.terms().values().chain(den.terms().values()) {
        let n = c.numer().abs();
        g = if g.is_zero() { n } else { g.gcd(&n) };
    }
    if g.is_zero() || g.is_one() {
        return Ok((num, den));
    }
    let inv = Rat::new(Int::one(), g).map_err(to_unsupported)?;
    Ok((num.checked_scale(&inv)?, den.checked_scale(&inv)?))
}
