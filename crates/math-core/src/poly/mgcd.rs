//! Exact multivariate polynomial GCD and LCM over `Z[x_1, ..., x_n]`.
//!
//! Uses integer content extraction, common monomial stripping, univariate
//! Euclidean reduction, and recursive primitive pseudo-remainder sequences
//! (PRS) with strict node/degree budgets.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use super::multivar::{Monomial, MultiPoly};
use super::unipoly::UniPoly;
use crate::ast::{MAX_EXPR_NODES, SymbolId, Unsupported};
use crate::num::{Int, Rat};

const MAX_MGCD_DEPTH: usize = 16;
const MAX_PRS_STEPS: usize = 64;

/// Returns `true` when every coefficient of `p` is an exact integer.
#[must_use]
pub fn is_integral_poly(p: &MultiPoly) -> bool {
    p.terms().values().all(Rat::is_integer)
}

/// Normalizes a nonzero integral `MultiPoly` to have a positive leading term
/// under graded-lex order.
pub fn normalize_sign(p: &MultiPoly) -> Result<MultiPoly, Unsupported> {
    if p.is_zero() {
        return Ok(MultiPoly::zero());
    }
    let neg = p
        .graded_leading_term()
        .is_some_and(|(_, coeff)| coeff.is_negative());
    if neg { p.checked_neg() } else { Ok(p.clone()) }
}

/// Splits a nonzero integral `MultiPoly` into `(positive_int_content, primitive_poly)`
/// with positive graded-lex leading term on `primitive_poly`.
pub fn int_content_and_primitive(p: &MultiPoly) -> Result<(Int, MultiPoly), Unsupported> {
    if p.is_zero() {
        return Ok((Int::zero(), MultiPoly::zero()));
    }
    let (content_rat, prim) = p.primitive_canonical()?;
    if !content_rat.is_integer() {
        return Err(Unsupported::OutOfScope("poly_gcd_requires_integers"));
    }
    let content = content_rat.numer().abs();
    let prim_norm = normalize_sign(&prim)?;
    Ok((content, prim_norm))
}

/// Computes the exact GCD of two integral polynomials over `Z[x_1, ..., x_n]`.
pub fn poly_gcd_pair(a: &MultiPoly, b: &MultiPoly) -> Result<MultiPoly, Unsupported> {
    if a.is_zero() {
        return normalize_sign(b);
    }
    if b.is_zero() {
        return normalize_sign(a);
    }
    let (ca, pa) = int_content_and_primitive(a)?;
    let (cb, pb) = int_content_and_primitive(b)?;
    let cg = ca.gcd(&cb);
    let prim_g = primitive_gcd(&pa, &pb, 0)?;
    let scaled = prim_g.checked_scale(&Rat::from_int(cg))?;
    normalize_sign(&scaled)
}

/// Computes the exact GCD of two or more integral polynomials over `Z[x_1, ..., x_n]`.
pub fn poly_gcd_many(polys: &[MultiPoly]) -> Result<MultiPoly, Unsupported> {
    let mut iter = polys.iter();
    let Some(first) = iter.next() else {
        return Ok(MultiPoly::zero());
    };
    let mut acc = normalize_sign(first)?;
    for p in iter {
        acc = poly_gcd_pair(&acc, p)?;
        if acc == MultiPoly::one() {
            return Ok(acc);
        }
    }
    Ok(acc)
}

/// Computes the exact LCM of two integral polynomials over `Z[x_1, ..., x_n]`.
pub fn poly_lcm_pair(a: &MultiPoly, b: &MultiPoly) -> Result<MultiPoly, Unsupported> {
    if a.is_zero() || b.is_zero() {
        return Ok(MultiPoly::zero());
    }
    let g = poly_gcd_pair(a, b)?;
    let Some(q) = a.exact_div_by(&g)? else {
        return Err(Unsupported::OutOfScope("poly_lcm_div_failure"));
    };
    normalize_sign(&q.checked_mul(b)?)
}

/// Computes the exact LCM of two or more integral polynomials over `Z[x_1, ..., x_n]`.
pub fn poly_lcm_many(polys: &[MultiPoly]) -> Result<MultiPoly, Unsupported> {
    let mut iter = polys.iter();
    let Some(first) = iter.next() else {
        return Ok(MultiPoly::zero());
    };
    let mut acc = normalize_sign(first)?;
    for p in iter {
        acc = poly_lcm_pair(&acc, p)?;
        if acc.is_zero() {
            return Ok(acc);
        }
    }
    Ok(acc)
}

fn primitive_gcd(a: &MultiPoly, b: &MultiPoly, depth: usize) -> Result<MultiPoly, Unsupported> {
    if depth > MAX_MGCD_DEPTH {
        return Err(Unsupported::OutOfScope("poly_gcd_depth_exceeded"));
    }
    if a.as_constant().is_some() || b.as_constant().is_some() {
        return Ok(MultiPoly::one());
    }
    if a == b {
        return normalize_sign(a);
    }
    let (a_red, b_red, common) = cancel_monomial(a.clone(), b.clone())?;
    let rest = if a_red.as_constant().is_some() || b_red.as_constant().is_some() {
        MultiPoly::one()
    } else {
        primitive_gcd_coprime_mono(&a_red, &b_red, depth)?
    };
    match common {
        None => normalize_sign(&rest),
        Some(m) => normalize_sign(&m.checked_mul(&rest)?),
    }
}

/// Divide both polynomials by the same coefficient-one monomial in a single
/// pass over their terms. No polynomial long division or coefficient rounding.
pub(crate) fn cancel_monomial(
    a: MultiPoly,
    b: MultiPoly,
) -> Result<(MultiPoly, MultiPoly, Option<MultiPoly>), Unsupported> {
    let common = common_monomial([&a, &b]);
    if common.is_empty() {
        return Ok((a, b, None));
    }
    let strip = |p: &MultiPoly| {
        let terms = p
            .terms()
            .iter()
            .map(|(mon, c)| {
                let m = super::multivar::divide_monomials(mon, &common)
                    .ok_or(Unsupported::OutOfScope("poly_gcd_div_failure"))?;
                Ok((m, c.clone()))
            })
            .collect::<Result<_, Unsupported>>()?;
        MultiPoly::from_terms(terms)
    };
    Ok((
        strip(&a)?,
        strip(&b)?,
        Some(MultiPoly::from_terms(BTreeMap::from([(
            common,
            Rat::one(),
        )]))?),
    ))
}

fn primitive_gcd_coprime_mono(
    a: &MultiPoly,
    b: &MultiPoly,
    depth: usize,
) -> Result<MultiPoly, Unsupported> {
    let vars_a = poly_vars(a);
    let vars_b = poly_vars(b);
    let common: Vec<SymbolId> = vars_a.intersection(&vars_b).cloned().collect();
    if common.is_empty() {
        return Ok(MultiPoly::one());
    }
    // Univariate fast path over Q[x].
    if vars_a.len() == 1 && vars_b.len() == 1 {
        return univariate_prim_gcd(a, b, &common[0]);
    }
    // Choose main variable with smallest min-degree to minimize PRS growth.
    let main_var = common
        .iter()
        .min_by_key(|v| {
            (
                a.degree_in(v).min(b.degree_in(v)),
                a.degree_in(v).max(b.degree_in(v)),
            )
        })
        .cloned()
        .ok_or(Unsupported::OutOfScope("poly_gcd_internal"))?;

    let ca = content_in(a, &main_var, depth + 1)?;
    let cb = content_in(b, &main_var, depth + 1)?;
    let g_cont = poly_gcd_pair(&ca, &cb)?;
    let mut pa = a
        .exact_div_by(&ca)?
        .ok_or(Unsupported::OutOfScope("poly_gcd_div_failure"))?;
    let mut pb = b
        .exact_div_by(&cb)?
        .ok_or(Unsupported::OutOfScope("poly_gcd_div_failure"))?;
    if pa.degree_in(&main_var) < pb.degree_in(&main_var) {
        std::mem::swap(&mut pa, &mut pb);
    }

    let mut steps = 0usize;
    let prim_part = loop {
        if pb.degree_in(&main_var) == 0 {
            break MultiPoly::one();
        }
        steps += 1;
        if steps > MAX_PRS_STEPS {
            return Err(Unsupported::OutOfScope("poly_gcd_prs_budget"));
        }
        let r = pseudo_rem_in(&pa, &pb, &main_var)?;
        if r.is_zero() {
            break pb;
        }
        if r.degree_in(&main_var) == 0 {
            break MultiPoly::one();
        }
        let cr = content_in(&r, &main_var, depth + 1)?;
        let pr = r
            .exact_div_by(&cr)?
            .ok_or(Unsupported::OutOfScope("poly_gcd_div_failure"))?;
        let (_, pr_int) = int_content_and_primitive(&pr)?;
        pa = pb;
        pb = pr_int;
    };
    let combined = g_cont.checked_mul(&prim_part)?;
    let (_, clean) = int_content_and_primitive(&combined)?;
    Ok(clean)
}

fn content_in(p: &MultiPoly, var: &SymbolId, depth: usize) -> Result<MultiPoly, Unsupported> {
    let groups = p.coeffs_in(var);
    let mut iter = groups.into_values();
    let Some(first) = iter.next() else {
        return Ok(MultiPoly::zero());
    };
    let mut acc = normalize_sign(&first)?;
    for coeff in iter {
        let (ca, pa) = int_content_and_primitive(&acc)?;
        let (cb, pb) = int_content_and_primitive(&coeff)?;
        let cg = ca.gcd(&cb);
        let pg = primitive_gcd(&pa, &pb, depth)?;
        acc = normalize_sign(&pg.checked_scale(&Rat::from_int(cg))?)?;
        if acc == MultiPoly::one() {
            return Ok(acc);
        }
    }
    Ok(acc)
}

/// Exact polynomial pseudo-remainder of `a` divided by `b` in `R[var]`.
fn pseudo_rem_in(a: &MultiPoly, b: &MultiPoly, var: &SymbolId) -> Result<MultiPoly, Unsupported> {
    let deg_b = b.degree_in(var);
    if deg_b == 0 {
        return Ok(MultiPoly::zero());
    }
    let b_coeffs = b.coeffs_in(var);
    let Some(lc_b) = b_coeffs.get(&deg_b) else {
        return Err(Unsupported::OutOfScope("poly_gcd_internal"));
    };
    let mut rem = a.clone();
    let mut guard = 0usize;
    while !rem.is_zero() && rem.degree_in(var) >= deg_b {
        guard += 1;
        if guard > MAX_PRS_STEPS || rem.terms().len() > MAX_EXPR_NODES {
            return Err(Unsupported::OutOfScope("poly_gcd_prs_budget"));
        }
        let deg_r = rem.degree_in(var);
        let r_coeffs = rem.coeffs_in(var);
        let Some(lc_r) = r_coeffs.get(&deg_r) else {
            break;
        };
        let shift = deg_r - deg_b;
        let scaled_rem = rem.checked_mul(lc_b)?;
        let var_pow = var_power(var, shift)?;
        let sub = lc_r.checked_mul(&var_pow)?.checked_mul(b)?;
        rem = scaled_rem.checked_sub(&sub)?;
    }
    Ok(rem)
}

fn univariate_prim_gcd(
    a: &MultiPoly,
    b: &MultiPoly,
    var: &SymbolId,
) -> Result<MultiPoly, Unsupported> {
    let ua = UniPoly::from_sparse(a, var)?;
    let ub = UniPoly::from_sparse(b, var)?;
    let ug = ua.checked_gcd(&ub)?;
    let expr = ug.to_expr(var);
    let Some(mp) = MultiPoly::from_expr(&expr)? else {
        return Err(Unsupported::OutOfScope("poly_gcd_internal"));
    };
    let (_, prim) = mp.primitive_canonical()?;
    normalize_sign(&prim)
}

pub(super) fn common_monomial<'a>(polys: impl IntoIterator<Item = &'a MultiPoly>) -> Monomial {
    let mut iter = polys.into_iter().flat_map(|p| p.terms().keys());
    let Some(first) = iter.next() else {
        return Monomial::new();
    };
    let mut common = first.clone();
    for m in iter {
        common.retain(|var, exp| {
            let Some(&other) = m.get(var) else {
                return false;
            };
            *exp = (*exp).min(other);
            *exp > 0
        });
        if common.is_empty() {
            break;
        }
    }
    common
}

fn poly_vars(p: &MultiPoly) -> BTreeSet<SymbolId> {
    p.terms().keys().flat_map(|m| m.keys().cloned()).collect()
}

fn var_power(var: &SymbolId, exp: u32) -> Result<MultiPoly, Unsupported> {
    if exp == 0 {
        return Ok(MultiPoly::one());
    }
    MultiPoly::from_terms(BTreeMap::from([(
        Monomial::from([(var.clone(), exp)]),
        Rat::one(),
    )]))
}

/// Remove only factors certified nonzero by the given polynomial guards.
/// A target can share different proper divisors with several guards, e.g.
/// x(x+1) and x(x-1) together certify x^2-1. A proposed GCD is merely a
/// witness: both exact divisions must succeed before removing anything.
pub(crate) fn unproven_factor(poly: &MultiPoly, knowns: &[MultiPoly]) -> MultiPoly {
    let mut rem = poly.clone();
    for _ in 0..16 {
        if rem.is_zero() || rem.as_constant().is_some() {
            break;
        }
        let Some(next) = knowns.iter().find_map(|g| strip_factor(&rem, g)) else {
            break;
        };
        rem = next;
    }
    rem
}

fn strip_factor(target: &MultiPoly, guard: &MultiPoly) -> Option<MultiPoly> {
    if guard.is_zero() || guard.as_constant().is_some() {
        return None;
    }
    if let Some(q) = target.exact_div(guard).ok().flatten() {
        return Some(q);
    }
    if guard.exact_div(target).ok().flatten().is_some() {
        return Some(MultiPoly::one());
    }
    let (_, a) = target.primitive_canonical().ok()?;
    let (_, b) = guard.primitive_canonical().ok()?;
    let g = poly_gcd_pair(&a, &b).ok()?;
    if g.is_zero() || g.as_constant().is_some() {
        return None;
    }
    guard.exact_div(&g).ok()??;
    target.exact_div(&g).ok()?
}
