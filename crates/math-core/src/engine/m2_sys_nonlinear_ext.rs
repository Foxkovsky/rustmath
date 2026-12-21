//! Extended 2x2 nonlinear system reductions (Skanavi textbook families):
//! - Cubic symmetric: `x^3 +- y^3 = a, xy(x +- y) = b`
//! - Biquadratic difference: `x^4 - y^4 = a, x^3 y - x y^3 = b`
//! - Monomial sum/difference: `c1 x^m y^n + c2 x^n y^m = a, c3 x^m y^n + c4 x^n y^m = b`.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, RelOp, SymbolId, Unsupported};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::alg_eq::real_roots;
use super::m2_sys_nonlinear_forms::{Family, Reduction, simpl};
use super::poly_extract::{num_error, rat_expr};

/// Tries extended symmetric / biquadratic / monomial-sum-diff 2x2 reductions.
pub(super) fn reduce_ext_2x2(
    vars: &[SymbolId],
    residuals: &[Expr],
) -> Result<Option<Reduction>, Unsupported> {
    let [x, y] = vars else { return Ok(None) };
    let [r0, r1] = residuals else {
        return Ok(None);
    };
    let (Some(p0), Some(p1)) = (MultiPoly::from_expr(r0)?, MultiPoly::from_expr(r1)?) else {
        return Ok(None);
    };
    if let Some(red) = cubic_symmetric(x, y, &p0, &p1)? {
        return Ok(Some(red));
    }
    if let Some(red) = biquad_diff(x, y, &p0, &p1)? {
        return Ok(Some(red));
    }
    monomial_sum_diff(x, y, &p0, &p1)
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

pub(crate) fn exact_rat_nth_root(r: &Rat, n: u32) -> Option<Rat> {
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

fn mon(pairs: &[(&SymbolId, u32)]) -> BTreeMap<SymbolId, u32> {
    pairs
        .iter()
        .filter(|(_, p)| *p > 0)
        .map(|(v, p)| ((*v).clone(), *p))
        .collect()
}

fn parse_cubic_pair(p: &MultiPoly, x: &SymbolId, y: &SymbolId) -> Option<(bool, bool, Rat)> {
    // Returns (is_cube_sum_eq, is_plus, rhs) for `x^3 +- y^3 = rhs` or `x^2 y +- x y^2 = rhs`.
    let terms = p.terms();
    let c = terms.get(&BTreeMap::new()).cloned().unwrap_or_default();
    let n = terms.len() - usize::from(!c.is_zero());
    if n != 2 {
        return None;
    }
    if let (Some(cx), Some(cy)) = (terms.get(&mon(&[(x, 3)])), terms.get(&mon(&[(y, 3)]))) {
        if cx == cy {
            return Some((true, true, c.neg_val().checked_div(cx).ok()?));
        }
        if cx == &cy.neg_val() {
            return Some((true, false, c.neg_val().checked_div(cx).ok()?));
        }
    }
    if let (Some(cxy), Some(cyx)) = (
        terms.get(&mon(&[(x, 2), (y, 1)])),
        terms.get(&mon(&[(x, 1), (y, 2)])),
    ) {
        if cxy == cyx {
            return Some((false, true, c.neg_val().checked_div(cxy).ok()?));
        }
        if cxy == &cyx.neg_val() {
            return Some((false, false, c.neg_val().checked_div(cxy).ok()?));
        }
    }
    None
}

fn cubic_symmetric(
    x: &SymbolId,
    y: &SymbolId,
    p0: &MultiPoly,
    p1: &MultiPoly,
) -> Result<Option<Reduction>, Unsupported> {
    let (Some(q0), Some(q1)) = (parse_cubic_pair(p0, x, y), parse_cubic_pair(p1, x, y)) else {
        return Ok(None);
    };
    let (plus, a, b) = match (q0, q1) {
        ((true, pl1, a), (false, pl2, b)) if pl1 == pl2 => (pl1, a, b),
        ((false, pl1, b), (true, pl2, a)) if pl1 == pl2 => (pl1, a, b),
        _ => return Ok(None),
    };
    let three_b = b.checked_mul(&Rat::from_i64(3)).map_err(num_error)?;
    let cube = if plus {
        a.checked_add(&three_b).map_err(num_error)?
    } else {
        a.checked_sub(&three_b).map_err(num_error)?
    };
    let Some(s) = exact_rat_nth_root(&cube, 3) else {
        return Ok(None);
    };
    if s.is_zero() {
        return Ok(None);
    }
    let p = b.checked_div(&s).map_err(num_error)?;
    // plus: x + y = s, x*y = p -> x^2 - s*x + p = 0, y = s - x
    // minus: x - y = s, x*y = p -> x^2 - s*x - p = 0, y = x - s
    let c0 = if plus { p.clone() } else { p.neg_val() };
    let poly = UniPoly::from_coeffs(vec![c0, s.neg_val(), Rat::one()])?;
    let Some((roots, tuples)) = cubic_tuples(x, y, &poly, &s, plus)? else {
        return Ok(None);
    };
    let family = if tuples.is_empty() {
        Family::NoSolution
    } else {
        Family::Symmetric
    };
    Ok(Some(Reduction {
        derivation: None,
        reduced: Expr::rel(RelOp::Eq, poly.to_expr(x), Expr::int(0)),
        var: x.clone(),
        roots,
        tuples,
        guards: Vec::new(),
        degree: 2,
        family,
    }))
}

#[allow(clippy::type_complexity)]
fn cubic_tuples(
    x: &SymbolId,
    y: &SymbolId,
    poly: &UniPoly,
    s: &Rat,
    plus: bool,
) -> Result<Option<(Vec<Expr>, Vec<BTreeMap<SymbolId, Expr>>)>, Unsupported> {
    let extraction = real_roots(poly)?;
    if extraction.unresolved_real {
        return Ok(None);
    }
    let mut roots = Vec::new();
    let mut tuples = Vec::new();
    for (rx, _) in extraction.roots {
        let ry_raw = if plus {
            Expr::add(vec![
                rat_expr(s),
                Expr::mul(vec![Expr::int(-1), rx.clone()]),
            ])
        } else {
            Expr::add(vec![rx.clone(), rat_expr(&s.neg_val())])
        };
        let Some(ry) = simpl(&ry_raw) else {
            return Ok(None);
        };
        roots.push(rx.clone());
        tuples.push(BTreeMap::from([(x.clone(), rx), (y.clone(), ry)]));
    }
    Ok(Some((roots, tuples)))
}

fn parse_biquad(p: &MultiPoly, x: &SymbolId, y: &SymbolId) -> Option<(bool, Rat)> {
    let terms = p.terms();
    let c = terms.get(&BTreeMap::new()).cloned().unwrap_or_default();
    let n = terms.len() - usize::from(!c.is_zero());
    if n != 2 {
        return None;
    }
    if let (Some(cx), Some(cy)) = (terms.get(&mon(&[(x, 4)])), terms.get(&mon(&[(y, 4)])))
        && cx == &cy.neg_val()
    {
        return Some((true, c.neg_val().checked_div(cx).ok()?));
    }
    if let (Some(c1), Some(c2)) = (
        terms.get(&mon(&[(x, 3), (y, 1)])),
        terms.get(&mon(&[(x, 1), (y, 3)])),
    ) && c1 == &c2.neg_val()
    {
        return Some((false, c.neg_val().checked_div(c1).ok()?));
    }
    None
}

fn biquad_ratios(a: &Rat, b: &Rat) -> Result<Option<Vec<Rat>>, Unsupported> {
    if b.is_zero() {
        return Ok(None);
    }
    let disc = a
        .checked_mul(a)
        .and_then(|a2| {
            b.checked_mul(b).and_then(|b2| {
                b2.checked_mul(&Rat::from_i64(4))
                    .and_then(|f| a2.checked_sub(&f))
            })
        })
        .map_err(num_error)?;
    let Ok(Some(d)) = disc.checked_exact_sqrt() else {
        return Ok(None);
    };
    let two_b = b.checked_mul(&Rat::from_i64(2)).map_err(num_error)?;
    let k1 = a
        .checked_add(&d)
        .and_then(|n| n.checked_div(&two_b))
        .map_err(num_error)?;
    let k2 = a
        .checked_sub(&d)
        .and_then(|n| n.checked_div(&two_b))
        .map_err(num_error)?;
    Ok(Some(if k1 == k2 { vec![k1] } else { vec![k1, k2] }))
}

fn biquad_branch(
    x: &SymbolId,
    y: &SymbolId,
    a: &Rat,
    k: &Rat,
    acc: &mut UniPoly,
    roots: &mut Vec<Expr>,
    tuples: &mut Vec<BTreeMap<SymbolId, Expr>>,
) -> Result<bool, Unsupported> {
    let k4 = k.checked_pow(4).map_err(num_error)?;
    let den = k4.checked_sub(&Rat::one()).map_err(num_error)?;
    if den.is_zero() {
        return Ok(true);
    }
    let x4 = a
        .checked_mul(&k4)
        .and_then(|n| n.checked_div(&den))
        .map_err(num_error)?;
    if !x4.is_positive() {
        return Ok(true);
    }
    let Ok(Some(x2)) = x4.checked_exact_sqrt() else {
        return Ok(false);
    };
    let fac = UniPoly::from_coeffs(vec![x2.neg_val(), Rat::zero(), Rat::one()])?;
    *acc = acc.checked_mul(&fac)?;
    let extraction = real_roots(&fac)?;
    if extraction.unresolved_real {
        return Ok(false);
    }
    let inv_k = k.checked_recip().map_err(num_error)?;
    for (rx, _) in extraction.roots {
        let Some(ry) = simpl(&Expr::mul(vec![rx.clone(), rat_expr(&inv_k)])) else {
            return Ok(false);
        };
        roots.push(rx.clone());
        tuples.push(BTreeMap::from([(x.clone(), rx), (y.clone(), ry)]));
    }
    Ok(true)
}

fn biquad_diff(
    x: &SymbolId,
    y: &SymbolId,
    p0: &MultiPoly,
    p1: &MultiPoly,
) -> Result<Option<Reduction>, Unsupported> {
    let (Some(q0), Some(q1)) = (parse_biquad(p0, x, y), parse_biquad(p1, x, y)) else {
        return Ok(None);
    };
    let (a, b) = match (q0, q1) {
        ((true, a), (false, b)) | ((false, b), (true, a)) => (a, b),
        _ => return Ok(None),
    };
    let Some(ks) = biquad_ratios(&a, &b)? else {
        return Ok(None);
    };
    let (mut acc, mut roots, mut tuples) = (UniPoly::one(), Vec::new(), Vec::new());
    for k in &ks {
        if !biquad_branch(x, y, &a, k, &mut acc, &mut roots, &mut tuples)? {
            return Ok(None);
        }
    }
    let Some(deg) = acc.degree().filter(|&d| d > 0) else {
        return Ok(None);
    };
    Ok(Some(Reduction {
        derivation: None,
        reduced: Expr::rel(RelOp::Eq, acc.to_expr(x), Expr::int(0)),
        var: x.clone(),
        roots,
        tuples,
        guards: Vec::new(),
        degree: u8::try_from(deg).unwrap_or(u8::MAX),
        family: Family::Symmetric,
    }))
}

fn solve_2x2_rat(
    c00: &Rat,
    c01: &Rat,
    r0: &Rat,
    c10: &Rat,
    c11: &Rat,
    r1: &Rat,
) -> Result<Option<(Rat, Rat)>, Unsupported> {
    let det = c00
        .checked_mul(c11)
        .and_then(|p| c01.checked_mul(c10).and_then(|q| p.checked_sub(&q)))
        .map_err(num_error)?;
    if det.is_zero() {
        return Ok(None);
    }
    let u = r0
        .checked_mul(c11)
        .and_then(|p| c01.checked_mul(r1).and_then(|q| p.checked_sub(&q)))
        .and_then(|n| n.checked_div(&det))
        .map_err(num_error)?;
    let v = c00
        .checked_mul(r1)
        .and_then(|p| r0.checked_mul(c10).and_then(|q| p.checked_sub(&q)))
        .and_then(|n| n.checked_div(&det))
        .map_err(num_error)?;
    Ok(Some((u, v)))
}

#[allow(clippy::type_complexity)]
fn monomial_pair(
    x: &SymbolId,
    y: &SymbolId,
    p0: &MultiPoly,
    p1: &MultiPoly,
) -> Option<(BTreeMap<SymbolId, u32>, BTreeMap<SymbolId, u32>, u32, u32)> {
    let mut nonconst = Vec::new();
    for m in p0.terms().keys().chain(p1.terms().keys()) {
        if !m.is_empty() && !nonconst.contains(m) {
            nonconst.push(m.clone());
        }
    }
    if nonconst.len() != 2 {
        return None;
    }
    let m1 = nonconst.pop()?;
    let m0 = nonconst.pop()?;
    let (a0, b0) = (
        m0.get(x).copied().unwrap_or(0),
        m0.get(y).copied().unwrap_or(0),
    );
    let (a1, b1) = (
        m1.get(x).copied().unwrap_or(0),
        m1.get(y).copied().unwrap_or(0),
    );
    if a0 == 0 || b0 == 0 || a0 != b1 || b0 != a1 || a0.abs_diff(b0) != 1 {
        return None;
    }
    Some((m0, m1, a0, b0))
}

fn monomial_sum_diff(
    x: &SymbolId,
    y: &SymbolId,
    p0: &MultiPoly,
    p1: &MultiPoly,
) -> Result<Option<Reduction>, Unsupported> {
    let Some((m0, m1, a0, b0)) = monomial_pair(x, y, p0, p1) else {
        return Ok(None);
    };
    let get = |p: &MultiPoly, k: &BTreeMap<SymbolId, u32>| {
        p.terms().get(k).cloned().unwrap_or_else(Rat::zero)
    };
    let Some((u, v)) = solve_2x2_rat(
        &get(p0, &m0),
        &get(p0, &m1),
        &get(p0, &BTreeMap::new()).neg_val(),
        &get(p1, &m0),
        &get(p1, &m1),
        &get(p1, &BTreeMap::new()).neg_val(),
    )?
    else {
        return Ok(None);
    };
    if u.is_zero() || v.is_zero() || (a0 + b0).is_multiple_of(2) {
        return Ok(None);
    }
    let k = if b0 > a0 { &u } else { &v }
        .checked_div(if b0 > a0 { &v } else { &u })
        .map_err(num_error)?;
    let kn = k
        .checked_pow(i32::try_from(b0).unwrap_or(0))
        .map_err(num_error)?;
    let x_pow = u.checked_div(&kn).map_err(num_error)?;
    let Some(rx_rat) = exact_rat_nth_root(&x_pow, a0 + b0) else {
        return Ok(None);
    };
    let ry_rat = rx_rat.checked_mul(&k).map_err(num_error)?;
    let poly = UniPoly::from_coeffs(vec![rx_rat.neg_val(), Rat::one()])?;
    let (rx, ry) = (rat_expr(&rx_rat), rat_expr(&ry_rat));
    let t = BTreeMap::from([(x.clone(), rx.clone()), (y.clone(), ry)]);
    Ok(Some(Reduction {
        derivation: None,
        reduced: Expr::rel(RelOp::Eq, poly.to_expr(x), Expr::int(0)),
        var: x.clone(),
        roots: vec![rx],
        tuples: vec![t],
        guards: Vec::new(),
        degree: 1,
        family: Family::Symmetric,
    }))
}
