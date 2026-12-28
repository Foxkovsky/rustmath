//! Arithmetic over a quadratic field and exact real cuts of rational polynomials.
use super::{UniPoly, factor::factor_unipoly, sturm::real_root_count};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use core::cmp::Ordering;

fn poly_trim(mut p: Vec<QuadSurd>) -> Vec<QuadSurd> {
    while p.last().is_some_and(QuadSurd::is_zero) {
        p.pop();
    }
    p
}

pub(crate) fn poly_add(a: &[QuadSurd], b: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    let n = a.len().max(b.len());
    let z = QuadSurd::from_rat(&Rat::zero());
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        out.push(
            a.get(i)
                .unwrap_or(&z)
                .checked_add(b.get(i).unwrap_or(&z))
                .ok()?,
        );
    }
    Some(poly_trim(out))
}

pub(crate) fn poly_sub(a: &[QuadSurd], b: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    let n = a.len().max(b.len());
    let z = QuadSurd::from_rat(&Rat::zero());
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        out.push(
            a.get(i)
                .unwrap_or(&z)
                .checked_sub(b.get(i).unwrap_or(&z))
                .ok()?,
        );
    }
    Some(poly_trim(out))
}

pub(crate) fn poly_scale(a: &[QuadSurd], k: &Rat) -> Option<Vec<QuadSurd>> {
    let ks = QuadSurd::from_rat(k);
    let mut out = Vec::with_capacity(a.len());
    for c in a {
        out.push(c.checked_mul(&ks).ok()?);
    }
    Some(poly_trim(out))
}

pub(crate) fn poly_mul(a: &[QuadSurd], b: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    if a.is_empty() || b.is_empty() {
        return Some(Vec::new());
    }
    let deg = (a.len() - 1) + (b.len() - 1);
    if deg > 6 {
        return None;
    }
    let mut out = vec![QuadSurd::from_rat(&Rat::zero()); deg + 1];
    for (i, ca) in a.iter().enumerate() {
        for (j, cb) in b.iter().enumerate() {
            let prod = ca.checked_mul(cb).ok()?;
            out[i + j] = out[i + j].checked_add(&prod).ok()?;
        }
    }
    Some(poly_trim(out))
}

/// Coefficients in descending order for a polynomial of degree at most two.
/// Visit every factor before multiplication. A zero factor does not make
/// an undefined input (pole or indeterminate zeroth power) continuous.
pub(crate) fn quadratic(
    expr: &crate::ast::Expr,
    x: &crate::ast::SymbolId,
) -> Option<[QuadSurd; 3]> {
    use crate::ast::{Expr, SymbolId};
    fn expand(e: &Expr, x: &SymbolId) -> Option<Vec<QuadSurd>> {
        let one = || QuadSurd::from_rat(&Rat::one());
        if e.free_symbols().is_empty() {
            return Some(vec![QuadSurd::try_from_expr(e).ok()??]);
        }
        match e {
            Expr::Symbol(t) if t == x => Some(vec![QuadSurd::from_rat(&Rat::zero()), one()]),
            Expr::Add(v) => v
                .iter()
                .try_fold(vec![], |a, b| poly_add(&a, &expand(b, x)?)),
            Expr::Mul(v) => v
                .iter()
                .try_fold(vec![one()], |a, b| poly_mul(&a, &expand(b, x)?)),
            Expr::Pow(b, k) if **k == Expr::int(2) => {
                let p = expand(b, x)?;
                poly_mul(&p, &p)
            }
            Expr::Pow(b, k) if **k == Expr::int(1) => expand(b, x),
            _ => None,
        }
    }
    if expr.depth() > crate::ast::MAX_EXPR_DEPTH || expr.node_count() > crate::ast::MAX_EXPR_NODES {
        return None;
    }
    let mut p = poly_trim(expand(expr, x)?);
    if p.len() > 3 {
        return None;
    }
    p.resize(3, QuadSurd::from_rat(&Rat::zero()));
    p.reverse();
    p.try_into().ok()
}

/// Sorted, distinct values. An undecidable comparison fails the entire
/// ordering rather than counting a possible duplicate as a fresh point.
pub(crate) fn sort_dedup_surds(values: Vec<QuadSurd>) -> Option<Vec<QuadSurd>> {
    let mut out: Vec<QuadSurd> = Vec::with_capacity(values.len());
    'value: for v in values {
        let (mut lo, mut hi) = (0, out.len());
        while lo < hi {
            let at = lo + (hi - lo) / 2;
            match out[at].cmp_real(&v).ok()? {
                Ordering::Less => lo = at + 1,
                Ordering::Equal => continue 'value,
                Ordering::Greater => hi = at,
            }
        }
        out.insert(lo, v);
    }
    Some(out)
}

/// Candidates from linear and quadratic factors only. Irreducible or
/// unsplit higher factors may still have real roots.
pub(crate) fn extract_known_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    let mut cuts = Vec::new();
    for factor in factor_unipoly(poly).ok()?.factors {
        let p = factor.poly;
        match p.degree()? {
            1 => cuts.push(QuadSurd::from_rat(
                &p.coeff(0).neg_val().checked_div(&p.coeff(1)).ok()?,
            )),
            2 => cuts.extend(quad_roots(&p)?),
            _ => {}
        }
    }
    let cuts = sort_dedup_surds(cuts)?;
    cuts.iter()
        .all(|x| poly.eval_surd(x).is_ok_and(|v| v.is_zero()))
        .then_some(cuts)
}

/// Distinct real cuts for sign charts. A zero polynomial has no isolated
/// cuts. Global root count and substitution are required for completeness.
pub(crate) fn real_cuts(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    let expected = real_root_count(poly).ok()?;
    if expected == 0 {
        return Some(Vec::new());
    }
    let cuts = extract_known_roots(poly)?;
    (cuts.len() == expected).then_some(cuts)
}

fn quad_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    let (a, b, c) = (poly.coeff(2), poly.coeff(1), poly.coeff(0));
    let four_ac = Rat::from_i64(4)
        .checked_mul(&a)
        .ok()?
        .checked_mul(&c)
        .ok()?;
    let disc = b.checked_mul(&b).ok()?.checked_sub(&four_ac).ok()?;
    if disc.is_negative() {
        return Some(Vec::new());
    }
    let two_a = a.checked_mul(&Rat::from_i64(2)).ok()?;
    let mid = b.neg_val().checked_div(&two_a).ok()?;
    if disc.is_zero() {
        return Some(vec![QuadSurd::from_rat(&mid)]);
    }
    let root_d = QuadSurd::from_sqrt_rat(&disc).ok()?;
    let half_d = root_d.checked_div(&QuadSurd::from_rat(&two_a)).ok()?;
    let mid_s = QuadSurd::from_rat(&mid);
    Some(vec![
        mid_s.checked_sub(&half_d).ok()?,
        mid_s.checked_add(&half_d).ok()?,
    ])
}

pub(crate) fn collect_rat_roots(polys: &[&UniPoly]) -> Option<Vec<Rat>> {
    let mut crit = Vec::new();
    for p in polys {
        for r in real_cuts(p)? {
            if !r.b().is_zero() {
                return None;
            }
            crit.push(r.a().clone());
        }
    }
    crit.sort();
    crit.dedup();
    Some(crit)
}

pub(crate) fn sturm_roots_in_open(poly: &UniPoly, lo: &Rat, hi: &Rat) -> Option<usize> {
    crate::poly::sturm::real_root_count_in(poly, lo, hi).ok()
}

pub(crate) fn polys_same_real_roots(p: &UniPoly, q: &UniPoly) -> Option<bool> {
    if p.is_zero() || q.is_zero() {
        return Some(p.is_zero() && q.is_zero());
    }
    let rp = crate::poly::sturm::square_free_part(p).ok()?;
    let rq = crate::poly::sturm::square_free_part(q).ok()?;
    let g = rp.checked_gcd(&rq).ok()?;
    let dp = rp.checked_div_rem(&g).ok()?.0;
    let dq = rq.checked_div_rem(&g).ok()?.0;
    Some(real_root_count(&dp).ok()? == 0 && real_root_count(&dq).ok()? == 0)
}

/// All representable real zeros of a univariate polynomial in a single
/// quadratic field. A failed extraction is distinct from an empty set.
pub(crate) fn real_fiber_roots(
    coeffs: &[QuadSurd],
    search: &mut super::algebra_bridge::GraphSearch,
) -> Option<Vec<QuadSurd>> {
    let n = coeffs.iter().rposition(|c| !c.is_zero())?;
    if n == 0 {
        return Some(Vec::new());
    }
    let h = &coeffs[..=n];
    if h[1..n].iter().all(QuadSurd::is_zero) {
        let q = QuadSurd::from_rat(&Rat::zero())
            .checked_sub(&h[0])
            .ok()?
            .checked_div(&h[n])
            .ok()?;
        return super::factor::real_power_roots(&q, u32::try_from(n).ok()?);
    }
    let a = UniPoly::from_coeffs(h.iter().map(|q| q.a().clone()).collect()).ok()?;
    let Some(rad) = h.iter().find(|q| !q.b().is_zero()) else {
        return real_cuts(&a);
    };
    if h.iter().any(|q| !q.b().is_zero() && q.d() != rad.d()) {
        return None;
    }
    let b = UniPoly::from_coeffs(h.iter().map(|q| q.b().clone()).collect()).ok()?;
    // Split off the rational polynomial first. Its zeros may belong
    // to unrelated fields and need appear only once.
    let g = a.checked_gcd(&b).ok()?;
    let mut roots = real_cuts(&g)?;
    let u = a.checked_div_rem(&g).ok()?.0;
    let v = b.checked_div_rem(&g).ok()?.0;
    let norm = search.radical_norm(&u, &v, &Rat::from_int(rad.d().clone()))?;
    for y in real_cuts(&norm)? {
        // At a zero of the norm, coprimality rules out u=v=0.
        // Equal signs identify the conjugate branch.
        if u.eval_surd(&y).ok()?.sign_real().ok()? != v.eval_surd(&y).ok()?.sign_real().ok()? {
            roots.push(y);
        }
    }
    sort_dedup_surds(roots)
}

/// Test a polynomial from one quadratic field at a point from another.
/// Horner's rule yields u + v sqrt(d) with u,v in the point's field.
pub(crate) fn fiber_zero(h: &[QuadSurd], y: &QuadSurd) -> Option<bool> {
    let mut u = QuadSurd::from_rat(&Rat::zero());
    let mut v = u.clone();
    let mut d = None;
    for c in h.iter().rev() {
        if !c.b().is_zero() && d.replace(c.d()).is_some_and(|e| e != c.d()) {
            return None;
        }
        u = u
            .checked_mul(y)
            .ok()?
            .checked_add(&QuadSurd::from_rat(c.a()))
            .ok()?;
        v = v
            .checked_mul(y)
            .ok()?
            .checked_add(&QuadSurd::from_rat(c.b()))
            .ok()?;
    }
    if v.is_zero() {
        return Some(u.is_zero());
    }
    if u.sign_real().ok()? == v.sign_real().ok()? {
        return Some(false);
    }
    let scale = QuadSurd::from_rat(&Rat::from_int(d?.clone()));
    Some(u.checked_pow(2).ok()? == v.checked_pow(2).ok()?.checked_mul(&scale).ok()?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::Unsupported;

    fn p(c: &[i64]) -> Result<UniPoly, Unsupported> {
        UniPoly::from_coeffs(c.iter().copied().map(Rat::from_i64).collect())
    }

    #[test]
    fn complete_cuts_ignore_multiplicity_and_include_each_quadratic_branch()
    -> Result<(), Unsupported> {
        let line = p(&[-1, 1_000_000_001])?;
        let square = line.checked_mul(&line)?;
        let biquad = p(&[6, 0, -5, 0, 1])?;
        let input = square.checked_mul(&biquad)?;
        let cuts = real_cuts(&input).ok_or(Unsupported::OutOfScope("missing_test_roots"))?;
        assert_eq!(cuts.len(), 5);
        assert!(
            cuts.windows(2)
                .all(|w| w[0].cmp_real(&w[1]) == Ok(Ordering::Less))
        );
        assert!(line.eval_surd(&cuts[2])?.is_zero());
        for v in cuts {
            assert!(input.eval_surd(&v)?.is_zero());
        }
        let scaled = input.checked_mul(&p(&[-3])?)?;
        assert_eq!(real_cuts(&scaled), real_cuts(&input));
        assert_eq!(real_cuts(&UniPoly::zero()), Some(vec![]));
        Ok(())
    }

    #[test]
    fn a_single_missed_real_root_prevents_completeness() -> Result<(), Unsupported> {
        let input = p(&[-1, 1])?.checked_mul(&p(&[-2, 0, 0, 1])?)?;
        let partial = extract_known_roots(&input);
        assert_eq!(partial, Some(vec![QuadSurd::from_rat(&Rat::one())]));
        assert!(real_cuts(&input).is_none());
        assert_eq!(real_cuts(&p(&[1, 0, 0, 0, 1])?), Some(vec![]));
        Ok(())
    }
}
