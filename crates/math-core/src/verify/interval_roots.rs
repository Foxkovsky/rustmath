//! Exact root extraction and surd bisection for interval scanning.

use core::cmp::Ordering;

use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::sturm;

pub(super) use crate::canon::interval::samples::{outer_above, outer_below};

pub(super) fn between(low: &QuadSurd, high: &QuadSurd) -> Option<QuadSurd> {
    exact_midpoint(low, high).or_else(|| crate::canon::interval::samples::between(low, high))
}

fn exact_midpoint(low: &QuadSurd, high: &QuadSurd) -> Option<QuadSurd> {
    let sum = low.checked_add(high).ok()?;
    let two = QuadSurd::from_rat(&Rat::from_i64(2));
    let middle = sum.checked_div(&two).ok()?;
    (compare(&middle, low)? == Ordering::Greater && compare(&middle, high)? == Ordering::Less)
        .then_some(middle)
}

pub(crate) fn compare_surds(left: &QuadSurd, right: &QuadSurd) -> Option<Ordering> {
    left.cmp_real(right).ok()
}
pub(crate) fn sorted_critical(mut values: Vec<QuadSurd>) -> Option<Vec<QuadSurd>> {
    for index in 1..values.len() {
        let mut current = index;
        while current > 0 {
            if compare_surds(&values[current - 1], &values[current])? != Ordering::Greater {
                break;
            }
            values.swap(current - 1, current);
            current -= 1;
        }
    }
    let mut distinct: Vec<QuadSurd> = Vec::with_capacity(values.len());
    for x in values {
        if let Some(last) = distinct.last() {
            match compare_surds(last, &x)? {
                Ordering::Less => {}
                Ordering::Equal => continue,
                Ordering::Greater => return None,
            }
        }
        distinct.push(x);
    }
    Some(distinct)
}

fn compare(left: &QuadSurd, right: &QuadSurd) -> Option<Ordering> {
    compare_surds(left, right)
}

/// Distinct real cuts of a polynomial, with an independent check of both
/// membership and completeness. Constant polynomials, including zero, have
/// constant sign everywhere and therefore contribute no cuts.
pub(crate) fn certified_cuts(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    if poly.degree().is_none_or(|d| d == 0) {
        return Some(Vec::new());
    }
    let expected = sturm::real_root_count(poly).ok()?;
    if expected == 0 {
        return Some(Vec::new());
    }
    complete(poly, roots_of(poly)?, expected)
}

fn complete(poly: &UniPoly, values: Vec<QuadSurd>, expected: usize) -> Option<Vec<QuadSurd>> {
    let sorted = sorted_critical(values)?;
    (sorted.len() == expected
        && sorted
            .iter()
            .all(|r| poly.eval_surd(r).is_ok_and(|v| v.is_zero())))
    .then_some(sorted)
}

pub(crate) fn roots_of(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    let degree = poly.degree()?;
    if degree == 0 {
        return Some(Vec::new());
    }
    if degree == 1 {
        let root = Rat::zero()
            .checked_sub(&poly.coeff(0))
            .ok()?
            .checked_div(&poly.coeff(1))
            .ok()?;
        return Some(vec![QuadSurd::from_rat(&root)]);
    }
    if degree > 2 {
        return higher_degree_roots(poly);
    }
    let a = poly.coeff(2);
    let b = poly.coeff(1);
    let c = poly.coeff(0);
    let four_ac = Rat::from_i64(4)
        .checked_mul(&a)
        .ok()?
        .checked_mul(&c)
        .ok()?;
    let discriminant = b.checked_mul(&b).ok()?.checked_sub(&four_ac).ok()?;
    if discriminant.is_negative() {
        return Some(Vec::new());
    }
    let root = QuadSurd::from_sqrt_rat(&discriminant).ok()?;
    let two_a = QuadSurd::from_rat(&a.checked_mul(&Rat::from_i64(2)).ok()?);
    let minus_b = QuadSurd::from_rat(&Rat::zero().checked_sub(&b).ok()?);
    let first = minus_b.checked_add(&root).ok()?.checked_div(&two_a).ok()?;
    if discriminant.is_zero() {
        return Some(vec![first]);
    }
    let second = minus_b.checked_sub(&root).ok()?.checked_div(&two_a).ok()?;
    Some(vec![first, second])
}
fn higher_degree_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    let count = sturm::real_root_count(poly).ok()?;
    if count == 0 {
        return Some(Vec::new());
    }
    let square_free = sturm::square_free_part(poly).ok()?;
    if square_free.degree()? <= 2 {
        return roots_of(&square_free);
    }
    let factors = rational_part(&square_free)?;
    let rem = factors.quotient;
    let mut found = factors
        .roots
        .iter()
        .map(|(r, _)| QuadSurd::from_rat(r))
        .collect::<Vec<_>>();
    match rem.degree()? {
        0 => {}
        1 | 2 => found.extend(roots_of(&rem)?),
        4 if rem.coeff(1).is_zero() && rem.coeff(3).is_zero() => {
            if let Some(biquad) = biquadratic_roots(&rem) {
                found.extend(biquad)
            }
        }
        4 => {
            if let Some(pal) = palindromic_quartic_roots(&rem) {
                found.extend(pal)
            }
        }
        _ => {}
    }
    complete(poly, found, count)
}

/// Solves palindromic (`a*x^4 + b*x^3 + c*x^2 + b*x + a = 0`, `s = +1`) and
/// anti-palindromic (`a*x^4 + b*x^3 + c*x^2 - b*x + a = 0`, `s = -1`) quartics
/// via `u = x + s/x` whenever `u` is rational, certifying completeness with Sturm.
fn palindromic_quartic_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    let (a, b, c, d, e) = (
        poly.coeff(4),
        poly.coeff(3),
        poly.coeff(2),
        poly.coeff(1),
        poly.coeff(0),
    );
    if a != e || a.is_zero() {
        return None;
    }
    let sign = if b == d {
        1i64
    } else if b == d.neg_val() {
        -1i64
    } else {
        return None;
    };
    let shift = Rat::from_i64(-2 * sign).checked_mul(&a).ok()?;
    let u_poly = UniPoly::from_coeffs(vec![c.checked_add(&shift).ok()?, b, a]).ok()?;
    let mut out = Vec::new();
    for u in roots_of(&u_poly)? {
        if !u.b().is_zero() {
            return None;
        }
        let quad =
            UniPoly::from_coeffs(vec![Rat::from_i64(sign), u.a().neg_val(), Rat::one()]).ok()?;
        out.extend(roots_of(&quad)?);
    }
    let out = sorted_critical(out)?;
    (out.len() == sturm::real_root_count(poly).ok()?).then_some(out)
}

fn biquadratic_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    let quad = UniPoly::from_coeffs(vec![poly.coeff(0), poly.coeff(2), poly.coeff(4)]).ok()?;
    let mut out = Vec::new();
    for t in roots_of(&quad)? {
        if t.sign_real().ok()? == Ordering::Less {
            continue;
        }
        if !t.b().is_zero() {
            return None;
        }
        if t.a().is_zero() {
            out.push(QuadSurd::from_rat(&Rat::zero()));
        } else {
            let root = QuadSurd::from_sqrt_rat(t.a()).ok()?;
            let neg = QuadSurd::from_rat(&Rat::zero()).checked_sub(&root).ok()?;
            out.push(root);
            out.push(neg);
        }
    }
    let out = sorted_critical(out)?;
    (out.len() == sturm::real_root_count(poly).ok()?).then_some(out)
}

pub(super) fn single_abs_empty(
    ctx: &super::obligations::VerificationContext<'_>,
    left: &crate::ast::Expr,
    right: &crate::ast::Expr,
    var: &crate::ast::SymbolId,
) -> bool {
    let Some(numer) = single_abs_branch_product(left, right, var) else {
        return false;
    };
    let Ok(count) = sturm::real_root_count(&numer) else {
        return false;
    };
    if count == 0 {
        return true;
    }
    roots_of(&numer).is_some_and(|roots| {
        roots.len() == count
            && roots.iter().all(|r| {
                super::interval_scan::in_intrinsic_domain(ctx, var, r) == Some(false)
                    || !super::interval_scan::holds_at(
                        ctx.original_problem,
                        var,
                        r,
                        crate::ast::RelOp::Eq,
                    )
            })
    })
}

pub(super) fn single_abs_arg(
    expr: &crate::ast::Expr,
    var: Option<&crate::ast::SymbolId>,
) -> Option<crate::ast::Expr> {
    let mut found = super::abs_branch_verify::collect_distinct_abs(expr, var, 1)?;
    (found.len() == 1).then(|| found.remove(0))
}

pub(super) fn replace_abs(
    expr: &crate::ast::Expr,
    target: &crate::ast::Expr,
    replacement: &crate::ast::Expr,
) -> crate::ast::Expr {
    super::abs_branch_verify::replace_abs(expr, target, replacement)
}

pub(super) fn single_abs_branch_product(
    left: &crate::ast::Expr,
    right: &crate::ast::Expr,
    var: &crate::ast::SymbolId,
) -> Option<UniPoly> {
    super::abs_branch_verify::multi_abs_branch_product(left, right, var)
}

/// Positive evidence only. A nonconstant quotient may still have real
/// roots. No caller may infer completeness from the candidate generator.
pub(super) struct RationalPart {
    pub(super) roots: Vec<(Rat, u32)>,
    pub(super) quotient: UniPoly,
}

pub(super) fn rational_part(p: &UniPoly) -> Option<RationalPart> {
    check_linear_factors(p, sturm::rational_points(p)?)
}

fn check_linear_factors(p: &UniPoly, roots: impl IntoIterator<Item = Rat>) -> Option<RationalPart> {
    if p.is_zero() {
        return None;
    }
    let mut quotient = p.clone();
    let mut verified = Vec::new();
    for q in roots {
        if !p.eval_rat(&q).ok()?.is_zero() {
            return None;
        }
        let linear = UniPoly::from_coeffs(vec![q.neg_val(), Rat::one()]).ok()?;
        let mut multiplicity = 0;
        while quotient.degree()? > 0 && quotient.eval_rat(&q).ok()?.is_zero() {
            let (next, r) = quotient.checked_div_rem(&linear).ok()?;
            if !r.is_zero() || next.degree()? >= quotient.degree()? {
                return None;
            }
            multiplicity += 1;
            quotient = next;
        }
        if multiplicity == 0 {
            return None;
        }
        verified.push((q, multiplicity));
    }
    Some(RationalPart {
        roots: verified,
        quotient,
    })
}

/// Recover proven points for callers which separately cover unresolved
/// factors or check a supplied list against an independent root count.
pub(super) fn known_cuts(p: &UniPoly) -> Option<Vec<QuadSurd>> {
    if let Some(all) = certified_cuts(p) {
        return Some(all);
    }
    let part = rational_part(p)?;
    let mut cuts: Vec<_> = part
        .roots
        .iter()
        .map(|(r, _)| QuadSurd::from_rat(r))
        .collect();
    if part.quotient.degree()? <= 2 {
        cuts.extend(certified_cuts(&part.quotient)?);
    }
    sorted_critical(cuts)
}

/// Reconstruct coefficients from highest degree down, then verify every
/// coefficient by squaring. Independent of the search decomposition.
pub(super) fn exact_poly_sqrt(p: &UniPoly) -> Option<UniPoly> {
    if p.is_zero() {
        return Some(UniPoly::zero());
    }
    let deg = p.degree()?;
    if deg % 2 != 0 {
        return None;
    }
    let half = deg / 2;
    let lead_sq = p.coeff(deg).checked_exact_sqrt().ok()??;
    let mut q = vec![Rat::zero(); half + 1];
    q[half] = lead_sq.clone();
    let two_lead = lead_sq.checked_mul(&Rat::from_i64(2)).ok()?;
    for k in (0..half).rev() {
        let mut rem = p.coeff(k + half);
        for j in (k + 1)..half {
            let prod = q[j].checked_mul(&q[k + half - j]).ok()?;
            rem = rem.checked_sub(&prod).ok()?;
        }
        q[k] = rem.checked_div(&two_lead).ok()?;
    }
    let cand = UniPoly::from_coeffs(q).ok()?;
    (cand.checked_mul(&cand).ok()? == *p).then_some(cand)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::Unsupported;

    fn p(c: &[i64]) -> Result<UniPoly, Unsupported> {
        UniPoly::from_coeffs(c.iter().copied().map(Rat::from_i64).collect())
    }

    #[test]
    fn search_multiplicities_and_omissions_are_never_evidence() -> Result<(), Unsupported> {
        let residual = p(&[1, 0, 0, 0, 1])?;
        let source = residual.checked_mul(&p(&[2, -3, 0, 1])?)?;
        let a = Rat::one();
        let b = Rat::from_i64(-2);
        let count = sturm::real_root_count(&source)?;
        let qr = |x: &Rat| QuadSurd::from_rat(x);
        let check = |v: Vec<Rat>| check_linear_factors(&source, v);
        let good =
            check(vec![a.clone(), b.clone()]).ok_or(Unsupported::OutOfScope("test_failed"))?;
        assert_eq!(good.roots, [(a.clone(), 2), (b.clone(), 1)]);
        assert_eq!(good.quotient, residual);
        assert!(check(vec![a.clone(), a.clone()]).is_none());
        assert!(check(vec![b.clone(), Rat::from_i64(99)]).is_none());
        let omitted = check(vec![a.clone()]).ok_or(Unsupported::OutOfScope("test_failed"))?;
        assert!(omitted.quotient.eval_rat(&b)?.is_zero());
        for v in [
            vec![],
            vec![qr(&a)],
            vec![qr(&a), qr(&a)],
            vec![qr(&a), qr(&Rat::zero())],
        ] {
            assert!(complete(&source, v, count).is_none());
        }
        let expected = vec![qr(&b), qr(&a)];
        assert_eq!(complete(&source, expected.clone(), count), Some(expected));
        assert!(check_linear_factors(&UniPoly::zero(), vec![]).is_none());
        Ok(())
    }

    #[test]
    fn checked_part_retains_denominators_beyond_old_divisor_limits() -> Result<(), Unsupported> {
        let p = p(&[-1, 1_000_000_001, -1, 1_000_000_001])?;
        let roots = certified_cuts(&p).ok_or(Unsupported::OutOfScope("test_failed"))?;
        assert_eq!(roots.len(), 1);
        assert!(p.eval_surd(&roots[0])?.is_zero());
        Ok(())
    }
    #[test]
    fn sturm_grid_never_double_counts_a_split_point() -> Result<(), Unsupported> {
        let polynomial = p(&[0, -6, 0, 6])?
            .checked_mul(&p(&[-3, 2])?)?
            .checked_mul(&p(&[-2, 0, 1])?)?;
        let expected = vec![
            Rat::from_i64(-1),
            Rat::zero(),
            Rat::one(),
            Rat::from_i64(3)
                .checked_div(&Rat::from_i64(2))
                .map_err(|_| Unsupported::OutOfScope("test_failed"))?,
        ];
        assert_eq!(sturm::rational_points(&polynomial), Some(expected.clone()));
        let repeated = polynomial.checked_mul(&p(&[1, 2, 1])?)?;
        assert_eq!(sturm::rational_points(&repeated), Some(expected));
        assert_eq!(
            sturm::rational_points(&p(&[0, 0, -1])?),
            Some(vec![Rat::zero()])
        );
        assert_eq!(sturm::rational_points(&p(&[2])?), Some(vec![]));
        assert!(sturm::rational_points(&UniPoly::zero()).is_none());
        Ok(())
    }
}
