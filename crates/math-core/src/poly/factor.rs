//! Exact univariate factorization over `Q` with budgeted rational-root search
//! and exact biquadratic/cube-pattern splittings.
use super::algebra_bridge::{algebra_error, lift_poly, lower_number, lower_poly};
use super::factor_split::split_special;
use super::unipoly::UniPoly;
use crate::ast::{Expr, SymbolId, Unsupported};
use crate::canon::{
    QuadSurd,
    eval::{exact_nth_root_rat, rat_to_expr},
};
use crate::num::Rat;
use math_algebra::Budget;
/// One monic factor and its multiplicity.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Factor {
    /// Monic factor of degree at least one.
    pub poly: UniPoly,
    pub multiplicity: u32,
}
/// Complete factorization `content * prod(factor^multiplicity)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Factorization {
    /// Leading coefficient stripped from the input.
    pub content: Rat,
    /// Deterministically sorted monic factors.
    pub factors: Vec<Factor>,
}
fn count(value: usize) -> Result<u32, Unsupported> {
    u32::try_from(value).map_err(|_| Unsupported::OutOfScope("factor_budget_exceeded"))
}

pub(crate) fn exact_poly_sqrt(p: &UniPoly) -> Option<UniPoly> {
    let b = &mut Budget::default();
    let root = lift_poly(p, b).ok()?.exact_sqrt(b).ok()??;
    lower_poly(&root).ok()
}

/// Monic square-free components sorted by degree and coefficients.
pub fn square_free_decomposition(p: &UniPoly) -> Result<Vec<Factor>, Unsupported> {
    if p.is_zero() {
        return Ok(vec![]);
    }
    let b = &mut Budget::default();
    let mut factors = Vec::new();
    for (layer, power) in lift_poly(p, b)?
        .square_free_layers(b)
        .map_err(algebra_error)?
    {
        factors.push(Factor {
            poly: lower_poly(&layer)?,
            multiplicity: count(power)?,
        });
    }
    Ok(sort_and_coalesce(factors))
}
/// Returns all rational roots with their exact multiplicities.
pub fn rational_roots(p: &UniPoly) -> Result<Vec<(Rat, u32)>, Unsupported> {
    rational_roots_and_quotient(p).map(|(roots, _)| roots)
}
/// Factors a polynomial into a content and sorted monic factors.
pub fn factor_unipoly(p: &UniPoly) -> Result<Factorization, Unsupported> {
    let content = p.coeffs().last().cloned().unwrap_or_else(Rat::zero);
    if content.is_zero() {
        return Ok(Factorization {
            content: Rat::zero(),
            factors: Vec::new(),
        });
    }
    let monic = p.monic()?;
    let mut factors = Vec::new();
    for component in square_free_decomposition(&monic)? {
        for factor in factor_square_free_component(&component.poly)? {
            let multiplicity = factor
                .multiplicity
                .checked_mul(component.multiplicity)
                .ok_or(Unsupported::OutOfScope("factor_budget_exceeded"))?;
            factors.push(Factor {
                poly: factor.poly,
                multiplicity,
            });
        }
    }
    Ok(Factorization {
        content,
        factors: sort_and_coalesce(factors),
    })
}
/// Renders a factorization as a product expression in `var`.
pub fn factorization_to_expr(f: &Factorization, var: &SymbolId) -> Expr {
    if f.content.is_zero() {
        return Expr::int(0);
    }
    let mut factors = Vec::new();
    if !f.content.is_one() {
        factors.push(rat_to_expr(&f.content));
    }
    for factor in &f.factors {
        let base = factor.poly.to_expr(var);
        factors.push(if factor.multiplicity == 1 {
            base
        } else {
            Expr::pow(base, Expr::int(i64::from(factor.multiplicity)))
        });
    }
    match factors.len() {
        0 => Expr::int(1),
        1 => factors.into_iter().next().unwrap_or_else(|| Expr::int(1)),
        _ => Expr::mul(factors),
    }
}
fn factor_square_free_component(p: &UniPoly) -> Result<Vec<Factor>, Unsupported> {
    let (roots, remaining) = rational_roots_and_quotient(p)?;
    let mut factors = Vec::with_capacity(roots.len().saturating_add(1));
    for (root, multiplicity) in roots {
        factors.push(Factor {
            poly: linear_factor(&root)?,
            multiplicity,
        });
    }
    factors.extend(split_special(remaining)?);
    Ok(factors)
}
fn rational_roots_and_quotient(p: &UniPoly) -> Result<(Vec<(Rat, u32)>, UniPoly), Unsupported> {
    if p.is_zero() {
        return Ok((vec![], p.clone()));
    }
    let b = &mut Budget::default();
    let split = lift_poly(p, b)?.split_rational(b).map_err(algebra_error)?;
    let mut roots = Vec::with_capacity(split.roots.len());
    for (q, n) in split.roots {
        roots.push((lower_number(&q)?, count(n)?));
    }
    Ok((roots, lower_poly(&split.cofactor)?))
}
fn linear_factor(root: &Rat) -> Result<UniPoly, Unsupported> {
    UniPoly::from_coeffs(vec![root.neg_val(), Rat::one()])
}
fn sort_and_coalesce(mut factors: Vec<Factor>) -> Vec<Factor> {
    factors.sort_by(|left, right| {
        left.poly
            .degree()
            .cmp(&right.poly.degree())
            .then_with(|| left.poly.coeffs().cmp(right.poly.coeffs()))
    });
    let mut merged: Vec<Factor> = Vec::new();
    for factor in factors {
        match merged.last_mut() {
            Some(last) if last.poly == factor.poly => {
                last.multiplicity = last.multiplicity.saturating_add(factor.multiplicity);
            }
            _ => merged.push(factor),
        }
    }
    merged
}

/// All real roots of a positive power, when representable by one radical.
/// A missing representation is distinct from an empty real root set.
pub(crate) fn real_power_roots(q: &QuadSurd, n: u32) -> Option<Vec<QuadSurd>> {
    if n == 0 {
        return None;
    }
    if q.is_zero() || n == 1 {
        return Some(vec![q.clone()]);
    }
    if n.is_multiple_of(2) && q.sign_real().ok()?.is_lt() {
        return Some(vec![]);
    }
    let mut m = n;
    let mut a = q.clone();
    while m.is_multiple_of(2) {
        a = a.principal_sqrt()?;
        m /= 2;
    }
    let root = if m == 1 {
        a
    } else if a.b().is_zero() {
        QuadSurd::from_rat(&exact_nth_root_rat(a.a(), m).ok()??)
    } else {
        odd_root(&a, m)?
    };
    if root.checked_pow(n).ok()? != *q {
        return None;
    }
    if n.is_multiple_of(2) {
        let neg = QuadSurd::from_rat(&Rat::zero()).checked_sub(&root).ok()?;
        Some(vec![neg, root])
    } else {
        Some(vec![root])
    }
}

/// For conjugate roots r and s, the norm p = r s is rational.
/// Their power sums obey T_k = (r+s) T_(k-1) - p T_(k-2).
/// Only rational traces are needed since a nonrational power already
/// determines the quadratic field of any representable root.
fn odd_root(q: &QuadSurd, n: u32) -> Option<QuadSurd> {
    let d = Rat::from_int(q.d().clone());
    let norm = q
        .a()
        .checked_pow(2)
        .ok()?
        .checked_sub(&q.b().checked_pow(2).ok()?.checked_mul(&d).ok()?)
        .ok()?;
    let p = exact_nth_root_rat(&norm, n).ok()??;
    let two = Rat::from_i64(2);
    let var = UniPoly::from_coeffs(vec![Rat::zero(), Rat::one()]).ok()?;
    let (mut prev, mut cur) = (UniPoly::constant(two.clone()), var.clone());
    for _ in 2..=n {
        let next = var
            .checked_mul(&cur)
            .ok()?
            .checked_sub(&prev.checked_scale(&p).ok()?)
            .ok()?;
        (prev, cur) = (cur, next);
    }
    let traces = cur
        .checked_sub(&UniPoly::constant(q.a().checked_mul(&two).ok()?))
        .ok()?;
    for (s, _) in rational_roots(&traces).ok()? {
        let u = s.checked_div(&two).ok()?;
        let square = u
            .checked_pow(2)
            .ok()?
            .checked_sub(&p)
            .ok()?
            .checked_div(&d)
            .ok()?;
        if square.is_negative() {
            continue;
        }
        let Some(v) = square.checked_exact_sqrt().ok()? else {
            continue;
        };
        // Odd powers preserve the order of the two real embeddings.
        let v = if q.b().is_negative() { v.neg_val() } else { v };
        let r = QuadSurd::new(u, v, q.d().clone()).ok()?;
        if r.checked_pow(n).ok()? == *q {
            return Some(r);
        }
    }
    None
}

#[cfg(test)]
mod scale_tests {
    use super::{QuadSurd, Rat, real_power_roots};
    use crate::{ast::Unsupported, num::Int};

    fn quadratic(a: i64, b: i64, d: i64) -> Result<QuadSurd, Unsupported> {
        QuadSurd::new(Rat::from_i64(a), Rat::from_i64(b), Int::from_i64(d))
    }

    #[test]
    fn rational_traces_recover_odd_roots_of_either_sign() -> Result<(), Unsupported> {
        let q = quadratic(1, -1, 2)?;
        for (n, value) in [(3, quadratic(7, -5, 2)?), (7, quadratic(239, -169, 2)?)] {
            assert_eq!(real_power_roots(&value, n), Some(vec![q.clone()]));
        }
        for d in [2, 3, 5, 6, 7, 10] {
            for a in -2..=2 {
                for b in [-2, -1, 1, 2] {
                    let root = quadratic(a, b, d)?;
                    for n in [3, 5, 7] {
                        let power = root.checked_pow(n)?;
                        assert_eq!(real_power_roots(&power, n), Some(vec![root.clone()]));
                    }
                }
            }
        }
        Ok(())
    }

    #[test]
    fn even_real_scales_are_distinct_from_unrepresentable_roots() -> Result<(), Unsupported> {
        let neg = quadratic(1, -1, 2)?;
        let zero = QuadSurd::from_rat(&Rat::zero());
        assert_eq!(real_power_roots(&neg, 8), Some(vec![]));
        assert_eq!(real_power_roots(&zero, 8), Some(vec![zero]));
        assert_eq!(real_power_roots(&quadratic(2, 1, 3)?, 2), None);
        assert_eq!(
            real_power_roots(&QuadSurd::from_rat(&Rat::from_i64(2)), 3),
            None
        );
        assert_eq!(
            real_power_roots(&QuadSurd::from_rat(&Rat::from_i64(16)), 8),
            Some(vec![quadratic(0, -1, 2)?, quadratic(0, 1, 2)?])
        );
        let den = QuadSurd::from_rat(&Rat::from_i64(3));
        let pos = quadratic(1, 1, 2)?.checked_div(&den)?;
        let other = quadratic(-1, -1, 2)?.checked_div(&den)?;
        let value = quadratic(577, 408, 2)?.checked_div(&den.checked_pow(8)?)?;
        assert_eq!(real_power_roots(&value, 8), Some(vec![other, pos]));
        Ok(())
    }
}
