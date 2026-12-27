//! Symbolic surd sign, coefficient and root certificates.

use std::collections::BTreeMap;

use crate::ast::{Domain, Expr, RelOp, Root, SymbolId, Unsupported, VerifyFailure};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::sym_surd::{Sign, SymQuadSurd, atom_sign, negate, poly_of, root_satisfies_domain};

pub(crate) fn sign_of(domain: &Domain, poly: &MultiPoly) -> Option<Sign> {
    if poly.is_zero() {
        return Some(Sign::Zero);
    }
    if let Some(value) = poly.as_constant() {
        return Some(if value.is_positive() {
            Sign::Positive
        } else {
            Sign::Negative
        });
    }
    let mut best: Option<Sign> = atom_sign(poly);
    if matches!(best, Some(Sign::Zero | Sign::Positive | Sign::Negative)) {
        return best;
    }
    if domain.base_set == crate::ast::BaseSet::Real
        && let Some(sign) = super::sym_surd_higher::definite_even_sign(domain, poly)
    {
        return Some(sign);
    }
    use crate::ast::Constraint as C;
    for constraint in &domain.constraints {
        let (expr, base) = match constraint {
            C::Zero(e) => (e, Sign::Zero),
            C::NonZero(e) => (e, Sign::NonZero),
            C::Positive(e) => (e, Sign::Positive),
            C::NonNegative(e) => (e, Sign::NonNegative),
            C::Negative(e) => (e, Sign::Negative),
        };
        let Some(known) = poly_of(expr) else { continue };
        let derived = if known == *poly {
            Some(base)
        } else if let Ok(Some(q)) = poly.exact_div_by(&known) {
            if base == Sign::Zero {
                Some(Sign::Zero)
            } else if let Some(scale) = atom_sign(&q) {
                Some(if scale == Sign::Negative {
                    negate(base)
                } else {
                    base
                })
            } else if matches!(base, Sign::NonZero | Sign::Positive | Sign::Negative)
                && let Ok(Some(rem)) = q.exact_div_by(&known)
                && let Some(scale @ (Sign::Positive | Sign::Negative)) = atom_sign(&rem)
            {
                Some(scale)
            } else {
                None
            }
        } else {
            None
        };
        if let Some(next) = derived {
            best = Some(merge_sign(best, next));
        }
    }
    best.or_else(|| super::sym_surd_higher::product_sign(domain, poly))
        .or_else(|| super::zero_simplify::sign_under_linear_zeros(domain, poly))
}

fn merge_sign(best: Option<Sign>, next: Sign) -> Sign {
    match (best, next) {
        (Some(Sign::NonNegative), Sign::NonZero) | (Some(Sign::NonZero), Sign::NonNegative) => {
            Sign::Positive
        }
        (Some(Sign::NonPositive), Sign::NonZero) | (Some(Sign::NonZero), Sign::NonPositive) => {
            Sign::Negative
        }
        (Some(prev @ (Sign::Zero | Sign::Positive | Sign::Negative)), _) => prev,
        (_, strong @ (Sign::Zero | Sign::Positive | Sign::Negative)) => strong,
        (Some(prev), _) => prev,
        (None, s) => s,
    }
}
pub(crate) fn nonzero(domain: &Domain, poly: &MultiPoly) -> bool {
    if poly.is_zero() {
        return false;
    }
    if matches!(
        sign_of(domain, poly),
        Some(Sign::Positive | Sign::Negative | Sign::NonZero)
    ) || super::zero_simplify::nonzero_under_linear_zeros(domain, poly)
        || (domain.base_set == crate::ast::BaseSet::Real
            && super::sturm::poly_has_no_real_roots(poly))
    {
        return true;
    }
    let rem = unproven_factor(poly, &nonzero_guards(domain));
    rem.as_constant().is_some_and(|c| !c.is_zero())
        || (rem != *poly
            && (super::zero_simplify::nonzero_under_linear_zeros(domain, &rem)
                || matches!(
                    sign_of(domain, &rem),
                    Some(Sign::Positive | Sign::Negative | Sign::NonZero)
                )))
}

pub(super) fn nonzero_guards(domain: &Domain) -> Vec<MultiPoly> {
    use crate::ast::Constraint;
    let mut known = Vec::new();
    for constraint in &domain.constraints {
        let (Constraint::NonZero(e) | Constraint::Positive(e) | Constraint::Negative(e)) =
            constraint
        else {
            continue;
        };
        if let Some(p) = poly_of(e) {
            known.push(p);
        } else if let Ok(Some((n, d))) = crate::poly::rational::extract_multivar_rational(e) {
            // An asserted nonzero fraction requires both numerator and
            // denominator, including poles lost in an algebraic simplification.
            known.extend([n, d]);
        }
    }
    known.retain(|p| !p.is_zero() && p.as_constant().is_none());
    known
}

/// Remove only factors certified nonzero by the given polynomial guards.
/// A target can share different proper divisors with several guards, e.g.
/// x(x+1) and x(x-1) together certify x^2-1. A proposed GCD is merely a
/// witness: both exact divisions must succeed before removing anything.
pub(super) fn unproven_factor(poly: &MultiPoly, knowns: &[MultiPoly]) -> MultiPoly {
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
    let g = crate::poly::mgcd::poly_gcd_pair(&a, &b).ok()?;
    if g.is_zero() || g.as_constant().is_some() {
        return None;
    }
    guard.exact_div(&g).ok()??;
    target.exact_div(&g).ok()?
}

pub(crate) fn coeff(coeffs: &BTreeMap<u32, MultiPoly>, degree: u32) -> MultiPoly {
    coeffs.get(&degree).cloned().unwrap_or_else(MultiPoly::zero)
}
pub(crate) fn discriminant(
    a: &MultiPoly,
    b: &MultiPoly,
    c: &MultiPoly,
) -> Result<MultiPoly, Unsupported> {
    let square = b.checked_mul(b)?;
    let product = a.checked_mul(c)?;
    let four_ac = MultiPoly::constant(Rat::from_i64(4)).checked_mul(&product)?;
    square.checked_sub(&four_ac)
}
pub(crate) fn equation_coeffs(problem: &Expr, var: &SymbolId) -> Option<BTreeMap<u32, MultiPoly>> {
    let Expr::Rel(RelOp::Eq, left, right) = problem else {
        return None;
    };
    if let Some(poly) = poly_of(&difference(left, right)) {
        return Some(poly.coeffs_in(var));
    }
    super::sym_surd_higher::reduced_rational_coeffs(left, right, var).or_else(|| {
        coeffs_from_numerator(&super::rational_eval::residual_numerator(left, right)?, var)
    })
}

fn coeffs_from_numerator(
    poly: &super::eval::Polynomial,
    var: &SymbolId,
) -> Option<BTreeMap<u32, MultiPoly>> {
    let mut out: BTreeMap<u32, MultiPoly> = BTreeMap::new();
    for (monomial, coefficient) in poly {
        if !coefficient.b().is_zero() {
            return None;
        }
        let mut term = MultiPoly::constant(coefficient.a().clone());
        let mut power = 0_u32;
        for (symbol, exponent) in monomial {
            let exponent = u32::try_from(*exponent).ok()?;
            if symbol == var {
                power = exponent;
            } else {
                term = term
                    .checked_mul(&MultiPoly::var(symbol.clone()).checked_pow(exponent).ok()?)
                    .ok()?;
            }
        }
        let combined = match out.get(&power) {
            Some(existing) => existing.checked_add(&term).ok()?,
            None => term,
        };
        out.insert(power, combined);
    }
    Some(out)
}
pub(crate) fn inequality_coeffs(
    problem: &Expr,
    var: &SymbolId,
) -> Option<(RelOp, BTreeMap<u32, MultiPoly>)> {
    let Expr::Rel(op, left, right) = problem else {
        return None;
    };
    Some((*op, poly_of(&difference(left, right))?.coeffs_in(var)))
}
pub(crate) fn zero_constraints(domain: &Domain) -> Vec<MultiPoly> {
    let mut zeros = domain
        .constraints
        .iter()
        .filter_map(|constraint| match constraint {
            crate::ast::Constraint::Zero(expr) => poly_of(expr),
            _ => None,
        })
        .collect::<Vec<_>>();
    let derived = zeros
        .iter()
        .filter_map(|poly| single_remaining_factor(domain, poly))
        .collect::<Vec<_>>();
    if domain.base_set == crate::ast::BaseSet::Real {
        let pure = zeros
            .iter()
            .filter(|z| z.even_form_sign().is_some())
            .flat_map(|z| {
                z.terms()
                    .keys()
                    .filter(|m| m.len() == 1)
                    .flat_map(|m| m.keys())
            })
            .cloned()
            .collect::<std::collections::BTreeSet<_>>();
        zeros.extend(pure.into_iter().map(MultiPoly::var));
    }
    zeros.extend(derived);
    zeros
}

/// From `factor * known_nonzero = 0` derive the remaining factor is zero.
fn single_remaining_factor(domain: &Domain, poly: &MultiPoly) -> Option<MultiPoly> {
    let mut terms = poly.terms().iter();
    let (monomial, coefficient) = terms.next()?;
    if terms.next().is_some() || coefficient.is_zero() {
        return None;
    }
    let mut unknown = Vec::new();
    for var in monomial.keys() {
        let atom = MultiPoly::var(var.clone());
        if !matches!(
            sign_of(domain, &atom),
            Some(Sign::Positive | Sign::Negative | Sign::NonZero)
        ) {
            unknown.push(var.clone());
        }
    }
    let [remaining] = unknown.as_slice() else {
        return None;
    };
    Some(MultiPoly::var(remaining.clone()))
}
pub(crate) fn sym_expr(expr: &Expr) -> Option<SymQuadSurd> {
    SymQuadSurd::from_expr(expr).ok().flatten()
}
pub(crate) fn sym_of(poly: &MultiPoly) -> SymQuadSurd {
    SymQuadSurd::from_poly(poly.clone())
}
pub(crate) fn residual_at(
    coeffs: &BTreeMap<u32, MultiPoly>,
    point: &SymQuadSurd,
) -> Result<SymQuadSurd, Unsupported> {
    let degree = *coeffs.keys().next_back().unwrap_or(&0);
    let mut value = SymQuadSurd::zero();
    for current in (0..=degree).rev() {
        value = value.checked_mul(point)?;
        if let Some(poly) = coeffs.get(&current) {
            value = value.checked_add(&SymQuadSurd::from_poly(poly.clone()))?;
        }
    }
    Ok(value)
}

pub(crate) fn check_roots(
    problem: &Expr,
    domain: &Domain,
    var: &SymbolId,
    roots: &[Root],
) -> Option<VerifyFailure> {
    roots_inner(problem, domain, var, roots).err()
}
fn roots_inner(
    problem: &Expr,
    domain: &Domain,
    var: &SymbolId,
    roots: &[Root],
) -> Result<(), VerifyFailure> {
    let coeffs = equation_coeffs(problem, var).ok_or(VerifyFailure::NonZeroResidual)?;
    let degree = *coeffs.keys().next_back().unwrap_or(&0);
    if degree > 6 {
        return Err(VerifyFailure::NonZeroResidual);
    }
    if roots.len() > degree as usize
        || roots
            .iter()
            .any(|r| r.multiplicity == 0 || u32::from(r.multiplicity) > degree)
    {
        return Err(VerifyFailure::VietaMismatch);
    }
    let zeros = zero_constraints(domain);
    let mut values = Vec::new();
    for root in roots {
        if super::sym_surd_higher::has_negative_radicand(&root.expr, domain)
            || !root_satisfies_domain(domain, var, &root.expr)
        {
            return Err(VerifyFailure::InvalidRoot(root.expr.clone()));
        }
        let value =
            sym_expr(&root.expr).ok_or_else(|| VerifyFailure::InvalidRoot(root.expr.clone()))?;
        let residual = residual_at(&coeffs, &value).map_err(|_| VerifyFailure::NonZeroResidual)?;
        if !residual.is_zero_mod(&zeros).unwrap_or(false) {
            return Err(VerifyFailure::NonZeroResidual);
        }
        for _ in 0..root.multiplicity {
            values.push(value.clone());
        }
    }
    match degree {
        1 if values.len() == 1 && roots.len() == 1 && roots[0].multiplicity == 1 => {
            if nonzero(domain, &coeff(&coeffs, 1)) {
                Ok(())
            } else {
                Err(VerifyFailure::NonZeroResidual)
            }
        }
        2 => quadratic_certificate(problem, domain, var, &coeffs, roots, &values, &zeros),
        3..=6 => super::sym_surd_poly::check_higher_roots(domain, &coeffs, roots, &values, &zeros),
        _ => Err(VerifyFailure::VietaMismatch),
    }
}
fn quadratic_certificate(
    problem: &Expr,
    domain: &Domain,
    var: &SymbolId,
    coeffs: &BTreeMap<u32, MultiPoly>,
    roots: &[Root],
    values: &[SymQuadSurd],
    zeros: &[MultiPoly],
) -> Result<(), VerifyFailure> {
    let (a, b, c) = (coeff(coeffs, 2), coeff(coeffs, 1), coeff(coeffs, 0));
    if !param_nonzero(domain, &a) {
        return Err(VerifyFailure::NonZeroResidual);
    }
    if roots.len() == 1
        && roots[0].multiplicity == 1
        && values.len() == 1
        && super::sym_surd_higher::partner_hits_pole(
            problem, domain, var, &a, &b, &values[0], zeros,
        )
    {
        return Ok(());
    }
    let total = roots
        .iter()
        .map(|root| u32::from(root.multiplicity))
        .sum::<u32>();
    let disc = discriminant(&a, &b, &c).map_err(|_| VerifyFailure::NonZeroResidual)?;
    let sign = if c.is_zero() && domain.base_set == crate::ast::BaseSet::Real {
        match sign_of(domain, &b) {
            Some(Sign::Zero) => Some(Sign::Zero),
            Some(Sign::NonZero | Sign::Positive | Sign::Negative) => Some(Sign::Positive),
            _ => param_sign(domain, &disc),
        }
    } else {
        param_sign(domain, &disc)
    };
    match sign {
        Some(Sign::Positive) => {
            let distinct = !args_same(values, values.first());
            (total == 2 && values.len() == 2 && distinct && vieta(&a, &b, &c, values))
                .then_some(())
                .ok_or(VerifyFailure::VietaMismatch)
        }
        Some(Sign::Zero) => {
            let two_a = sym_of(&a).checked_mul(&sym_of(&MultiPoly::constant(Rat::from_i64(2))));
            let expected = two_a.ok().and_then(|d| {
                sym_of(&b)
                    .checked_neg()
                    .and_then(|v| v.checked_div(&d))
                    .ok()
            });
            let double_root = roots.len() == 1 && roots[0].multiplicity == 2;
            (total == 2 && double_root && values.len() == 2 && args_same(values, expected.as_ref()))
                .then_some(())
                .ok_or(VerifyFailure::VietaMismatch)
        }
        _ => Err(VerifyFailure::VietaMismatch),
    }
}
fn args_same(values: &[SymQuadSurd], expected: Option<&SymQuadSurd>) -> bool {
    let (Some(first), Some(second), Some(expected)) = (values.first(), values.get(1), expected)
    else {
        return false;
    };
    matches!((first.checked_sub(second), first.checked_sub(expected)), (Ok(a), Ok(b)) if a.is_zero() && b.is_zero())
}
fn vieta(a: &MultiPoly, b: &MultiPoly, c: &MultiPoly, values: &[SymQuadSurd]) -> bool {
    let (Ok(sum), Ok(product)) = (
        values[0].checked_add(&values[1]),
        values[0].checked_mul(&values[1]),
    ) else {
        return false;
    };
    let expected_sum = sym_of(b)
        .checked_neg()
        .and_then(|v| v.checked_div(&sym_of(a)));
    let expected_product = sym_of(c).checked_div(&sym_of(a));
    let (Ok(s), Ok(p)) = (expected_sum, expected_product) else {
        return false;
    };
    matches!((sum.checked_sub(&s), product.checked_sub(&p)), (Ok(ds), Ok(dp)) if ds.is_zero() && dp.is_zero())
}

/// A parameter leaf can use exact interval evidence in addition to
/// direct signs. This evidence is scoped to the current branch.
pub(super) fn param_sign(domain: &Domain, poly: &MultiPoly) -> Option<Sign> {
    let quick = sign_of(domain, poly);
    if matches!(quick, Some(Sign::Zero | Sign::Negative | Sign::Positive))
        || domain.constraints.is_empty()
    {
        return quick;
    }
    super::sym_surd_interval::sign_under_domain_ineqs(domain, poly)
        .map_or(quick, |sign| Some(merge_sign(quick, sign)))
}

pub(super) fn param_nonzero(domain: &Domain, poly: &MultiPoly) -> bool {
    nonzero(domain, poly)
        || matches!(
            super::sym_surd_interval::sign_under_domain_ineqs(domain, poly),
            Some(Sign::Positive | Sign::Negative | Sign::NonZero)
        )
}

fn difference(left: &Expr, right: &Expr) -> Expr {
    Expr::add(vec![
        left.clone(),
        Expr::mul(vec![Expr::int(-1), right.clone()]),
    ])
}
#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
#[path = "sym_surd_check_tests.rs"]
mod tests;
