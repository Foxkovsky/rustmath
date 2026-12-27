//! Exact univariate factorization over `Q` with budgeted rational-root search
//! and exact biquadratic/cube-pattern splittings.
use super::factor_split::split_special;
use super::unipoly::UniPoly;
use crate::ast::{Expr, SymbolId, Unsupported};
use crate::canon::eval::{rat_to_expr, to_unsupported};
use crate::num::{Int, Rat};
use math_algebra::{Budget, Poly, Q};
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
// Conversion at the old expression boundary preserves arbitrary precision.
// The common polynomial implementation owns search and multiplicities.
fn lift(p: &UniPoly, b: &mut Budget) -> Result<Poly, Unsupported> {
    let mut coefficients = Vec::with_capacity(p.coeffs().len());
    for r in p.coeffs() {
        let n = r.numer();
        let d = r.denom();
        let q = if let (Some(a), Some(c)) = (n.to_i64(), d.to_i64()) {
            Q::ratio(a, c)
        } else {
            let a = Q::decimal(&n.to_string(), b).map_err(algebra_error)?;
            let c = Q::decimal(&d.to_string(), b).map_err(algebra_error)?;
            a.div(&c, b)
        };
        coefficients.push(q.map_err(algebra_error)?);
    }
    Ok(Poly::from_coefficients(coefficients))
}

fn lower_number(q: &Q) -> Result<Rat, Unsupported> {
    if let Some(i) = q.integer() {
        return Ok(Rat::from_i64(i));
    }
    let n = Int::parse_decimal(&q.numerator()).map_err(to_unsupported)?;
    let d = Int::parse_decimal(&q.denominator()).map_err(to_unsupported)?;
    Rat::new(n, d).map_err(to_unsupported)
}

fn lower(p: &Poly) -> Result<UniPoly, Unsupported> {
    UniPoly::from_coeffs(
        p.coefficients()
            .iter()
            .map(lower_number)
            .collect::<Result<_, _>>()?,
    )
}

fn algebra_error(e: math_algebra::Error) -> Unsupported {
    match e {
        math_algebra::Error::Resource(_) => Unsupported::OutOfScope("factor_budget_exceeded"),
        _ => Unsupported::OutOfScope("factor_internal_error"),
    }
}

fn count(value: usize) -> Result<u32, Unsupported> {
    u32::try_from(value).map_err(|_| Unsupported::OutOfScope("factor_budget_exceeded"))
}

pub(crate) fn exact_poly_sqrt(p: &UniPoly) -> Option<UniPoly> {
    let b = &mut Budget::default();
    let root = lift(p, b).ok()?.exact_sqrt(b).ok()??;
    lower(&root).ok()
}

/// Monic square-free components sorted by degree and coefficients.
pub fn square_free_decomposition(p: &UniPoly) -> Result<Vec<Factor>, Unsupported> {
    if p.is_zero() {
        return Ok(vec![]);
    }
    let b = &mut Budget::default();
    let mut factors = Vec::new();
    for (layer, power) in lift(p, b)?.square_free_layers(b).map_err(algebra_error)? {
        factors.push(Factor {
            poly: lower(&layer)?,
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
    let split = lift(p, b)?.split_rational(b).map_err(algebra_error)?;
    let mut roots = Vec::with_capacity(split.roots.len());
    for (q, n) in split.roots {
        roots.push((lower_number(&q)?, count(n)?));
    }
    Ok((roots, lower(&split.cofactor)?))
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
