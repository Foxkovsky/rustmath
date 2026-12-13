//! Exact pattern-based multivariate factorization over `Q`.
//!
//! Covers monomial content, perfect squares, difference of squares, sums and
//! differences of cubes, the three-cube identity, and univariate fallbacks.
//! Every candidate product is multiplied back exactly before it is returned.

use std::collections::{BTreeMap, BTreeSet};

use super::multivar::{Monomial, MultiPoly};
use super::unipoly::{MAX_POLY_DEGREE, UniPoly};
use crate::ast::{Expr, SymbolId, Unsupported};
use crate::canon::eval::exact_nth_root_rat;
use crate::num::Rat;

/// Structural recursion cap for nested pattern splits.
const MAX_DEPTH: usize = 6;

/// A verified product of multivariate factors and their multiplicities.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MultiFactorization {
    pub factors: Vec<(MultiPoly, u32)>,
}

impl MultiFactorization {
    /// Renders the product as a canonical expression.
    #[must_use]
    pub fn to_expr(&self) -> Expr {
        let mut items = Vec::with_capacity(self.factors.len());
        for (poly, multiplicity) in &self.factors {
            let base = poly.to_expr();
            items.push(if *multiplicity == 1 {
                base
            } else {
                Expr::pow(base, Expr::int(i64::from(*multiplicity)))
            });
        }
        match items.len() {
            0 => Expr::int(1),
            1 => items.into_iter().next().unwrap_or_else(|| Expr::int(1)),
            _ => Expr::mul(items),
        }
    }
}

/// Factors `p` nontrivially; returns `None` when no verified split exists.
pub fn factor_multipoly(p: &MultiPoly) -> Result<Option<MultiFactorization>, Unsupported> {
    if p.is_zero() || p.as_constant().is_some() {
        return Ok(None);
    }
    let Some(parts) = split(p, 0)? else {
        return Ok(None);
    };
    if parts.len() == 1 && parts[0].1 == 1 && parts[0].0 == *p {
        return Ok(None);
    }
    Ok(Some(MultiFactorization { factors: parts }))
}

fn split(p: &MultiPoly, depth: usize) -> Result<Option<Vec<(MultiPoly, u32)>>, Unsupported> {
    if depth > MAX_DEPTH {
        return Err(Unsupported::OutOfScope("factor_budget_exceeded"));
    }
    if p.is_zero() || p.as_constant().is_some() {
        return Ok(None);
    }
    if let Some((monomial, quotient)) = monomial_content(p)? {
        if quotient.as_constant().is_some() {
            return Ok(None);
        }
        let mut parts = vec![(monomial, 1)];
        match split(&quotient, depth + 1)? {
            Some(inner) => parts.extend(inner),
            None => parts.push((quotient, 1)),
        }
        verify_parts(p, &parts)?;
        return Ok(Some(parts));
    }
    let candidate = if let Some(parts) = square_trinomial(p)? {
        Some(parts)
    } else if let Some(parts) = difference_of_squares(p)? {
        Some(parts)
    } else if let Some(parts) = cubes(p)? {
        Some(parts)
    } else if let Some(parts) = three_cubes(p)? {
        Some(parts)
    } else {
        univariate_parts(p)?
    };
    if let Some(parts) = candidate {
        let expanded = expand_parts(parts, depth)?;
        verify_parts(p, &expanded)?;
        return Ok(Some(expanded));
    }
    Ok(None)
}

fn expand_parts(
    parts: Vec<(MultiPoly, u32)>,
    depth: usize,
) -> Result<Vec<(MultiPoly, u32)>, Unsupported> {
    let mut expanded = Vec::new();
    for (part, multiplicity) in parts {
        if part.as_constant().is_some() {
            expanded.push((part, multiplicity));
            continue;
        }
        match split(&part, depth + 1)? {
            Some(inner) => {
                for (poly, inner_mult) in inner {
                    let combined = inner_mult
                        .checked_mul(multiplicity)
                        .ok_or(Unsupported::OutOfScope("factor_budget_exceeded"))?;
                    expanded.push((poly, combined));
                }
            }
            None => expanded.push((part, multiplicity)),
        }
    }
    Ok(expanded)
}

fn verify_parts(p: &MultiPoly, parts: &[(MultiPoly, u32)]) -> Result<(), Unsupported> {
    let mut product = MultiPoly::one();
    for (poly, multiplicity) in parts {
        product = product.checked_mul(&poly.checked_pow(*multiplicity)?)?;
    }
    if product == *p {
        Ok(())
    } else {
        Err(Unsupported::OutOfScope("factor_internal_error"))
    }
}

fn monomial_content(p: &MultiPoly) -> Result<Option<(MultiPoly, MultiPoly)>, Unsupported> {
    let Some(first) = p.terms().keys().next() else {
        return Ok(None);
    };
    let mut common = first.clone();
    for monomial in p.terms().keys() {
        common.retain(|var, exponent| {
            let Some(other) = monomial.get(var) else {
                return false;
            };
            *exponent = (*exponent).min(*other);
            *exponent > 0
        });
    }
    if common.is_empty() {
        return Ok(None);
    }
    let factor = term_poly(&common, &Rat::one())?;
    let Some(quotient) = p.exact_div_by_poly(&factor)? else {
        return Err(Unsupported::OutOfScope("factor_internal_error"));
    };
    if factor.checked_mul(&quotient)? != *p {
        return Err(Unsupported::OutOfScope("factor_internal_error"));
    }
    Ok(Some((factor, quotient)))
}

fn square_trinomial(p: &MultiPoly) -> Result<Option<Vec<(MultiPoly, u32)>>, Unsupported> {
    if p.terms().len() != 3 {
        return Ok(None);
    }
    let terms = p.terms().iter().collect::<Vec<_>>();
    for left in 0..terms.len() {
        for right in left + 1..terms.len() {
            let a = term_root(terms[left].0, terms[left].1, 2)?;
            let b = term_root(terms[right].0, terms[right].1, 2)?;
            let (Some(a), Some(b)) = (a, b) else {
                continue;
            };
            for base in [a.checked_add(&b)?, a.checked_sub(&b)?] {
                if base.checked_pow(2)? == *p {
                    return Ok(Some(vec![(base, 2)]));
                }
            }
        }
    }
    Ok(None)
}

fn difference_of_squares(p: &MultiPoly) -> Result<Option<Vec<(MultiPoly, u32)>>, Unsupported> {
    let terms = p.terms().iter().collect::<Vec<_>>();
    let [first, second] = terms.as_slice() else {
        return Ok(None);
    };
    let (positive, negative) = match (first.1.is_negative(), second.1.is_negative()) {
        (true, false) => (second, first),
        (false, true) => (first, second),
        _ => return Ok(None),
    };
    let Some(a) = term_root(positive.0, positive.1, 2)? else {
        return Ok(None);
    };
    let Some(b) = term_root(negative.0, &negative.1.abs(), 2)? else {
        return Ok(None);
    };
    let parts = vec![(a.checked_sub(&b)?, 1), (a.checked_add(&b)?, 1)];
    verify_parts(p, &parts)?;
    Ok(Some(parts))
}

fn cubes(p: &MultiPoly) -> Result<Option<Vec<(MultiPoly, u32)>>, Unsupported> {
    let terms = p.terms().iter().collect::<Vec<_>>();
    let [first, second] = terms.as_slice() else {
        return Ok(None);
    };
    let (Some(a), Some(b)) = (
        term_root(first.0, first.1, 3)?,
        term_root(second.0, second.1, 3)?,
    ) else {
        return Ok(None);
    };
    let first_factor = a.checked_add(&b)?;
    let second_factor = a
        .checked_pow(2)?
        .checked_sub(&a.checked_mul(&b)?)?
        .checked_add(&b.checked_pow(2)?)?;
    let parts = vec![(first_factor, 1), (second_factor, 1)];
    verify_parts(p, &parts)?;
    Ok(Some(parts))
}

fn three_cubes(p: &MultiPoly) -> Result<Option<Vec<(MultiPoly, u32)>>, Unsupported> {
    let terms = p.terms().iter().collect::<Vec<_>>();
    if terms.len() != 4 {
        return Ok(None);
    }
    for missing in 0..4 {
        let chosen = (0..4).filter(|index| *index != missing).collect::<Vec<_>>();
        let mut roots = Vec::with_capacity(3);
        for &index in &chosen {
            match term_root(terms[index].0, terms[index].1, 3)? {
                Some(root) => roots.push(root),
                None => break,
            }
        }
        if roots.len() != 3 {
            continue;
        }
        let product = roots[0].checked_mul(&roots[1])?.checked_mul(&roots[2])?;
        let expected = product.checked_scale(&Rat::from_i64(-3))?;
        if term_poly(terms[missing].0, terms[missing].1)? != expected {
            continue;
        }
        let first = roots[0].checked_add(&roots[1])?.checked_add(&roots[2])?;
        let squares = roots[0]
            .checked_pow(2)?
            .checked_add(&roots[1].checked_pow(2)?)?
            .checked_add(&roots[2].checked_pow(2)?)?;
        let cross = roots[0]
            .checked_mul(&roots[1])?
            .checked_add(&roots[0].checked_mul(&roots[2])?)?
            .checked_add(&roots[1].checked_mul(&roots[2])?)?;
        let second = squares.checked_sub(&cross)?;
        let parts = vec![(first, 1), (second, 1)];
        verify_parts(p, &parts)?;
        return Ok(Some(parts));
    }
    Ok(None)
}

fn univariate_parts(p: &MultiPoly) -> Result<Option<Vec<(MultiPoly, u32)>>, Unsupported> {
    let variables = p
        .terms()
        .keys()
        .flat_map(|monomial| monomial.keys().cloned())
        .collect::<BTreeSet<SymbolId>>();
    if variables.len() != 1 {
        return Ok(None);
    }
    let Some(var) = variables.into_iter().next() else {
        return Ok(None);
    };
    let mut groups: BTreeMap<u32, Rat> = BTreeMap::new();
    for (monomial, coeff) in p.terms() {
        let exponent = monomial.get(&var).copied().unwrap_or(0);
        let slot = groups.entry(exponent).or_insert_with(Rat::zero);
        *slot = slot
            .checked_add(coeff)
            .map_err(crate::canon::eval::to_unsupported)?;
    }
    let degree = groups.keys().next_back().copied().unwrap_or(0);
    if degree < 2 || degree as usize > MAX_POLY_DEGREE {
        return Ok(None);
    }
    let mut coeffs = vec![Rat::zero(); degree as usize + 1];
    for (exponent, coeff) in groups {
        coeffs[exponent as usize] = coeff;
    }
    let polynomial = UniPoly::from_coeffs(coeffs)?;
    let factorization = super::factor::factor_unipoly(&polynomial)?;
    let nontrivial = factorization.factors.len() >= 2
        || factorization
            .factors
            .iter()
            .any(|factor| factor.multiplicity >= 2);
    if !nontrivial {
        return Ok(None);
    }
    let mut parts = Vec::new();
    if !factorization.content.is_one() {
        parts.push((MultiPoly::constant(factorization.content), 1));
    }
    for factor in factorization.factors {
        let expression = factor.poly.to_expr(&var);
        let Some(poly) = MultiPoly::from_expr(&expression)? else {
            return Err(Unsupported::OutOfScope("factor_internal_error"));
        };
        parts.push((poly, factor.multiplicity));
    }
    verify_parts(p, &parts)?;
    Ok(Some(parts))
}

fn term_root(
    monomial: &Monomial,
    coeff: &Rat,
    degree: u32,
) -> Result<Option<MultiPoly>, Unsupported> {
    let Some(root_coeff) = exact_nth_root_rat(coeff, degree)? else {
        return Ok(None);
    };
    let mut root = Monomial::new();
    for (var, exponent) in monomial {
        if !exponent.is_multiple_of(degree) {
            return Ok(None);
        }
        root.insert(var.clone(), exponent / degree);
    }
    Ok(Some(term_poly(&root, &root_coeff)?))
}

fn term_poly(monomial: &Monomial, coeff: &Rat) -> Result<MultiPoly, Unsupported> {
    MultiPoly::from_terms(BTreeMap::from([(monomial.clone(), coeff.clone())]))
}
