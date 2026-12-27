//! Complex polynomial roots via exact rational factorization.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Answer, Completeness, Constraint, Expr, Obligation, Root, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::factor::factor_unipoly;
use crate::poly::unipoly::UniPoly;

use super::alg_eq::expression_unipoly;
use super::kernels::{KernelOutcome, outcome};
use super::plan;
use super::poly_extract::{equation_residual, num_error, rat_expr};

/// Solves one linear factor `c1*x + c0` over the rationals.
fn linear_root(poly: &UniPoly) -> Result<Expr, Unsupported> {
    let slope = poly.coeff(1);
    let constant = poly.coeff(0);
    let root = constant.neg_val().checked_div(&slope).map_err(num_error)?;
    Ok(rat_expr(&root))
}

/// Solves one irreducible quadratic factor, real or complex.
pub(super) fn quad_roots(poly: &UniPoly) -> Result<Vec<(Expr, u8)>, Unsupported> {
    let a = poly.coeff(2);
    let b = poly.coeff(1);
    let c = poly.coeff(0);
    let four = Rat::from_i64(4);
    let discriminant = b
        .checked_mul(&b)
        .map_err(num_error)?
        .checked_sub(
            &a.checked_mul(&c)
                .map_err(num_error)?
                .checked_mul(&four)
                .map_err(num_error)?,
        )
        .map_err(num_error)?;
    if discriminant.is_negative() {
        return complex_pair(&a, &b, &discriminant);
    }
    Ok(plan::quadratic_roots(&a, &b, &discriminant)?
        .into_iter()
        .map(|(surd, multiplicity)| (surd.to_expr(), multiplicity))
        .collect())
}

/// Builds the conjugate pair `(-b +/- i*sqrt(|D|)) / 2a`.
pub(super) fn complex_pair(
    a: &Rat,
    b: &Rat,
    discriminant: &Rat,
) -> Result<Vec<(Expr, u8)>, Unsupported> {
    let two_a = a.checked_mul(&Rat::from_i64(2)).map_err(num_error)?;
    let re = QuadSurd::from_rat(&b.neg_val().checked_div(&two_a).map_err(num_error)?);
    let imag = QuadSurd::from_sqrt_rat(&discriminant.neg_val())?
        .checked_div(&QuadSurd::from_rat(&two_a))?;
    let plus = super::complex::complex_expr(&re, &imag);
    let minus = super::complex::complex_expr(&re, &super::complex::neg_surd(&imag)?);
    Ok(vec![(plus, 1), (minus, 1)])
}

/// Factors the polynomial and solves every linear and quadratic factor.
fn factor_roots(poly: &UniPoly) -> Result<Vec<(Expr, u8)>, Unsupported> {
    let factorization = factor_unipoly(poly)?;
    let mut roots = Vec::new();
    for factor in &factorization.factors {
        let multiplicity = u8::try_from(factor.multiplicity)
            .map_err(|_| Unsupported::OutOfScope("equation_degree_or_form: M2"))?;
        match factor.poly.degree() {
            None | Some(0) => {}
            Some(1) => roots.push((linear_root(&factor.poly)?, multiplicity)),
            Some(2) => {
                for (expr, inner) in quad_roots(&factor.poly)? {
                    let total = inner
                        .checked_mul(multiplicity)
                        .ok_or(Unsupported::OutOfScope("equation_degree_or_form: M2"))?;
                    roots.push((expr, total));
                }
            }
            Some(_) => {
                return Err(Unsupported::OutOfScope("complex_irreducible_deg_gt_2"));
            }
        }
    }
    Ok(roots)
}

/// Returns the cleared polynomial and whether the equation was polynomial as-is.
pub(super) fn cleared_polynomial(
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<(UniPoly, bool)>, Unsupported> {
    let Some(residual) = equation_residual(problem) else {
        return Ok(None);
    };
    if !crate::poly::unipoly::coordinate::needs_zero_power_guard(problem)
        && let Some(poly) = expression_unipoly(&residual, var)?
    {
        return Ok(Some((poly, true)));
    }
    let Some(form) = crate::poly::rational::extract_rational(&residual, var)? else {
        return Ok(None);
    };
    Ok(Some((form.numer, false)))
}

/// Solve a rational equation over C, including constant and zero residuals.
pub(crate) fn poly_roots_kernel(
    problem: &Expr,
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some((poly, direct)) = cleared_polynomial(problem, var)? else {
        return super::complex_eq::solve_complex_eq(problem, current, var);
    };
    let raw_guards = super::rational_eq::rational_guards(problem, var)?;
    let guards: Vec<Constraint> = raw_guards
        .iter()
        .cloned()
        .map(Constraint::non_zero)
        .collect();
    let Some(degree) = poly.degree() else {
        return Ok(Some(identity_outcome(current, guards)));
    };
    if degree == 0 {
        return Ok(Some(no_solution_outcome(current, guards)));
    }
    if degree > 8 {
        return Ok(None);
    }
    let degree_u8 =
        u8::try_from(degree).map_err(|_| Unsupported::OutOfScope("equation_degree_or_form: M2"))?;
    let (roots, discarded) = match collect_filtered_roots(&poly, &raw_guards, var) {
        Ok(found) => found,
        Err(Unsupported::OutOfScope("complex_irreducible_deg_gt_2")) => {
            if let Some(out) = super::complex_eq::solve_complex_eq(problem, current, var)? {
                return Ok(Some(out));
            }
            return Err(Unsupported::OutOfScope("complex_irreducible_deg_gt_2"));
        }
        Err(err) => return Err(err),
    };
    if roots.is_empty() {
        return Ok(Some(no_solution_outcome(current, guards)));
    }
    let obligation = if discarded.is_empty() {
        Obligation::RootIsolation { degree: degree_u8 }
    } else {
        Obligation::DomainFilter { discarded }
    };
    let answer = Answer::RootSet {
        roots,
        completeness: Completeness::Complete,
    };
    if let Some(rich) = super::complex_quad_steps::build_steps(
        &poly,
        var,
        current,
        problem,
        direct,
        guards.clone(),
        obligation.clone(),
        answer.clone(),
    )? {
        return Ok(Some(rich));
    }
    Ok(Some(polynomial_outcome(
        current, guards, obligation, answer,
    )))
}

fn polynomial_outcome(
    current: &Expr,
    guards: Vec<Constraint>,
    obligation: Obligation,
    answer: Answer,
) -> KernelOutcome {
    let mut result = outcome(current.clone(), obligation, Some(answer), Vec::new());
    result.step.rule = Some("complex_poly_roots");
    result.guards = guards;
    result
}

fn identity_outcome(current: &Expr, guards: Vec<Constraint>) -> KernelOutcome {
    let domain = crate::ast::Domain {
        base_set: crate::ast::BaseSet::Complex,
        constraints: guards.iter().cloned().collect(),
    };
    polynomial_outcome(
        current,
        guards,
        Obligation::IdentityProof,
        Answer::Identity(domain),
    )
}

fn no_solution_outcome(current: &Expr, guards: Vec<Constraint>) -> KernelOutcome {
    polynomial_outcome(
        current,
        guards,
        Obligation::NoSolutionProof,
        Answer::NoSolution {
            base_set: crate::ast::BaseSet::Complex,
        },
    )
}

fn collect_filtered_roots(
    poly: &UniPoly,
    raw_guards: &[Expr],
    var: &SymbolId,
) -> Result<(Vec<Root>, Vec<Expr>), Unsupported> {
    let mut merged: BTreeMap<Expr, u8> = BTreeMap::new();
    let mut discarded = Vec::new();
    for (expr, multiplicity) in factor_roots(poly)? {
        if is_excluded_pole(raw_guards, var, &expr) {
            discarded.push(expr);
            continue;
        }
        let entry = merged.entry(expr).or_insert(0);
        *entry = entry
            .checked_add(multiplicity)
            .ok_or(Unsupported::OutOfScope("equation_degree_or_form: M2"))?;
    }
    let roots = merged
        .into_iter()
        .map(|(expr, multiplicity)| Root { expr, multiplicity })
        .collect();
    Ok((roots, discarded))
}

fn is_excluded_pole(guards: &[Expr], var: &SymbolId, root: &Expr) -> bool {
    guards.iter().any(|guard| {
        let substituted = super::ode::substitute(guard, var, root);
        super::complex::eval(&substituted, 0)
            .is_ok_and(|value| value.re.is_zero() && value.im.is_zero())
    })
}
