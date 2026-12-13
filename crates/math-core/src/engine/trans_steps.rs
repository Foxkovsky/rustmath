//! Exponential equations that reduce to a polynomial in one power `b^x`.

use crate::ast::{Expr, Root, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::canon_expand;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::poly_extract::{self, num_error, rat_expr};
use super::transcendental_eq::{self, TransSolution, const_rational, is_valid_base, log_target};

/// Solves a quadratic in `b^x`, discarding non-positive substitution roots.
///
/// # Errors
///
/// Propagates canonicalization and numeric budget failures.
pub(crate) fn quadratic_exp_solution(
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<TransSolution>, Unsupported> {
    let Some((candidate, coefficients, slope)) = quadratic_candidate(problem, var)? else {
        return Ok(None);
    };
    let poly = UniPoly::from_coeffs(coefficients)
        .map_err(|_| Unsupported::OutOfScope("mixed_transcendental_equation"))?;
    let extraction = super::alg_eq::real_roots(&poly)?;
    if extraction.unresolved_real {
        return Ok(None);
    }
    let mut roots = Vec::new();
    for (root, _) in extraction.roots {
        if let Some(value) = transcendental_eq::const_surd(&root)
            && value.sign_real().ok() == Some(core::cmp::Ordering::Greater)
        {
            let raw_log = log_target(&root, &candidate);
            let expr = if slope.is_one() {
                canon(&raw_log)?
            } else {
                canon(&Expr::mul(vec![
                    raw_log,
                    Expr::pow(rat_expr(&slope), Expr::int(-1)),
                ]))?
            };
            roots.push(Root {
                expr,
                multiplicity: 1,
            });
        }
    }
    Ok(Some(if roots.is_empty() {
        TransSolution::NoSolution
    } else {
        TransSolution::Roots {
            kept: roots,
            discarded: Vec::new(),
        }
    }))
}

/// Finds the first base `b` whose equation is polynomial in `t = b^x`.
///
/// Returns the base, the coefficients in ascending degree, and the exponent slope.
///
/// # Errors
///
/// Propagates canonicalization and numeric budget failures.
pub(crate) fn quadratic_candidate(
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<(Expr, Vec<Rat>, Rat)>, Unsupported> {
    let cleared = clear_exp_fraction(problem);
    let source = cleared.as_ref().unwrap_or(problem);
    let Some(residual) = poly_extract::equation_residual(source) else {
        return Ok(None);
    };
    let expanded = canon_expand(&residual)?;
    let terms = match &expanded {
        Expr::Add(items) => items.clone(),
        other => vec![other.clone()],
    };
    let mut candidates = [2, 3, 5, 7, 10].map(Expr::int).to_vec();
    collect_quad_bases(&residual, &mut candidates);
    for candidate in candidates {
        let Some((coefficients, slope)) = quad_coefficients(&terms, &candidate, var)? else {
            continue;
        };
        if UniPoly::from_coeffs(coefficients.clone())
            .map_err(|_| Unsupported::OutOfScope("mixed_transcendental_equation"))?
            .is_zero()
        {
            continue;
        }
        return Ok(Some((candidate, coefficients, slope)));
    }
    Ok(None)
}

/// Discriminant `B^2 - 4*A*C` of a quadratic with numeric coefficients.
pub(super) fn quadratic_discriminant(a: &Rat, b: &Rat, c: &Rat) -> Option<Rat> {
    let product = a.checked_mul(c).ok()?;
    let four = Rat::from_i64(4).checked_mul(&product).ok()?;
    b.checked_mul(b).ok()?.checked_sub(&four).ok()
}

/// Positive real roots of a quadratic with an exact rational discriminant.
pub(super) fn positive_quadratic_roots(a: &Rat, b: &Rat, disc: &Rat) -> Option<Vec<Rat>> {
    if disc.is_negative() {
        return None;
    }
    let root = disc.checked_exact_sqrt().ok()??;
    let denominator = Rat::from_i64(2).checked_mul(a).ok()?;
    let mut roots = Vec::new();
    for sign in [Rat::one(), Rat::from_i64(-1)] {
        let shifted = sign.checked_mul(&root).ok()?;
        let numerator = b.neg_val().checked_add(&shifted).ok()?;
        let value = numerator.checked_div(&denominator).ok()?;
        if value.is_positive() {
            roots.push(value);
        }
    }
    roots.sort();
    roots.dedup();
    Some(roots)
}

/// True when the equation has an exponential denominator that must be cleared first.
pub(super) fn has_exp_denominator(problem: &Expr) -> bool {
    clear_exp_fraction(problem).is_some()
}

/// Clears a single denominator in `(A)/(B) = C` when `B` contains exponentials.
fn clear_exp_fraction(problem: &Expr) -> Option<Expr> {
    let Expr::Rel(crate::ast::RelOp::Eq, left, right) = problem else {
        return None;
    };
    let (frac_side, other) = if let Some((n, d)) = split_single_denom(left) {
        ((n, d), right.as_ref())
    } else if let Some((n, d)) = split_single_denom(right) {
        ((n, d), left.as_ref())
    } else {
        return None;
    };
    let (numer, denom) = frac_side;
    Some(Expr::rel(
        crate::ast::RelOp::Eq,
        numer,
        Expr::mul(vec![other.clone(), denom]),
    ))
}

fn split_single_denom(expr: &Expr) -> Option<(Expr, Expr)> {
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut num = Vec::new();
    let mut den = None;
    for item in items {
        if let Expr::Pow(base, exp) = item
            && matches!(exp.as_ref(), Expr::Int(v) if v.to_i64() == Some(-1))
            && den.is_none()
            && !base.free_symbols().is_empty()
        {
            den = Some(base.as_ref().clone());
        } else {
            num.push(item.clone());
        }
    }
    let denom = den?;
    let numer = match num.len() {
        0 => Expr::int(1),
        1 => num.remove(0),
        _ => Expr::mul(num),
    };
    Some((numer, denom))
}

fn split_quad_term(term: &Expr) -> (Rat, Expr) {
    match term {
        Expr::Int(value) => (Rat::from_int(value.clone()), Expr::int(1)),
        Expr::Rat(value) => (value.clone(), Expr::int(1)),
        Expr::Mul(items) => {
            let Some((first, rest)) = items.split_first() else {
                return (Rat::one(), term.clone());
            };
            let coefficient = match first {
                Expr::Int(value) => Rat::from_int(value.clone()),
                Expr::Rat(value) => value.clone(),
                _ => return (Rat::one(), term.clone()),
            };
            let core = if rest.len() == 1 {
                rest[0].clone()
            } else {
                Expr::mul(rest.to_vec())
            };
            (coefficient, core)
        }
        _ => (Rat::one(), term.clone()),
    }
}

/// Extracts `(effective_slope, shift_scale)` for `base^(a*x + c)` relative to `candidate`.
fn quad_degree_and_shift(
    exponent: &Expr,
    base: &Expr,
    candidate: &Expr,
    var: &SymbolId,
) -> Result<Option<(Rat, Rat)>, Unsupported> {
    let Some(coefficients) = poly_extract::expression_coefficients(exponent, var)? else {
        return Ok(None);
    };
    if coefficients.keys().any(|degree| *degree > 1) {
        return Ok(None);
    }
    let Some(slope) = coefficients.get(&1) else {
        return Ok(None);
    };
    let shift = coefficients.get(&0).cloned().unwrap_or_else(Rat::zero);
    let shift_scale = if shift.is_zero() {
        Rat::one()
    } else {
        let Some(base_rat) = const_rational(base) else {
            return Ok(None);
        };
        let Some(k) = shift
            .is_integer()
            .then(|| shift.numer().to_i64())
            .flatten()
            .filter(|n| n.unsigned_abs() <= 12)
            .and_then(|n| i32::try_from(n).ok())
        else {
            return Ok(None);
        };
        match base_rat.checked_pow(k) {
            Ok(val) => val,
            Err(_) => return Ok(None),
        }
    };
    let ratio = canon(&log_target(base, candidate))?;
    let Some(power) =
        const_rational(&ratio).filter(|value| value.is_integer() && !value.is_negative())
    else {
        return Ok(None);
    };
    Ok(power.checked_mul(slope).ok().map(|deg| (deg, shift_scale)))
}

fn quad_coefficients(
    terms: &[Expr],
    candidate: &Expr,
    var: &SymbolId,
) -> Result<Option<(Vec<Rat>, Rat)>, Unsupported> {
    let mut entries: Vec<(Rat, Rat)> = Vec::new();
    for term in terms {
        let (value, core) = split_quad_term(term);
        if core.free_symbols().is_empty() {
            entries.push((Rat::zero(), value));
            continue;
        }
        let Expr::Pow(base, exponent) = &core else {
            return Ok(None);
        };
        if !is_valid_base(base) {
            return Ok(None);
        }
        let Some((degree, shift_scale)) = quad_degree_and_shift(exponent, base, candidate, var)?
        else {
            return Ok(None);
        };
        let scaled = value.checked_mul(&shift_scale).map_err(num_error)?;
        entries.push((degree, scaled));
    }
    let Some(unit_slope) = common_slope(&entries) else {
        return Ok(None);
    };
    let mut int_entries = Vec::with_capacity(entries.len());
    let (mut min_d, mut max_d) = (0i64, 0i64);
    for (deg, coeff) in entries {
        let q = deg.checked_div(&unit_slope).map_err(num_error)?;
        let Some(d) = q.is_integer().then(|| q.numer().to_i64()).flatten() else {
            return Ok(None);
        };
        min_d = min_d.min(d);
        max_d = max_d.max(d);
        int_entries.push((d, coeff));
    }
    let shift = if min_d < 0 { -min_d } else { 0 };
    let span = max_d + shift;
    if !(1..=4).contains(&span) {
        return Ok(None);
    }
    let mut coefficients = vec![Rat::zero(); usize::try_from(span + 1).unwrap_or(5)];
    for (d, coeff) in int_entries {
        let idx = usize::try_from(d + shift)
            .map_err(|_| Unsupported::OutOfScope("mixed_transcendental_equation"))?;
        coefficients[idx] = coefficients[idx].checked_add(&coeff).map_err(num_error)?;
    }
    Ok(Some((coefficients, unit_slope)))
}

fn common_slope(entries: &[(Rat, Rat)]) -> Option<Rat> {
    let mut g: Option<i64> = None;
    for (deg, _) in entries {
        if deg.is_zero() {
            continue;
        }
        let n = deg
            .is_integer()
            .then(|| deg.numer().to_i64())
            .flatten()?
            .abs();
        g = Some(match g {
            None => n,
            Some(prev) => gcd_i64(prev, n),
        });
    }
    let g = g.filter(|&v| v >= 1)?;
    Some(Rat::from_i64(g))
}

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a.max(1)
}

fn collect_quad_bases(expr: &Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::Pow(base, _) if is_valid_base(base) && !out.contains(base) => {
            out.push(base.as_ref().clone());
        }
        Expr::Pow(base, exponent) => {
            collect_quad_bases(base, out);
            collect_quad_bases(exponent, out);
        }
        Expr::Add(items) | Expr::Mul(items) => {
            for item in items {
                collect_quad_bases(item, out);
            }
        }
        _ => {}
    }
}
