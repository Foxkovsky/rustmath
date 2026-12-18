//! Exact polynomial long division with a verified round-by-round trace.

use crate::ast::{
    CalcKind, CalcLine, Confidence, Constraint, Expr, FuncKind, Obligation, StepDetail, SymbolId,
    Unsupported,
};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

use super::kernels::KernelOutcome;
use super::poly_extract::{num_error, rat_expr};

const MAX_ROUNDS: usize = 64;

/// Rewrites `P/Q` into `quotient + remainder/denominator` by Euclidean division.
pub(crate) fn rewrite_outcome(
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let explicit = matches!(current, Expr::Func(FuncKind::PolyDiv, args) if args.len() == 2);
    let (numer, denom) = match current {
        Expr::Func(FuncKind::PolyDiv, args) if args.len() == 2 => {
            let Some(numer) = UniPoly::from_expr(&args[0], var)? else {
                return Ok(None);
            };
            let Some(denom) = UniPoly::from_expr(&args[1], var)? else {
                return Ok(None);
            };
            (numer, denom)
        }
        _ => {
            let form = match extract_rational(current, var) {
                Ok(Some(form)) => form,
                Ok(None) | Err(Unsupported::OutOfScope("polynomial_degree_exceeded")) => {
                    return Ok(None);
                }
                Err(err) => return Err(err),
            };
            (form.numer, form.denom)
        }
    };
    let (Some(n), Some(d)) = (numer.degree(), denom.degree()) else {
        return Ok(None);
    };
    if d == 0 || n < d || (!explicit && n == d) {
        return Ok(None);
    }
    let Some((quotient, remainder, lines)) = divide_rounds(&numer, &denom, var)? else {
        return Ok(None);
    };
    let denom_expr = denom.to_expr(var);
    let after = assemble(&quotient, &remainder, &denom, var)?;
    let canon_after = canon(&after)?;
    if canon_after == *current {
        return Ok(None);
    }
    let mut outcome =
        super::kernels::outcome(canon_after, Obligation::ExprIdentity, None, Vec::new());
    outcome.step.rule = Some("poly_long_division");
    if !lines.is_empty() {
        outcome.step.detail = Some(StepDetail::Calculations(lines));
    }
    outcome.guards.push(Constraint::non_zero(denom_expr));
    Ok(Some(outcome))
}

type DivisionResult = (UniPoly, UniPoly, Vec<CalcLine>);

fn subtraction_line(
    before: &UniPoly,
    term: &UniPoly,
    divisor: &Expr,
    product: &UniPoly,
    next: &UniPoly,
    var: &SymbolId,
) -> CalcLine {
    // An expanded product can visually coincide with the dividend after summand sorting.
    let subtrahend = Expr::mul(vec![Expr::int(-1), term.to_expr(var), divisor.clone()]);
    let mut chain = vec![Expr::add(vec![before.to_expr(var), subtrahend])];
    if next.degree().unwrap_or(0) == 0 {
        chain.push(cancel_powers(before, product, var));
    }
    chain.push(next.to_expr(var));
    CalcLine {
        kind: CalcKind::ExprChain,
        lhs: None,
        var: Some(var.clone()),
        formula: None,
        chain,
        confidence: Confidence::Proved,
    }
}

// Show the remaining constant subtraction or collect the cancelling leading terms.
fn cancel_powers(before: &UniPoly, product: &UniPoly, var: &SymbolId) -> Expr {
    let a = before.coeff(0);
    let b = product.coeff(0);
    if !a.is_zero() && !b.is_zero() {
        return Expr::add(vec![rat_expr(&a), rat_expr(&b.neg_val())]);
    }
    let degree = before.degree().unwrap_or(1);
    let x = Expr::Symbol(var.clone());
    let power = if degree == 1 {
        x
    } else {
        Expr::pow(x, Expr::int(degree as i64))
    };
    let pair = Expr::add(vec![
        rat_expr(&before.coeff(degree)),
        rat_expr(&product.coeff(degree).neg_val()),
    ]);
    let cancelled = Expr::mul(vec![pair, power]);
    if a.is_zero() && b.is_zero() {
        return cancelled;
    }
    let constant = if b.is_zero() { a } else { b.neg_val() };
    Expr::add(vec![cancelled, rat_expr(&constant)])
}

fn divide_rounds(
    numer: &UniPoly,
    denom: &UniPoly,
    var: &SymbolId,
) -> Result<Option<DivisionResult>, Unsupported> {
    let Some(divisor_degree) = denom.degree() else {
        return Ok(None);
    };
    let Some(divisor_lead) = denom.leading_coeff() else {
        return Ok(None);
    };
    let mut remainder = numer.clone();
    let mut quotient = UniPoly::zero();
    let mut rounds = Vec::new();
    let divisor = denom.to_expr(var);
    for _ in 0..MAX_ROUNDS {
        let Some(degree) = remainder.degree() else {
            break;
        };
        if degree < divisor_degree {
            break;
        }
        let Some(lead) = remainder.leading_coeff() else {
            return Ok(None);
        };
        let coefficient = lead.checked_div(divisor_lead).map_err(num_error)?;
        let mut coeffs = vec![Rat::zero(); degree - divisor_degree + 1];
        coeffs[degree - divisor_degree] = coefficient;
        let term = UniPoly::from_coeffs(coeffs)?;
        let product = term.checked_mul(denom)?;
        let next = remainder.checked_sub(&product)?;
        rounds.push(subtraction_line(
            &remainder, &term, &divisor, &product, &next, var,
        ));
        quotient = quotient.checked_add(&term)?;
        remainder = next;
    }
    Ok(Some((quotient, remainder, rounds)))
}

fn assemble(
    quotient: &UniPoly,
    remainder: &UniPoly,
    denom: &UniPoly,
    var: &SymbolId,
) -> Result<Expr, Unsupported> {
    if remainder.is_zero() {
        return Ok(quotient.to_expr(var));
    }
    let fraction = Expr::mul(vec![
        remainder.to_expr(var),
        Expr::pow(denom.to_expr(var), Expr::int(-1)),
    ]);
    Ok(Expr::add(vec![quotient.to_expr(var), fraction]))
}
