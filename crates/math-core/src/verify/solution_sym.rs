//! Symbolic no-solution and identity certificates for whole-solution audits.

use super::eval;
use super::interval_scan;
use super::obligations::{VerificationContext, target_symbol};
use super::rational_eval::{univariate, univariate_fraction};
use super::solution::coefficient;
use super::sturm;
use super::sym_surd::{self, Sign};
use super::system_verify;
use super::tcb_gates::{
    no_solution_base_set_allowed, no_solution_constant_verdict, quadratic_discriminant_negative_i64,
};
use crate::ast::{Answer, BaseSet, Domain, Expr, FuncKind, RelOp, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

pub(crate) fn check_no_solution(ctx: &VerificationContext<'_>) -> Option<VerifyFailure> {
    if matches!(ctx.original_problem, Expr::System(_)) {
        return system_verify::check_system_no_solution(ctx);
    }
    let claimed = match ctx.answer {
        Some(Answer::NoSolution { base_set }) => Some(*base_set),
        _ => None,
    };
    let same_base = claimed.is_none_or(|b| b == ctx.active_domain.base_set);
    if let Some(verdict) = check_complex_no_solution_gate(ctx, same_base) {
        return verdict;
    }
    let residual = eval::equation_residual(ctx.original_problem).ok().flatten();
    if same_base && let Some(value) = residual.as_ref().and_then(eval::constant_of) {
        return no_solution_constant_verdict(value.is_zero());
    }
    if same_base && rational_all_roots_excluded(ctx) {
        return None;
    }
    if !no_solution_base_set_allowed(ctx.active_domain.base_set, claimed) {
        return Some(VerifyFailure::NoSolutionUnproved);
    }
    if interval_scan::proves_empty_solution_set(ctx) {
        return None;
    }
    if inequality_empty(ctx) {
        return None;
    }
    if let Some(var) = target_symbol(ctx, ctx.original_problem)
        && super::branch_ineq::proves_empty(ctx.original_problem, ctx.active_domain, &var)
            == Some(true)
    {
        return None;
    }
    if let Some(var) = target_symbol(ctx, ctx.original_problem)
        && (super::ineq_verify::abs_sum_intervals(ctx.original_problem, &var)
            .is_some_and(|intervals| intervals.is_empty())
            || super::ineq_factored_verify::check_factored_no_solution(ctx.original_problem, &var)
                == Some(true))
    {
        return None;
    }
    if empty_numerator(ctx) {
        return None;
    }
    if let Some(var) = target_symbol(ctx, ctx.original_problem)
        && check_symbolic_no_solution(ctx.original_problem, ctx.active_domain, &var).is_none()
    {
        return None;
    }
    let Some(poly) = residual else {
        return Some(VerifyFailure::NoSolutionUnproved);
    };
    let Some(var) = target_symbol(ctx, ctx.original_problem) else {
        return Some(VerifyFailure::NoSolutionUnproved);
    };
    if negative_quadratic_discriminant(&poly, &var) {
        None
    } else {
        Some(VerifyFailure::NoSolutionUnproved)
    }
}
fn check_complex_no_solution_gate(
    ctx: &VerificationContext<'_>,
    same_base: bool,
) -> Option<Option<VerifyFailure>> {
    if ctx.active_domain.base_set != BaseSet::Complex {
        return None;
    }
    if same_base
        && let Some(var) = target_symbol(ctx, ctx.original_problem)
        && super::complex_mod_verify::check_complex_modulus_no_solution(ctx, &var)
    {
        return Some(None);
    }
    eval::contains_real_only_op(ctx.original_problem)
        .then_some(Some(VerifyFailure::NoSolutionUnproved))
}

/// True when an inequality is false on every cell and boundary point.
fn inequality_empty(ctx: &VerificationContext<'_>) -> bool {
    let Some((op, left, right)) = interval_scan::rel_parts(ctx.original_problem) else {
        return false;
    };
    if op == RelOp::Eq {
        return false;
    }
    let Some(var) = target_symbol(ctx, ctx.original_problem) else {
        return false;
    };
    let Some((numer, denom)) = univariate_fraction(left, right, &var) else {
        return false;
    };
    let (Some(numer_roots), Some(denom_roots)) = (real_roots(&numer), real_roots(&denom)) else {
        return false;
    };
    let mut critical = numer_roots;
    critical.extend(denom_roots);
    let Some(critical) = interval_scan::sorted_critical(critical) else {
        return false;
    };
    let Some(samples) = interval_scan::cell_samples(&critical) else {
        return false;
    };
    !samples.iter().chain(critical.iter()).any(|point| {
        interval_scan::in_domain(ctx, &var, point)
            && interval_scan::holds_at(ctx.original_problem, &var, point, op)
    })
}

fn real_roots(poly: &crate::poly::unipoly::UniPoly) -> Option<Vec<QuadSurd>> {
    interval_scan::roots_of(poly).or_else(|| {
        sturm::real_root_count(poly)
            .ok()
            .filter(|count| *count == 0)
            .map(|_| Vec::new())
    })
}

/// True when the cleared numerator has no real root outside denominator poles.
fn empty_numerator(ctx: &VerificationContext<'_>) -> bool {
    if ctx.active_domain.base_set != BaseSet::Real {
        return false;
    }
    let Expr::Rel(RelOp::Eq, left, right) = ctx.original_problem else {
        return false;
    };
    if ctx.active_domain.base_set == BaseSet::Complex
        && (eval::contains_real_only_op(left) || eval::contains_real_only_op(right))
    {
        return false;
    }
    let Some(var) = target_symbol(ctx, ctx.original_problem) else {
        return false;
    };
    let Some((mut numer, denom)) = univariate_fraction(left, right, &var) else {
        return false;
    };
    if numer.is_zero() {
        return false;
    }
    let max_rounds = numer.degree().unwrap_or(0) + 1;
    for _ in 0..max_rounds {
        let Ok(common) = numer.checked_gcd(&denom) else {
            return false;
        };
        if common.degree().unwrap_or(0) == 0 {
            break;
        }
        let Ok((quotient, remainder)) = numer.checked_div_rem(&common) else {
            return false;
        };
        if !remainder.is_zero() {
            return false;
        }
        numer = quotient;
    }
    sturm::real_root_count(&numer).is_ok_and(|count| count == 0)
}

/// True when the univariate polynomial has degree two and a negative discriminant.
fn negative_quadratic_discriminant(poly: &eval::Polynomial, var: &SymbolId) -> bool {
    let Some(coefficients) = univariate(poly, var) else {
        return false;
    };
    if coefficients.keys().any(|degree| *degree > 2) {
        return false;
    }
    let a = coefficient(&coefficients, 2);
    if a.is_zero() {
        return false;
    }
    let b = coefficient(&coefficients, 1);
    let c = coefficient(&coefficients, 0);
    if let (Some(ai), Some(bi), Some(ci)) = (
        rational(&a).and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten()),
        rational(&b).and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten()),
        rational(&c).and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten()),
    ) {
        return quadratic_discriminant_negative_i64(ai, bi, ci);
    }
    let (Ok(b_squared), Ok(product)) = (b.checked_mul(&b), a.checked_mul(&c)) else {
        return false;
    };
    let Ok(four_ac) = QuadSurd::from_rat(&Rat::from_i64(4)).checked_mul(&product) else {
        return false;
    };
    b_squared
        .checked_sub(&four_ac)
        .ok()
        .and_then(|discriminant| discriminant.sign_real().ok())
        == Some(core::cmp::Ordering::Less)
}

/// Proves a rational equation has no solutions over ℝ or ℂ when every root of
/// its cleared numerator divides a power of its denominator.
fn rational_all_roots_excluded(ctx: &VerificationContext<'_>) -> bool {
    let Expr::Rel(RelOp::Eq, left, right) = ctx.original_problem else {
        return false;
    };
    if ctx.active_domain.base_set == BaseSet::Complex
        && (eval::contains_real_only_op(left) || eval::contains_real_only_op(right))
    {
        return false;
    }
    let Some(var) = target_symbol(ctx, ctx.original_problem) else {
        return false;
    };
    let Some((mut numer, denom)) = super::rational_eval::univariate_fraction(left, right, &var)
    else {
        return false;
    };
    if numer.is_zero() || denom.degree().is_none_or(|d| d == 0) {
        return false;
    }
    for _ in 0..=16 {
        let Ok(gcd) = numer.checked_gcd(&denom) else {
            return false;
        };
        if gcd.degree().is_none_or(|d| d == 0) {
            break;
        }
        let Ok((quot, rem)) = numer.checked_div_rem(&gcd) else {
            return false;
        };
        if !rem.is_zero() {
            return false;
        }
        numer = quot;
    }
    numer.degree() == Some(0) && !numer.is_zero()
}

/// Symbolic identity check reducing every coefficient modulo `Zero` guards.
pub(crate) fn check_symbolic_identity(
    problem: &Expr,
    domain: &Domain,
    var: &SymbolId,
) -> Option<VerifyFailure> {
    if let Expr::Rel(RelOp::Eq, left, right) = problem
        && super::log_normal::identity_under(left, right, domain)
    {
        return None;
    }
    if zero_product_identity(problem, domain) {
        return None;
    }
    if radical_identity(problem, domain, var) {
        return None;
    }
    if identity_by_coefficients(problem, domain, var) {
        None
    } else {
        Some(VerifyFailure::IdentityUnproved)
    }
}

fn identity_by_coefficients(problem: &Expr, domain: &Domain, var: &SymbolId) -> bool {
    let Some(coeffs) = sym_surd::equation_coeffs(problem, var) else {
        return false;
    };
    let zeros = sym_surd::zero_constraints(domain);
    coeffs
        .values()
        .all(|poly| poly.is_zero() || zeros.iter().any(|zero| sym_surd::divisible(poly, zero)))
}

/// True when zero factors collapse the equation to a tautology for all reals.
fn zero_product_identity(problem: &Expr, domain: &Domain) -> bool {
    let Expr::Rel(RelOp::Eq, left, right) = problem else {
        return false;
    };
    if domain.base_set == BaseSet::Complex
        || super::domain_check::check_domain(domain, left, right).is_err()
        || !super::log_normal::logs_guarded(left, domain, 0)
        || !super::log_normal::logs_guarded(right, domain, 0)
    {
        return false;
    }
    let left = super::zero_simplify::normalize(left, domain);
    let right = super::zero_simplify::normalize(right, domain);
    left == right || eval::eval_diff_is_zero_in(&left, &right, domain.base_set)
}

fn sqrt_side<'a>(left: &'a Expr, right: &'a Expr) -> Option<(&'a Expr, &'a Expr)> {
    let root_radicand = |expr: &'a Expr| match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => Some(&args[0]),
        Expr::Func(FuncKind::Root, args) if args.len() == 2 && args[0] == Expr::int(2) => {
            Some(&args[1])
        }
        _ => None,
    };
    if let Some(radicand) = root_radicand(right) {
        return Some((left, radicand));
    }
    root_radicand(left).map(|radicand| (right, radicand))
}

/// `u = sqrt(v)` is an identity when `u >= 0`, `v >= 0` and `u^2 = v`.
fn radical_identity(problem: &Expr, domain: &Domain, var: &SymbolId) -> bool {
    let Expr::Rel(RelOp::Eq, left, right) = problem else {
        return false;
    };
    let Some((side, radicand)) = sqrt_side(left, right) else {
        return false;
    };
    let side = super::zero_simplify::normalize(side, domain);
    let radicand = super::zero_simplify::normalize(radicand, domain);
    if !super::zero_simplify::provably_nonnegative(domain, &side)
        || !super::zero_simplify::provably_nonnegative(domain, &radicand)
    {
        return false;
    }
    let squared = Expr::rel(RelOp::Eq, Expr::pow(side, Expr::int(2)), radicand);
    identity_by_coefficients(&squared, domain, var)
}

/// True when zero-collapsing reduces an equation to a violated nonzero statement.
fn zero_product_no_solution(problem: &Expr, domain: &Domain) -> bool {
    let Expr::Rel(RelOp::Eq, left, right) = problem else {
        return false;
    };
    let left = super::zero_simplify::normalize(left, domain);
    let right = super::zero_simplify::normalize(right, domain);
    if left == right {
        return false;
    }
    let residual = super::zero_simplify::normalize(
        &Expr::add(vec![left, Expr::mul(vec![Expr::int(-1), right])]),
        domain,
    );
    if let Some(value) = super::exact_eval::constant_rational(&residual) {
        return !value.is_zero();
    }
    super::zero_simplify::provably_nonzero(domain, &residual)
}

/// `u = sqrt(v)` has no solution when `u < 0` or `u^2 != v` on the domain.
fn radical_no_solution(problem: &Expr, domain: &Domain) -> bool {
    let Expr::Rel(RelOp::Eq, left, right) = problem else {
        return false;
    };
    let Some((side, radicand)) = sqrt_side(left, right) else {
        return false;
    };
    let side = super::zero_simplify::normalize(side, domain);
    let radicand = super::zero_simplify::normalize(radicand, domain);
    if super::zero_simplify::provably_negative(domain, &side) {
        return true;
    }
    let gap = super::zero_simplify::normalize(
        &Expr::add(vec![
            Expr::pow(side, Expr::int(2)),
            Expr::mul(vec![Expr::int(-1), radicand]),
        ]),
        domain,
    );
    super::zero_simplify::provably_nonzero(domain, &gap)
}

/// True when the two sides have provably opposite signs, so equality is empty.
fn opposite_sign_no_solution(problem: &Expr, domain: &Domain) -> bool {
    let Expr::Rel(RelOp::Eq, left, right) = problem else {
        return false;
    };
    let left = super::zero_simplify::normalize(left, domain);
    let right = super::zero_simplify::normalize(right, domain);
    (super::zero_simplify::provably_negative(domain, &left)
        && super::zero_simplify::provably_nonnegative(domain, &right))
        || (super::zero_simplify::provably_nonnegative(domain, &left)
            && super::zero_simplify::provably_negative(domain, &right))
}

/// Symbolic no-solution check for degree-`<= 2` equations.
pub(crate) fn check_symbolic_no_solution(
    problem: &Expr,
    domain: &Domain,
    var: &SymbolId,
) -> Option<VerifyFailure> {
    if domain.base_set != BaseSet::Real {
        return Some(VerifyFailure::NoSolutionUnproved);
    }
    if zero_product_no_solution(problem, domain)
        || radical_no_solution(problem, domain)
        || opposite_sign_no_solution(problem, domain)
    {
        return None;
    }
    let Some(coeffs) = sym_surd::equation_coeffs(problem, var) else {
        return Some(VerifyFailure::NoSolutionUnproved);
    };
    let zeros = sym_surd::zero_constraints(domain);
    let effective = coeffs
        .iter()
        .rev()
        .find(|(_, poly)| !zero_mod(poly, &zeros))
        .map(|(degree, _)| *degree)
        .unwrap_or(0);
    match effective {
        0 => {
            if sym_surd::nonzero(domain, &sym_surd::coeff(&coeffs, 0)) {
                None
            } else {
                Some(VerifyFailure::NoSolutionUnproved)
            }
        }
        1 => {
            let leading = sym_surd::coeff(&coeffs, 1);
            let constant = sym_surd::coeff(&coeffs, 0);
            if sym_surd::nonzero(domain, &leading) {
                if linear_root_hits_pole(domain, var, &leading, &constant, &zeros) {
                    None
                } else {
                    Some(VerifyFailure::NoSolutionUnproved)
                }
            } else {
                match sym_surd::sign_of(domain, &constant) {
                    Some(Sign::Zero) | None => Some(VerifyFailure::NoSolutionUnproved),
                    Some(_) => None,
                }
            }
        }
        2 => {
            let Ok(disc) = sym_surd::discriminant(
                &sym_surd::coeff(&coeffs, 2),
                &sym_surd::coeff(&coeffs, 1),
                &sym_surd::coeff(&coeffs, 0),
            ) else {
                return Some(VerifyFailure::NoSolutionUnproved);
            };
            (sym_surd::sign_of(domain, &disc) == Some(Sign::Negative))
                .then_some(())
                .map_or(Some(VerifyFailure::NoSolutionUnproved), |()| None)
        }
        _ => Some(VerifyFailure::NoSolutionUnproved),
    }
}

fn linear_root_hits_pole(
    domain: &Domain,
    var: &SymbolId,
    leading: &crate::poly::multivar::MultiPoly,
    constant: &crate::poly::multivar::MultiPoly,
    zeros: &[crate::poly::multivar::MultiPoly],
) -> bool {
    let root = Expr::mul(vec![
        Expr::int(-1),
        constant.to_expr(),
        Expr::pow(leading.to_expr(), Expr::int(-1)),
    ]);
    domain.constraints.iter().any(|constraint| {
        let crate::ast::Constraint::NonZero(guard) = constraint else {
            return false;
        };
        if !guard.free_symbols().contains(var) {
            return false;
        }
        let substituted = super::domain_check::substitute_expr(guard, var, &root);
        sym_surd::sym_expr(&substituted).is_some_and(|value| {
            sym_surd::nonzero(domain, value.den()) && value.is_zero_mod(zeros).unwrap_or(false)
        })
    })
}

fn zero_mod(
    poly: &crate::poly::multivar::MultiPoly,
    zeros: &[crate::poly::multivar::MultiPoly],
) -> bool {
    poly.is_zero() || zeros.iter().any(|zero| sym_surd::divisible(poly, zero))
}

fn rational(value: &QuadSurd) -> Option<Rat> {
    if value.b().is_zero() {
        Some(value.a().clone())
    } else {
        None
    }
}
