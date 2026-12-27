//! Validate each change of expression without inferring validity from the
//! terminal chart. In particular squaring is conditional on both signs.
use super::{Expr, SymbolId, VerificationContext};
use crate::ast::{Step, StepKind};
use crate::num::Rat;
use crate::poly::unipoly::{UniPoly as P, coordinate::zero};
use crate::verify::{
    domain_check, exact_eval, ineq_shapes_rad, interval_scan, rational_eval, sturm,
};

pub(super) fn check(ctx: &VerificationContext<'_>, step: &Step) -> Option<bool> {
    if step.kind != StepKind::Transform
        || !matches!(
            step.rule.as_str(),
            "ineq_nonzero_power"
                | "ineq_square_positive"
                | "ineq_common_base"
                | "ineq_exp_compare_exponents"
        )
    {
        return None;
    }
    Some(reduction(ctx, step).is_some())
}

fn reduction(ctx: &VerificationContext<'_>, step: &Step) -> Option<()> {
    let v = ctx.target_var?;
    let (_, a, b) = interval_scan::rel_parts(&step.before)?;
    let (_, l, r) = interval_scan::rel_parts(&step.after)?;
    if !domain_check::records_zero_powers(ctx.active_domain, ctx.original_problem)
        || !domain_check::intrinsic_only(ctx.active_domain, ctx.original_problem)
    {
        return None;
    }
    domain_check::check_domain(ctx.active_domain, ctx.original_problem, &step.after).ok()?;
    match step.rule.as_str() {
        "ineq_nonzero_power" => {
            let (reduced, bases) = zero::reduce(ctx.original_problem)?;
            (step.before == *ctx.original_problem && !bases.is_empty() && reduced == step.after)
                .then_some(())
        }
        "ineq_square_positive" => square(v, a, b, l, r),
        "ineq_common_base" => {
            let (base, x, y) = increasing_base(l, r)?;
            check_exponent(v, a, &base, x)?;
            check_exponent(v, b, &base, y)
        }
        "ineq_exp_compare_exponents" => {
            let (_, x, y) = increasing_base(a, b)?;
            (l == x && r == y).then_some(())
        }
        _ => None,
    }
}

fn increasing_base<'a>(lhs: &'a Expr, rhs: &'a Expr) -> Option<(Rat, &'a Expr, &'a Expr)> {
    let (Expr::Pow(a, x), Expr::Pow(b, y)) = (lhs, rhs) else {
        return None;
    };
    let base = exact_eval::constant_rational(a)?;
    (*a == *b && base > Rat::one()).then_some((base, x, y))
}

fn check_exponent(v: &SymbolId, side: &Expr, g: &Rat, claimed: &Expr) -> Option<()> {
    let (base, exp) = match side {
        Expr::Pow(b, e) if exact_eval::constant_rational(b).is_some_and(|r| r.is_positive()) => {
            (exact_eval::constant_rational(b)?, (**e).clone())
        }
        _ => (exact_eval::constant_rational(side)?, Expr::int(1)),
    };
    let k = (-12..=12).find(|&k| g.checked_pow(k).ok().as_ref() == Some(&base))?;
    let expected = Expr::mul(vec![Expr::int(i64::from(k)), exp]);
    let (n, d) = rational_eval::univariate_fraction(claimed, &expected, v)?;
    (n.is_zero() && !d.is_zero()).then_some(())
}

fn square(v: &SymbolId, left: &Expr, right: &Expr, l: &Expr, r: &Expr) -> Option<()> {
    let (numer, inner, in_den) = ineq_shapes_rad::parse_rational_sqrt(left, v)?;
    let c = exact_eval::constant_rational(right)?;
    let p = |e: &Expr| P::from_expr(e, v).ok().flatten();
    let a = p(&numer)?;
    if !in_den
        || !c.is_positive()
        || !a.coeff(0).is_positive()
        || sturm::real_root_count(&a).ok()? != 0
    {
        return None;
    }
    // A real square root in a denominator is positive on the checked domain.
    let lhs = a.checked_mul(&a).ok()?;
    let rhs = p(&inner)?.checked_scale(&c.checked_pow(2).ok()?).ok()?;
    (p(l)? == lhs && p(r)? == rhs).then_some(())
}
