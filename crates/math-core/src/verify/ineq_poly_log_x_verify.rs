//! Independent TCB verification for `P(log_B(x)) op 0` exponential/power-log inequalities.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{
    BaseSet, Constraint, Domain, Expr, FuncKind, MathConst, RelOp, Step, SymbolId, VerifyFailure,
};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::exp_subst_eval::{const_base_primes, eval_const_exp_rat, rat_prime_vec, vec_ratio};
use super::interval_scan::{cell_samples, sorted_critical};
use super::{domain_check, obligations::VerificationContext};

fn log_parts(expr: &Expr) -> Option<(&Expr, Expr)> {
    match expr {
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => Some((&args[0], args[1].clone())),
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => Some((&args[0], Expr::int(10))),
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 => {
            Some((&args[0], Expr::Const(MathConst::E)))
        }
        _ => None,
    }
}

use super::interval_roots::certified_cuts as certified_roots;

fn find_log_x_base(expr: &Expr, var: &SymbolId) -> Option<Rat> {
    if let Some((arg, base)) = log_parts(expr) {
        let is_x = matches!(arg, Expr::Symbol(s) if s == var)
            || matches!(arg, Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && matches!(&a[0], Expr::Symbol(s) if s == var));
        if is_x {
            let b = eval_const_exp_rat(&base, 0)?;
            if b.is_positive() && !b.is_one() {
                return Some(b);
            }
        }
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(|x| find_log_x_base(x, var))
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            find_log_x_base(a, var).or_else(|| find_log_x_base(b, var))
        }
        _ => None,
    }
}

fn poly_in_log_x(expr: &Expr, var: &SymbolId, log_bp: &BTreeMap<i64, Rat>) -> Option<UniPoly> {
    if let Some(r) = eval_const_exp_rat(expr, 0) {
        return UniPoly::from_coeffs(vec![r]).ok();
    }
    if let Some((arg, base)) = log_parts(expr) {
        let base_ratio = vec_ratio(log_bp, &const_base_primes(&base)?)?;
        let arg_scale = match arg {
            Expr::Symbol(s) if s == var => Rat::one(),
            // find_log_x_base requires an actual log(x) or log(sqrt(x)).
            // Only on that strictly positive axis can we open even powers.
            Expr::Pow(b, k) if matches!(b.as_ref(),Expr::Symbol(x) if x==var) => {
                Rat::from_int(super::exact_eval::as_int(k)?.clone())
            }
            Expr::Func(FuncKind::Sqrt, a)
                if a.len() == 1 && matches!(&a[0], Expr::Symbol(s) if s == var) =>
            {
                Rat::new(Int::one(), Int::from_i64(2)).ok()?
            }
            _ => return None,
        };
        return UniPoly::from_coeffs(vec![Rat::zero(), arg_scale.checked_mul(&base_ratio).ok()?])
            .ok();
    }
    match expr {
        Expr::Add(xs) => xs.iter().try_fold(UniPoly::zero(), |acc, x| {
            acc.checked_add(&poly_in_log_x(x, var, log_bp)?).ok()
        }),
        Expr::Mul(xs) => xs
            .iter()
            .try_fold(UniPoly::from_coeffs(vec![Rat::one()]).ok()?, |acc, x| {
                acc.checked_mul(&poly_in_log_x(x, var, log_bp)?).ok()
            }),
        Expr::Pow(b, e) => {
            let k = eval_const_exp_rat(e, 0)
                .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
                .and_then(|v| u32::try_from(v).ok())
                .filter(|&k| (1..=4).contains(&k))?;
            let bp = poly_in_log_x(b, var, log_bp)?;
            (0..k).try_fold(UniPoly::from_coeffs(vec![Rat::one()]).ok()?, |acc, _| {
                acc.checked_mul(&bp).ok()
            })
        }
        _ => None,
    }
}

fn try_power_log_tcb(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
    base_r: &Rat,
    log_bp: &BTreeMap<i64, Rat>,
) -> Option<(RelOp, UniPoly)> {
    let c = eval_const_exp_rat(rhs, 0)?;
    if !c.is_positive() {
        return None;
    }
    let (inner, root_scale) = match lhs {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            (&a[0], Rat::new(Int::one(), Int::from_i64(2)).ok()?)
        }
        other => (other, Rat::one()),
    };
    let Expr::Pow(b, e) = inner else { return None };
    if !matches!(b.as_ref(), Expr::Symbol(s) if s == var) {
        return None;
    }
    let ep = poly_in_log_x(e, var, log_bp)?;
    let lhs_p = UniPoly::from_coeffs(vec![Rat::zero(), root_scale])
        .ok()?
        .checked_mul(&ep)
        .ok()?;
    let log_c = vec_ratio(&rat_prime_vec(&c)?, log_bp)?;
    let diff = lhs_p
        .checked_sub(&UniPoly::from_coeffs(vec![log_c]).ok()?)
        .ok()?;
    Some((
        if *base_r > Rat::one() {
            op
        } else {
            op.converse()
        },
        diff,
    ))
}

fn parse_poly_log(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<(RelOp, UniPoly, Rat)> {
    let base_r = find_log_x_base(left, var).or_else(|| find_log_x_base(right, var))?;
    let log_bp = rat_prime_vec(&base_r)?;
    if let Some((eff_op, poly)) = try_power_log_tcb(op, left, right, var, &base_r, &log_bp)
        .or_else(|| try_power_log_tcb(op.converse(), right, left, var, &base_r, &log_bp))
    {
        return Some((eff_op, poly, base_r));
    }
    if op == RelOp::Eq
        && let (Some(a), Some(b)) = (
            poly_in_log_x(left, var, &log_bp),
            poly_in_log_x(right, var, &log_bp),
        )
    {
        let residual = a.checked_sub(&b).ok()?;
        residual.degree()?;
        return Some((op, residual, base_r));
    }
    let (e0, direction) =
        super::exp_subst_common::prime_polynomial(left, right, |e| poly_in_log_x(e, var, &log_bp))?;
    if e0.degree()? > 4 {
        return None;
    }
    let effective = match direction {
        core::cmp::Ordering::Greater => op,
        core::cmp::Ordering::Less => op.converse(),
        core::cmp::Ordering::Equal => return None,
    };
    Some((effective, e0, base_r))
}

/// Pull every isolated level back to the original positive half-line.
/// A verified product reduction to an affine function of log_b(x) is
/// injective on its domain. The filter has already checked root membership.
pub(super) fn injective_reduction(problem: &Expr, reduced: &Expr, var: &SymbolId) -> bool {
    let (Expr::Rel(RelOp::Eq, l, r), Expr::Rel(RelOp::Eq, a, b)) = (problem, reduced) else {
        return false;
    };
    // Positivity of x is needed on the original domain, even if the
    // reduced equation introduces a bare log in place of log(x^2).
    find_log_x_base(problem, var).is_some()
        && parse_poly_log(RelOp::Eq, a, b, var).is_some_and(|(_, p, _)| p.degree() == Some(1))
        && (problem == reduced
            || super::exp_subst_common::verify_common_base_nonpoly(l, r, a, b, var))
}

pub(super) fn equation_roots(problem: &Expr, var: &SymbolId) -> Option<Vec<QuadSurd>> {
    let Expr::Rel(RelOp::Eq, l, r) = problem else {
        return None;
    };
    let (_, p, base) = parse_poly_log(RelOp::Eq, l, r, var)?;
    p.degree()?;
    let levels = sorted_critical(certified_roots(&p)?)?;
    levels
        .iter()
        .map(|t| super::ineq_chart::map(&base, t))
        .collect()
}

/// The sign is constant between consecutive images of the roots of P.
/// Keep x=0 as an excluded boundary. Evaluate a polynomial in each t-cell,
/// never a floating-point exponential at a sample chosen in x.
pub(super) struct LogGrid {
    pub(super) cuts: Vec<QuadSurd>,
    signs: Vec<Ordering>,
}

impl LogGrid {
    pub(super) fn build(op: RelOp, left: &Expr, right: &Expr, var: &SymbolId) -> Option<Self> {
        if matches!(op, RelOp::Eq | RelOp::Neq) {
            return None;
        }
        let (effective, poly, base) = parse_poly_log(op, left, right, var)?;
        let roots = sorted_critical(certified_roots(&poly)?)?;
        let mut signs = cell_samples(&roots)?
            .iter()
            .map(|t| {
                let sign = poly.eval_surd(t).ok()?.sign_real().ok()?;
                Some(if effective == op {
                    sign
                } else {
                    sign.reverse()
                })
            })
            .collect::<Option<Vec<_>>>()?;
        let mut images = roots
            .iter()
            .map(|t| super::ineq_chart::map(&base, t))
            .collect::<Option<Vec<_>>>()?;
        if base < Rat::one() {
            signs.reverse();
            images.reverse();
        }
        let mut cuts = vec![QuadSurd::from_rat(&Rat::zero())];
        cuts.extend(images);
        Some(Self { cuts, signs })
    }

    pub(super) fn at(&self, x: &QuadSurd) -> Option<Option<Ordering>> {
        if x.sign_real().ok()? != Ordering::Greater {
            return Some(None);
        }
        for (i, bound) in self.cuts.iter().skip(1).enumerate() {
            match x.cmp_real(bound).ok()? {
                Ordering::Less => return Some(Some(*self.signs.get(i)?)),
                Ordering::Equal => return Some(Some(Ordering::Equal)),
                Ordering::Greater => {}
            }
        }
        Some(Some(*self.signs.last()?))
    }
}

/// An empty answer has exactly the same domain obligations as a nonempty one.
/// The reduction requires a literal log(x) or log(sqrt(x)), so the x-axis
/// starts strictly above zero even when the latter guard is not normalized.
pub(super) fn check(ctx: &VerificationContext<'_>, step: &Step) -> Option<Option<VerifyFailure>> {
    let Expr::Rel(op, left, right) = ctx.original_problem else {
        return None;
    };
    let var = super::obligations::target_symbol(ctx, ctx.original_problem)?;
    if matches!(op, RelOp::Eq | RelOp::Neq) {
        return None;
    }
    let grid = LogGrid::build(*op, left, right, &var)?;
    let mut intrinsic = Domain::real();
    domain_check::collect_required(
        ctx.original_problem,
        BaseSet::Real,
        &mut intrinsic.constraints,
    );
    intrinsic.insert(Constraint::positive(Expr::Symbol(var.clone())));
    let ok = matches!(&step.detail, Some(crate::ast::StepDetail::SignChart {var:x,..}) if x==&var)
        && step.before == step.after
        && domain_check::entails_domain(&intrinsic, ctx.active_domain)
        && domain_check::entails_domain(ctx.active_domain, &intrinsic)
        && super::ineq_chart::valid_set(ctx, &var, grid.cuts.clone(), |x| {
            Some(grid.at(x)?.is_some_and(|s| op.accepts(s)))
        })
        .is_some();
    Some((!ok).then_some(VerifyFailure::IntervalSignMismatch))
}
