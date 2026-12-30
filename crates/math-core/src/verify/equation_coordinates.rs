//! Reconstruct necessary equations from the original terms and certify each
//! preimage. Never use a claimed list of candidates to establish coverage.
use super::{domain_check, interval_scan, obligations::VerificationContext};
use crate::ast::{
    Answer, BaseSet, Completeness, Expr, RelOp, Step, StepDetail, SubProofRole, SymbolId,
    VerifyFailure,
};
use crate::canon::surd::QuadSurd as Q;
use crate::num::Rat;
use crate::poly::unipoly::{
    UniPoly as P,
    coordinate::{self, Shape as S},
};
use std::collections::BTreeSet;

struct Certificate {
    shape: S,
    poly: P,
    atom: Expr,
}

fn triple_norm(a: &P, b: &P, c: &P) -> Option<P> {
    let sum = a.checked_add(b).ok()?.checked_add(c).ok()?;
    let mut norm = sum.checked_mul(&sum).ok()?;
    for (p, q) in [(a, b), (a, c), (b, c)] {
        let term = p
            .checked_mul(q)
            .ok()?
            .checked_scale(&Rat::from_i64(4))
            .ok()?;
        norm = norm.checked_sub(&term).ok()?;
    }
    Some(norm)
}
fn reduction(s: &S, x: &SymbolId, e: &Expr) -> Option<(P, Expr)> {
    let p = match s {
        S::Nested(p, c) => {
            return Some((
                p.checked_mul(p)
                    .ok()?
                    .checked_sub(&P::constant(c.checked_pow(2).ok()?))
                    .ok()?,
                Expr::func(crate::ast::FuncKind::Abs, vec![Expr::Symbol(x.clone())]),
            ));
        }
        S::Common(c) => return common::reduction(c, x),
        S::Triple(a, b, c) => triple_norm(a, b, c)?,
        S::Power(n, a, b, c) => {
            return Some((
                P::from_coeffs(vec![c.clone(), b.clone(), a.clone()]).ok()?,
                Expr::pow(Expr::Symbol(x.clone()), Expr::int(*n)),
            ));
        }

        S::FracPower { p, m, n, rhs } => return power::reduction(p, *m, *n, rhs.as_ref()?, x, e),
        S::Variable(p, k, d) => {
            let m = k.checked_sub(&Rat::one()).ok()?;
            p.checked_mul(p)
                .ok()?
                .checked_sub(&d.checked_scale(&m).ok()?.checked_scale(&m).ok()?)
                .ok()?
        }
        S::Reciprocal { atom, a, b, c, .. } => {
            if b.is_zero() {
                return None;
            }
            return Some((
                P::from_coeffs(vec![b.clone(), c.clone(), a.clone()]).ok()?,
                atom.clone(),
            ));
        }
        S::Offset { atom, p, q, u, c } => {
            let (shift, remainder) = p.checked_sub(u).ok()?.checked_div_rem(q).ok()?;
            if !remainder.is_zero() || shift.degree().is_some_and(|d| d > 0) {
                return None;
            }
            return Some((
                P::from_coeffs(vec![
                    c.neg_val().checked_sub(&shift.coeff(0)).ok()?,
                    Rat::one(),
                    Rat::one(),
                ])
                .ok()?,
                atom.clone(),
            ));
        }
        S::Log {
            polynomial, atom, ..
        } => return Some((polynomial.clone(), atom.clone())),
    };
    Some((p, Expr::Symbol(x.clone())))
}

fn certificate(ctx: &VerificationContext<'_>, e: &Expr) -> Option<Certificate> {
    let x = ctx.target_var?;
    let shape = coordinate::parse(ctx.original_problem, x)?;
    let (poly, atom) = reduction(&shape, x, e)?;
    if !(1..=2).contains(&poly.degree()?) && !matches!(shape, S::Common(_) | S::Nested(..)) {
        return None;
    }
    let lhs = domain_check::substitute_expr(&poly.to_expr(x), x, &atom);
    if *e != Expr::rel(RelOp::Eq, lhs, Expr::int(0)) {
        return None;
    }
    Some(Certificate { shape, poly, atom })
}

fn domain(ctx: &VerificationContext<'_>, e: &Expr) -> bool {
    domain_check::intrinsic_only(ctx.active_domain, ctx.original_problem)
        && domain_check::records_zero_powers(ctx.active_domain, ctx.original_problem)
        && domain_check::check_domain(ctx.active_domain, ctx.original_problem, e).is_ok()
}
pub(super) fn implication(ctx: &VerificationContext<'_>, step: &Step) -> Option<bool> {
    if let Some(ok) = mixed::check(ctx, &step.after, None) {
        return Some(ok && super::chain_equiv::is_no_op(ctx.original_problem, &step.before));
    }
    let _ = certificate(ctx, &step.after)?;
    Some(
        domain(ctx, &step.after)
            && super::chain_equiv::is_no_op(ctx.original_problem, &step.before),
    )
}

pub(super) fn proof(ctx: &VerificationContext<'_>, step: &Step) -> Option<bool> {
    let Some(StepDetail::SubProof(p)) = &step.detail else {
        return None;
    };
    let c = certificate(ctx, &step.after)?;
    let [t] = p.target_vars.as_slice() else {
        return Some(false);
    };
    Some(
        p.role == SubProofRole::ReducedEquation
            && ctx.active_domain.base_set == BaseSet::Real
            && p.problem == Expr::rel(RelOp::Eq, c.poly.to_expr(t), Expr::int(0))
            && domain_check::intrinsic_only(&p.domain, &p.problem)
            && ((matches!(c.shape, S::FracPower { .. } | S::Log { .. })
                && matches!(
                    p.answer,
                    Answer::NoSolution {
                        base_set: BaseSet::Real
                    }
                ))
                || matches!(
                    p.answer,
                    Answer::RootSet {
                        completeness: Completeness::Complete,
                        ..
                    }
                ))
            && step.args == [Expr::Symbol(t.clone())]
            && (c.atom == Expr::Symbol(t.clone())
                || (ctx.prior_bindings.get(t) == Some(&c.atom)
                    && !c.atom.free_symbols().contains(t))),
    )
}
fn direct(s: &S, x: &Q) -> Option<bool> {
    let at = |p: &P| p.eval_surd(x).ok();
    match s {
        S::Triple(a, b, c) => {
            let (u, v, w) = (at(a)?, at(b)?, at(c)?);
            for q in [&u, &v, &w] {
                if q.sign_real().ok()?.is_lt() {
                    return Some(false);
                }
            }
            let diff = w.checked_sub(&u).ok()?.checked_sub(&v).ok()?;
            Some(
                !diff.sign_real().ok()?.is_lt()
                    && diff.checked_pow(2).ok()?
                        == u.checked_mul(&v)
                            .ok()?
                            .checked_mul(&Q::from_rat(&Rat::from_i64(4)))
                            .ok()?,
            )
        }
        S::Variable(p, k, d) => {
            let base = at(d)?;
            if !base.sign_real().ok()?.is_gt() || base == Q::from_rat(&Rat::one()) {
                return Some(false);
            }
            let m = Rat::one().checked_sub(k).ok()?;
            if m.is_zero() {
                return Some(at(p)?.is_zero());
            }
            let v = at(p)?.checked_div(&Q::from_rat(&m)).ok()?;
            Some(v.sign_real().ok()?.is_gt() && v.checked_pow(2).ok()? == base)
        }
        _ => None,
    }
}

fn inverse(p: &P, q: &P, n: u32, t: &Q) -> Option<Vec<(Expr, bool)>> {
    let value = t.checked_pow(n).ok()?;
    if !value.b().is_zero() {
        return None;
    }
    let equation = q.checked_scale(value.a()).ok()?.checked_sub(p).ok()?;
    let mut list = vec![];
    for x in interval_scan::roots_of(&equation)? {
        let d = q.eval_surd(&x).ok()?;
        let valid = !d.is_zero()
            && (n % 2 == 1 || !t.sign_real().ok()?.is_lt())
            && p.eval_surd(&x).ok()?.checked_div(&d).ok()? == value;
        list.push((x.to_expr(), valid))
    }
    Some(list)
}
fn log_preimage(p: &P, b: &Rat, t: &Q) -> Option<Expr> {
    if p.degree()? != 1 || !b.is_positive() || b.is_one() {
        return None;
    }
    if t.b().is_zero()
        && let Some(q @ 1..=16) = t.a().denom().to_i64()
        && let Some(root) = b.exact_nth_root(q as u32)
    {
        let n = i32::try_from(t.a().numer().to_i64()?)
            .ok()
            .filter(|n| (-32..=32).contains(n))?;
        let line = p
            .checked_sub(&P::constant(root.checked_pow(n).ok()?))
            .ok()?;
        return Some(interval_scan::roots_of(&line)?.pop()?.to_expr());
    }
    if !p.coeff(0).is_zero() || !p.coeff(1).is_one() {
        return None;
    }
    Some(Expr::pow(Q::from_rat(b).to_expr(), t.to_expr()))
}
fn sets(
    ctx: &VerificationContext<'_>,
    c: &Certificate,
) -> Option<(BTreeSet<Expr>, BTreeSet<Expr>)> {
    let mut keep = BTreeSet::new();
    let mut rejected = BTreeSet::new();
    for t in super::interval_roots::certified_cuts(&c.poly)? {
        if !c.poly.eval_surd(&t).ok()?.is_zero() {
            return None;
        }
        let candidates = match &c.shape {
            S::Nested(p, r) => {
                if t.sign_real().ok()?.is_lt() {
                    continue;
                }
                let value = p.eval_surd(&t).ok()?;
                if value != Q::from_rat(r) && value != Q::from_rat(&r.neg_val()) {
                    return None;
                }
                keep.insert(t.to_expr());
                keep.insert(Q::from_rat(&Rat::zero()).checked_sub(&t).ok()?.to_expr());
                continue;
            }
            S::Common(coord) => common::preimage(coord, &t)?,
            S::Power(n, ..) => power::power_preimage(*n, &t, &Rat::zero())?,
            S::Reciprocal { p, q, n, .. } if !t.is_zero() => inverse(p, q, *n, &t)?,
            S::Offset { p, q, .. } => inverse(p, q, 2, &t)?,
            S::Log { base, argument, .. } => {
                let x = log_preimage(argument, base, &t)?;
                let valid = if coordinate::needs_zero_power_guard(ctx.original_problem) {
                    let point = Q::try_from_expr(&x).ok()??;
                    interval_scan::in_intrinsic_domain(ctx, ctx.target_var?, &point)?
                } else {
                    true
                };
                vec![(x, valid)]
            }
            S::FracPower { p, .. } => power::back(p, &c.atom, &t)?,
            _ => vec![(t.to_expr(), direct(&c.shape, &t)?)],
        };
        for (x, valid) in candidates {
            if valid {
                keep.insert(x);
            } else {
                rejected.insert(x);
            }
        }
    }
    rejected.retain(|v| !keep.contains(v));
    Some((keep, rejected))
}
// A direct range contradiction holds wherever a principal root exists.
// Its sign restriction can stay implicit. Reciprocal holes cannot.
fn range_domain(ctx: &VerificationContext<'_>) -> bool {
    domain(ctx, ctx.original_problem)
        || (ctx.active_domain.base_set == BaseSet::Real
            && ctx.active_domain.constraints.is_empty()
            && super::root_poles::required(ctx.original_problem, BaseSet::Real)
                .iter()
                .all(|g| matches!(g, crate::ast::Constraint::NonNegative(_))))
}

pub(super) fn empty(ctx: &VerificationContext<'_>, step: &Step) -> Option<bool> {
    let no_solution = matches!(
        ctx.answer,
        Some(Answer::NoSolution {
            base_set: BaseSet::Real
        })
    );
    if step.after == *ctx.original_problem
        && let S::FracPower { m, n, rhs, .. } =
            coordinate::parse(ctx.original_problem, ctx.target_var?)?
    {
        // The runner may flatten nested products inside the signed exponent.
        return Some(
            no_solution
                && step.args.is_empty()
                && super::chain_equiv::is_no_op(ctx.original_problem, &step.before)
                && range_domain(ctx)
                && rhs.as_ref().is_none_or(|r| power::outside_range(m, n, r)),
        );
    }
    let c = certificate(ctx, &step.before)?;
    if !matches!(c.shape, S::FracPower { .. } | S::Log { .. }) {
        return None;
    }
    Some(
        no_solution
            && step.before == step.after
            && domain(ctx, &step.before)
            && sets(ctx, &c).is_some_and(|(kept, rejected)| {
                kept.is_empty() && step.args.iter().eq(rejected.iter())
            }),
    )
}

pub(super) fn filter(
    ctx: &VerificationContext<'_>,
    step: &Step,
    discarded: &[Expr],
) -> Option<Option<VerifyFailure>> {
    if let Some(ok) = mixed::check(ctx, &step.before, ctx.answer) {
        return Some(
            (!ok || ctx.answer.is_none() || step.before != step.after || !discarded.is_empty())
                .then_some(VerifyFailure::NonZeroResidual),
        );
    }
    let cert = certificate(ctx, &step.before)?;
    let failure = Some(VerifyFailure::NonZeroResidual);
    let Some(Answer::RootSet {
        roots,
        completeness: Completeness::Complete,
    }) = ctx.answer
    else {
        return Some(failure);
    };
    if let S::Common(c) = &cert.shape
        && cert.poly.degree() == Some(3)
    {
        let valid = ctx.active_domain.base_set == BaseSet::Real
            && domain(ctx, &step.before)
            && step.before == step.after
            && discarded.is_empty()
            && common::cubic(c, roots) == Some(true);
        return Some((!valid).then_some(VerifyFailure::NonZeroResidual));
    }
    let Some((mut keep, mut reject)) = sets(ctx, &cert) else {
        return Some(failure);
    };
    let multiplicity = if matches!(cert.shape, S::Log { .. }) && cert.poly.degree() == Some(2) {
        let Ok(common) = cert
            .poly
            .derivative()
            .and_then(|d| cert.poly.checked_gcd(&d))
        else {
            return Some(failure);
        };
        if common.degree() == Some(1) { 2 } else { 1 }
    } else {
        1
    };
    let valid = ctx.active_domain.base_set == BaseSet::Real
        && domain(ctx, &step.before)
        && step.before == step.after
        && !roots.is_empty()
        && roots.len() == keep.len()
        && discarded.len() == reject.len()
        && roots
            .iter()
            .all(|r| r.multiplicity == multiplicity && keep.remove(&r.expr))
        && discarded.iter().all(|v| reject.remove(v));
    Some(if valid { None } else { failure })
}

#[path = "equation_common.rs"]
mod common;
#[path = "equation_mixed.rs"]
mod mixed;

#[path = "equation_power_preimage.rs"]
mod power;
