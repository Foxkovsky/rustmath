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
fn isolated(p: &P, n: i32, a: &Rat, c: &Rat) -> Option<P> {
    let target = c.neg_val().checked_div(a).ok()?;
    if n % 2 == 0 && target.is_negative() {
        return None;
    }
    p.checked_sub(&P::constant(target.checked_pow(n).ok()?))
        .ok()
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
fn reduction(s: &S, x: &SymbolId) -> Option<(P, Expr)> {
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
        S::Isolated(p, n, a, c) => isolated(p, *n, a, c)?,
        S::FracPower { p, m, n, a, c } => return frac_power_reduction(p, *m, *n, a, c, x),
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
    let (poly, atom) = reduction(&shape, x)?;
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
            && matches!(
                p.answer,
                Answer::RootSet {
                    completeness: Completeness::Complete,
                    ..
                }
            )
            && step.args == [Expr::Symbol(t.clone())]
            && (c.atom == Expr::Symbol(t.clone())
                || (ctx.prior_bindings.get(t) == Some(&c.atom)
                    && !c.atom.free_symbols().contains(t))),
    )
}
fn direct(s: &S, x: &Q) -> Option<bool> {
    let at = |p: &P| p.eval_surd(x).ok();
    match s {
        S::Isolated(p, n, a, c) => {
            let t = Q::from_rat(&c.neg_val().checked_div(a).ok()?);
            Some(at(p)? == t.checked_pow(*n as u32).ok()?)
        }
        S::FracPower { p, m, n, a, c } => {
            let rhs = c.neg_val().checked_div(a).ok()?;
            if rhs.is_negative() && (m.is_multiple_of(2) || n.is_multiple_of(2)) {
                return Some(false);
            }
            let pv = at(p)?;
            if n.is_multiple_of(2) && pv.sign_real().ok()?.is_lt() {
                return Some(false);
            }
            let lhs_pow = pv.checked_pow(*m).ok()?;
            let rhs_pow = Q::from_rat(&rhs.checked_pow(i32::try_from(*n).ok()?).ok()?);
            Some(lhs_pow == rhs_pow)
        }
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
    if t.b().is_zero() && t.a().is_integer() {
        let n = i32::try_from(t.a().numer().to_i64()?)
            .ok()
            .filter(|n| (-32..=32).contains(n))?;
        let line = p.checked_sub(&P::constant(b.checked_pow(n).ok()?)).ok()?;
        return Some(interval_scan::roots_of(&line)?.pop()?.to_expr());
    }
    if !p.coeff(0).is_zero() || !p.coeff(1).is_one() {
        return None;
    }
    Some(Expr::pow(Q::from_rat(b).to_expr(), t.to_expr()))
}
fn sets(c: &Certificate) -> Option<(BTreeSet<Expr>, BTreeSet<Expr>)> {
    let mut keep = BTreeSet::new();
    let mut rejected = BTreeSet::new();
    for t in interval_scan::roots_of(&c.poly)? {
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
            S::Power(n, ..) => power_preimage(*n, &t)?,
            S::Reciprocal { p, q, n, .. } if !t.is_zero() => inverse(p, q, *n, &t)?,
            S::Offset { p, q, .. } => inverse(p, q, 2, &t)?,
            S::Log { base, argument, .. } => vec![(log_preimage(argument, base, &t)?, true)],
            S::FracPower { p, m, n, a, c }
                if p.degree()? > 1 && !(m % 2 == 1 && p.degree()? <= 2) =>
            {
                frac_power_preimage(p, *m, *n, a, c, &t)?
            }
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
    let Some((mut keep, mut reject)) = sets(&cert) else {
        return Some(failure);
    };
    let valid = ctx.active_domain.base_set == BaseSet::Real
        && domain(ctx, &step.before)
        && step.before == step.after
        && !roots.is_empty()
        && roots.len() == keep.len()
        && discarded.len() == reject.len()
        && roots
            .iter()
            .all(|r| r.multiplicity == 1 && keep.remove(&r.expr))
        && discarded.iter().all(|v| reject.remove(v));
    Some(if valid { None } else { failure })
}

#[path = "equation_common.rs"]
mod common;
#[path = "equation_mixed.rs"]
mod mixed;

fn power_preimage(n: i64, t: &Q) -> Option<Vec<(Expr, bool)>> {
    let negative = t.sign_real().ok()?.is_lt();
    if n % 2 == 0 && negative {
        return Some(vec![]);
    }
    let magnitude = if negative {
        Q::from_rat(&Rat::zero()).checked_sub(t).ok()?
    } else {
        t.clone()
    };
    let root = Expr::func(
        crate::ast::FuncKind::Root,
        vec![Expr::int(n), magnitude.to_expr()],
    );
    let mut out = Vec::new();
    if !negative {
        out.push((root.clone(), true));
    }
    if negative || n % 2 == 0 {
        out.push((Expr::mul(vec![Expr::int(-1), root]), true));
    }
    Some(out)
}

fn monomial_affine_degree(p: &P) -> Option<(u32, Rat, Rat)> {
    let deg = p.degree()?;
    if deg == 0 || (1..deg).any(|k| !p.coeff(k).is_zero()) {
        return None;
    }
    Some((u32::try_from(deg).ok()?, p.coeff(deg), p.coeff(0)))
}

fn frac_power_reduction(
    p: &P,
    m: u32,
    n: u32,
    a: &Rat,
    c: &Rat,
    x: &SymbolId,
) -> Option<(P, Expr)> {
    let rhs = c.neg_val().checked_div(a).ok()?;
    if rhs.is_negative() && (m.is_multiple_of(2) || n.is_multiple_of(2)) {
        return None;
    }
    let rhs_pow_n = rhs.checked_pow(i32::try_from(n).ok()?).ok()?;
    let atom_for = |d: u32| {
        if d == 1 {
            Expr::Symbol(x.clone())
        } else {
            Expr::pow(Expr::Symbol(x.clone()), Expr::int(i64::from(d)))
        }
    };
    if m == 2 {
        let (d, pd, p0) = monomial_affine_degree(p)?;
        let lin = P::from_coeffs(vec![p0, pd]).ok()?;
        let poly = lin
            .checked_mul(&lin)
            .ok()?
            .checked_sub(&P::constant(rhs_pow_n))
            .ok()?;
        return Some((poly, atom_for(d)));
    }
    let k = super::ineq_power_verify::exact_nth_root_rat(&rhs_pow_n, m)?;
    if m % 2 == 1 {
        if p.degree()? <= 2 {
            return Some((
                p.checked_sub(&P::constant(k)).ok()?,
                Expr::Symbol(x.clone()),
            ));
        }
        let (d, pd, p0) = monomial_affine_degree(p)?;
        let poly = P::from_coeffs(vec![p0.checked_sub(&k).ok()?, pd]).ok()?;
        return Some((poly, atom_for(d)));
    }
    let (d, pd, p0) = monomial_affine_degree(p)?;
    let lin = P::from_coeffs(vec![p0, pd]).ok()?;
    let k2 = k.checked_pow(2).ok()?;
    let poly = lin
        .checked_mul(&lin)
        .ok()?
        .checked_sub(&P::constant(k2))
        .ok()?;
    Some((poly, atom_for(d)))
}

fn rat_to_expr(v: &Rat) -> Expr {
    if v.is_integer() {
        Expr::Int(v.numer())
    } else {
        Expr::Rat(v.clone())
    }
}

fn frac_power_preimage(
    p: &P,
    m: u32,
    n: u32,
    a: &Rat,
    c: &Rat,
    t: &Q,
) -> Option<Vec<(Expr, bool)>> {
    let (d, pd, p0) = monomial_affine_degree(p)?;
    if !t.b().is_zero() {
        return None;
    }
    let rhs = c.neg_val().checked_div(a).ok()?;
    let rhs_pow_n = rhs.checked_pow(i32::try_from(n).ok()?).ok()?;
    let tv = t.a();
    let pv = pd.checked_mul(tv).ok()?.checked_add(&p0).ok()?;
    if pv.checked_pow(i32::try_from(m).ok()?).ok()? != rhs_pow_n {
        return None;
    }
    if n.is_multiple_of(2) && pv.is_negative() {
        return Some(vec![]);
    }
    if tv.is_zero() {
        return Some(vec![(Expr::int(0), true)]);
    }
    if d.is_multiple_of(2) && tv.is_negative() {
        return Some(vec![]);
    }
    if d == 2 {
        let pos = Q::from_sqrt_rat(tv).ok()?;
        let neg = pos.checked_mul(&Q::from_rat(&Rat::from_i64(-1))).ok()?;
        return Some(vec![(pos.to_expr(), true), (neg.to_expr(), true)]);
    }
    let root = if let Some(exact) = super::ineq_power_verify::exact_nth_root_rat(tv, d) {
        rat_to_expr(&exact)
    } else if tv.is_negative() {
        Expr::mul(vec![
            Expr::int(-1),
            Expr::root(Expr::int(i64::from(d)), rat_to_expr(&tv.neg_val())),
        ])
    } else {
        Expr::root(Expr::int(i64::from(d)), rat_to_expr(tv))
    };
    Some(if d.is_multiple_of(2) {
        vec![
            (root.clone(), true),
            (Expr::mul(vec![Expr::int(-1), root]), true),
        ]
    } else {
        vec![(root, true)]
    })
}
