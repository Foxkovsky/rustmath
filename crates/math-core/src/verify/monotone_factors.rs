//! Exact root coverage for a polynomial restricted to a monotone graph.
//!
//! At a candidate (r,f(r)), translate P(x,u) to that point. If its lowest
//! homogeneous part H of degree d divides the translation and has one
//! coefficient sign after orienting u, its only graph zero is r. Indeed
//! H(h,f(r+h)-f(r)) = h^d H(1,s*k) with s the orientation and k>0. As h
//! tends to zero, k tends to |f'(r)|>0, proving the exact order d.
//! A nonzero constant after every division proves exhaustiveness.

use super::{domain_check, exact_eval, obligations::VerificationContext};
use crate::{
    ast::{Answer, Completeness, Expr, FuncKind, MAX_EXPR_NODES, RelOp, SymbolId},
    canon::surd::QuadSurd,
    num::Rat,
    poly::multivar::{MultiPoly as P, total_degree},
};
use std::collections::BTreeSet;

fn decreasing(atom: &Expr, x: &SymbolId) -> Option<bool> {
    let (base, t) = match atom {
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => (&args[1], &args[0]),
        Expr::Pow(b, t) => (b.as_ref(), t.as_ref()),
        _ => return None,
    };
    if base.free_symbols().contains(x) {
        return None;
    }
    let base = P::from_expr(base).ok()??;
    let b = base.as_constant()?;
    if !b.is_positive() || b.is_one() {
        return None;
    }
    let affine = P::from_expr(t).ok()??;
    if affine.degree_in(x) != 1 {
        return None;
    }
    let coeffs = affine.coeffs_in(x);
    let slope = coeffs.get(&1)?.as_constant()?;
    Some(slope.is_negative() ^ (*b < Rat::one()))
}

fn translate(mut p: P, offsets: [(&SymbolId, &Rat); 2]) -> Option<P> {
    // A translated monomial of bidegree (i,j) can create (i+1)(j+1)
    // terms. Reject excessive work before either binomial expansion.
    p.terms().keys().try_fold(MAX_EXPR_NODES, |remaining, m| {
        let cost =
            offsets
                .iter()
                .filter(|(_, q)| !q.is_zero())
                .try_fold(1usize, |n, (name, _)| {
                    let degree = usize::try_from(m.get(*name).copied().unwrap_or_default()).ok()?;
                    n.checked_mul(degree.checked_add(1)?)
                })?;
        remaining.checked_sub(cost)
    })?;
    for (name, q) in offsets {
        if q.is_zero() {
            continue;
        }
        let shifted = P::var(name.clone())
            .checked_add(&P::constant(q.clone()))
            .ok()?;
        p = p.substitute_var(name, &shifted).ok()?;
    }
    Some(p)
}

fn peel(p: P, u: &SymbolId, reverse: bool) -> Option<(P, u8)> {
    let degree = p.terms().keys().map(total_degree).min()?;
    if degree == 0 {
        return None;
    }
    let mut same = None;
    let mut terms = std::collections::BTreeMap::new();
    for (monomial, c) in p.terms().iter().filter(|(m, _)| total_degree(m) == degree) {
        let odd = monomial.get(u).is_some_and(|k| k % 2 == 1);
        let negative = c.is_negative() ^ (reverse && odd);
        if same
            .replace(negative)
            .is_some_and(|previous| previous != negative)
        {
            return None;
        }
        terms.insert(monomial.clone(), c.clone());
    }
    let factor = P::from_terms(terms).ok()?;
    let q = p.exact_div(&factor).ok()??;
    Some((q, u8::try_from(degree).ok()?))
}

pub(super) fn check(ctx: &VerificationContext<'_>, x: &SymbolId) -> Option<bool> {
    let Expr::Rel(RelOp::Eq, a, b) = ctx.original_problem else {
        return None;
    };
    let Answer::RootSet {
        roots,
        completeness,
    } = ctx.answer?
    else {
        return None;
    };
    if roots.is_empty() {
        return None;
    }
    let u = SymbolId::new(format!("{}_value", x.as_str()));
    let mut graph = None;
    let diff = Expr::add(vec![
        (**a).clone(),
        Expr::mul(vec![Expr::int(-1), (**b).clone()]),
    ]);
    let lifted = diff.rewrite_scalar(&mut |node| {
        if graph.is_none() {
            graph = decreasing(node, x).map(|rev| (node.clone(), rev));
        }
        graph
            .as_ref()
            .and_then(|(atom, _)| (atom == node).then(|| Expr::Symbol(u.clone())))
    });
    let (atom, reverse) = graph?;
    let mut p = P::from_expr(&lifted).ok()??;
    let mut distinct = BTreeSet::new();
    let mut valid = *completeness == Completeness::Complete;
    for root in roots {
        if !root.expr.free_symbols().is_empty() {
            return None;
        }
        let r = exact_eval::constant_rational(&root.expr)?;
        if !distinct.insert(r.clone()) {
            return Some(false);
        }
        let at = QuadSurd::from_rat(&r);
        let y = exact_eval::eval_at_point(&atom, x, &at)?;
        if !y.b().is_zero() {
            return None;
        }
        let v = y.a();
        let shifted = translate(p, [(x, &r), (&u, v)])?;
        let (q, order) = peel(shifted, &u, reverse)?;
        valid &= order == root.multiplicity
            && domain_check::violated_constraint(ctx.active_domain, ctx.original_problem, x, &at)
                .is_none();
        p = translate(q, [(x, &r.neg_val()), (&u, &v.neg_val())])?;
    }
    p.as_constant().filter(|v| !v.is_zero()).map(|_| valid)
}
