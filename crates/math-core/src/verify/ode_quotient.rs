//! On each regular component A/B > 0 and sqrt(|A|)/sqrt(|B|) is its positive root.
use super::super::domain_check;
use super::{Expr, OdeSolution, RelOp, SymbolId, VerificationContext};
use crate::ast::{BaseSet, Completeness, Constraint, FuncKind as F};
use crate::poly::unipoly::{UniPoly, total_polynomial};

pub(super) fn stationary(eq: &Expr, y: &SymbolId, value: &Expr) -> bool {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return false;
    };
    let Expr::Func(F::Sqrt, args) = r.as_ref() else {
        return false;
    };
    let [Expr::Mul(parts)] = args.as_slice() else {
        return false;
    };
    let [num, Expr::Pow(den, k)] = parts.as_slice() else {
        return false;
    };
    if !matches!(l.as_ref(),Expr::Deriv{body,order:1,..} if **body==Expr::Symbol(y.clone()))
        || **k != Expr::int(-1)
        || den.free_symbols().contains(y)
        || !total_polynomial(num)
        || !matches!(value, Expr::Int(_))
    {
        return false;
    }
    let at = domain_check::substitute_expr(num, y, value);
    super::super::exact_eval::constant_rational(&at).is_some_and(|v| v.is_zero())
}

fn radicand<'a>(e: &'a Expr, v: &SymbolId) -> Option<&'a Expr> {
    let Expr::Pow(base, k) = e else { return None };
    let Expr::Func(F::Sqrt, args) = base.as_ref() else {
        return None;
    };
    let [Expr::Func(F::Abs, inner)] = args.as_slice() else {
        return None;
    };
    let [p] = inner.as_slice() else { return None };
    if **k != Expr::int(-1) || !total_polynomial(p) {
        return None;
    }
    let q = UniPoly::from_expr(p, v).ok()??;
    (q.degree() == Some(2)
        && q.coeff(0).is_one()
        && q.coeff(1).is_zero()
        && q.coeff(2).neg_val().is_one())
    .then_some(p)
}

fn valid(
    ctx: &VerificationContext<'_>,
    h: &Expr,
    f: &Expr,
    y: &SymbolId,
    x: &SymbolId,
) -> Option<()> {
    let Expr::Rel(RelOp::Eq, l, r) = ctx.original_problem else {
        return None;
    };
    if !matches!(l.as_ref(),Expr::Deriv{body,var,order:1} if **body==Expr::Symbol(y.clone()) && var.as_ref().is_none_or(|z|z==x))
    {
        return None;
    }
    let a = radicand(h, y)?;
    let b = radicand(f, x)?;
    let ratio = Expr::mul(vec![a.clone(), Expr::pow(b.clone(), Expr::int(-1))]);
    if **r != Expr::func(F::Sqrt, vec![ratio])
        || ctx.active_domain.base_set != BaseSet::Real
        || x == y
    {
        return None;
    }
    domain_check::check_domain(
        ctx.active_domain,
        ctx.original_problem,
        ctx.original_problem,
    )
    .ok()?;
    domain_check::covers(ctx.active_domain, &Constraint::NonZero(a.clone())).then_some(())
}
pub(crate) fn separated(
    ctx: &VerificationContext<'_>,
    after: &Expr,
    y: &SymbolId,
    x: &SymbolId,
) -> bool {
    let Expr::Rel(RelOp::Eq, l, f) = after else {
        return false;
    };
    let Expr::Mul(parts) = l.as_ref() else {
        return false;
    };
    let [h, d] = parts.as_slice() else {
        return false;
    };
    *d == Expr::deriv(Expr::Symbol(y.clone()), Some(x.clone()), 1)
        && valid(ctx, h, f, y, x).is_some()
}
fn body<'a>(e: &'a Expr, v: &SymbolId) -> Option<&'a Expr> {
    match e {
        Expr::Integral {
            body,
            var: Some(z),
            bounds: None,
        } if z == v => Some(body),
        _ => None,
    }
}
pub(super) fn primitive(ctx: &VerificationContext<'_>, s: &OdeSolution) -> bool {
    let Expr::Rel(RelOp::Eq, l, r) = &s.relation else {
        return false;
    };
    let Expr::Add(parts) = l.as_ref() else {
        return false;
    };
    let (x, y) = (&s.independent_var, &s.dependent_var);
    if s.singular_solutions != [Expr::int(-1), Expr::int(1)]
        || s.completeness != Completeness::SoundOnly
        || !matches!(r.as_ref(),Expr::Symbol(k) if s.constants.as_slice()==std::slice::from_ref(k))
    {
        return false;
    }
    let [a, b] = parts.as_slice() else {
        return false;
    };
    [(a, b), (b, a)].into_iter().any(|(pos, neg)| {
        let Expr::Mul(v) = neg else { return false };
        let [minus, other] = v.as_slice() else {
            return false;
        };
        let (Some(h), Some(f)) = (body(pos, y), body(other, x)) else {
            return false;
        };
        *minus == Expr::int(-1) && valid(ctx, h, f, y, x).is_some()
    })
}
