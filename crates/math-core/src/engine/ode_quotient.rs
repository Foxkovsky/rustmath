//! Local primitives on every connected component, including two negative radicands.
use super::{
    Answer, Constraint, Expr, FuncKind, KernelOutcome, OdeProblem, Reduced, RelOp, SymbolId, canon,
    trace,
};
use crate::poly::unipoly::UniPoly;

fn differential(e: &Expr, v: &SymbolId) -> Option<Expr> {
    let p = UniPoly::from_expr(e, v).ok()??;
    if p.degree() != Some(2)
        || !p.coeff(1).is_zero()
        || !p.coeff(0).is_one()
        || !p.coeff(2).neg_val().is_one()
    {
        return None;
    }
    let a = Expr::func(FuncKind::Abs, vec![e.clone()]);
    Some(Expr::pow(
        Expr::func(FuncKind::Sqrt, vec![a]),
        Expr::int(-1),
    ))
}
pub(super) fn solve(p: &OdeProblem) -> Option<KernelOutcome> {
    let Expr::Rel(RelOp::Eq, l, r) = &p.equation else {
        return None;
    };
    if !matches!(l.as_ref(), Expr::Deriv { order: 1, .. }) {
        return None;
    }
    let Expr::Func(FuncKind::Sqrt, args) = r.as_ref() else {
        return None;
    };
    let [Expr::Mul(parts)] = args.as_slice() else {
        return None;
    };
    let [a, Expr::Pow(b, k)] = parts.as_slice() else {
        return None;
    };
    if **k != Expr::int(-1) {
        return None;
    }
    let (x, y) = (&p.independent, &p.dependent);
    let h = differential(a, y)?;
    let f = differential(b, x)?;
    let r = Reduced {
        rule: "ode_sep_separate",
        argument: Expr::Symbol(y.clone()),
        left: Expr::integral(h.clone(), Some(y.clone()), None),
        right: Expr::integral(f.clone(), Some(x.clone()), None),
        h,
        f,
    };
    let mut out = trace(p, r, Expr::int(1), None)?;
    let Some(Answer::Ode(s)) = &mut out.answer else {
        return None;
    };
    s.singular_solutions = vec![Expr::int(-1), Expr::int(1)];
    out.guards.push(Constraint::NonZero(canon(a).ok()?));
    Some(out)
}
