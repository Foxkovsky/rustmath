//! A potential must reproduce each differential coefficient with the same nonzero scale.
use super::{
    Expr, OdeSolution, Step, VerifyFailure, diff, relation_residual, substitute_ode, trig_equiv,
};
use crate::ast::{MathConst, SymbolId};

fn positive_sum(e: &Expr, x: &Expr) -> Option<Expr> {
    if let Expr::Add(parts) = e
        && parts.len() == 2
        && parts.contains(&Expr::pow(Expr::constant(MathConst::E), x.clone()))
        && parts.iter().any(|p| {
            super::super::exact_eval::constant_rational(p).is_some_and(|n| n.is_positive())
        })
    {
        return Some(e.clone());
    }
    let mut found = None;
    let _ = e.any_child(|v| {
        found = positive_sum(v, x);
        found.is_some()
    });
    found
}

pub(super) fn check(eq: &Expr, s: &OdeSolution, step: &Step) -> Result<(), VerifyFailure> {
    let bad = VerifyFailure::OdeMismatch;
    if let Some(root) = lost_equilibrium(eq, s)
        && !s.singular_solutions.contains(&root)
    {
        return Err(bad);
    }
    let x = Expr::Symbol(s.independent_var.clone());
    let y = Expr::Symbol(s.dependent_var.clone());
    let slope = SymbolId::new("#slope");
    let t = Expr::Symbol(slope.clone());
    let raw = substitute_ode(
        &relation_residual(eq),
        &s.dependent_var,
        &[y.clone(), t.clone()],
    )
    .ok_or(bad.clone())?;
    let same = |a: &Expr, b: &Expr| trig_equiv::equivalent_with_roots(a, b, eq);
    let quadratic = quadratic(&x, &y, &t);
    let inverse_square = same(&raw, &quadratic);
    if !inverse_square
        && !matches!(step.rule.as_str(), "ode_first_exact" | "ode_sep_integrate")
        && step.before
            != Expr::rel(
                crate::ast::RelOp::Eq,
                relation_residual(&s.relation),
                Expr::int(0),
            )
    {
        return Ok(());
    }
    gradient(eq, s, &x, y, t, raw, inverse_square)
}
fn quadratic(x: &Expr, y: &Expr, t: &Expr) -> Expr {
    Expr::add(vec![
        Expr::mul(vec![Expr::int(-2), x.clone(), y.clone()]),
        Expr::mul(vec![
            Expr::add(vec![
                Expr::pow(x.clone(), Expr::int(2)),
                Expr::pow(y.clone(), Expr::int(2)),
            ]),
            t.clone(),
        ]),
    ])
}
fn gradient(
    eq: &Expr,
    s: &OdeSolution,
    x: &Expr,
    y: Expr,
    t: Expr,
    raw: Expr,
    inverse_square: bool,
) -> Result<(), VerifyFailure> {
    let bad = VerifyFailure::OdeMismatch;
    let slope = SymbolId::new("#slope");
    let same = |a: &Expr, b: &Expr| trig_equiv::equivalent_with_roots(a, b, eq);
    if eq.free_symbols().contains(&slope) || s.relation.free_symbols().contains(&slope) {
        return Err(bad);
    }
    let f = relation_residual(&s.relation);
    let fx = diff::differentiate(&f, &s.independent_var).map_err(|_| bad.clone())?;
    let fy = diff::differentiate(&f, &s.dependent_var).map_err(|_| bad.clone())?;
    let total = Expr::add(vec![fx, Expr::mul(vec![fy, t])]);
    let mu = if inverse_square {
        if s.singular_solutions != [Expr::int(0)] {
            return Err(bad);
        }
        Expr::pow(y, Expr::int(-2))
    } else if same(&total, &raw) {
        return Ok(());
    } else if let Some(v) = positive_sum(eq, x) {
        v
    } else if let Some(scale) = periodic_scale(eq, &s.relation, x) {
        scale
    } else {
        let cosine = Expr::func(crate::ast::FuncKind::Cos, vec![x.clone()]);
        if !has_tangent(eq, &s.independent_var) {
            return Err(bad);
        }
        cosine
    };
    same(&total, &Expr::mul(vec![mu, raw]))
        .then_some(())
        .ok_or(bad)
}
fn periodic_scale(eq: &Expr, relation: &Expr, x: &Expr) -> Option<Expr> {
    use crate::ast::{FuncKind as F, RelOp};
    let Expr::Rel(RelOp::Eq, f, _) = relation else {
        return None;
    };
    let Expr::Mul(items) = f.as_ref() else {
        return None;
    };
    let [Expr::Func(kind, args), Expr::Pow(d, k)] = items.as_slice() else {
        return None;
    };
    let [u] = args.as_slice() else { return None };
    if **k != Expr::int(-1) {
        return None;
    }
    match kind {
        F::Sin if d.as_ref() == x => {
            fn tangent(e: &Expr, u: &Expr) -> bool {
                matches!(e,Expr::Func(F::Tan,args) if args.as_slice()==std::slice::from_ref(u))
                    || e.any_child(|v| tangent(v, u))
            }
            tangent(eq, u).then(|| {
                Expr::mul(vec![
                    Expr::func(F::Cos, args.clone()),
                    Expr::pow(x.clone(), Expr::int(-3)),
                ])
            })
        }
        F::Cos => {
            let plus = Expr::add(vec![Expr::int(1), Expr::func(F::Sin, args.clone())]);
            let den = Expr::add(vec![
                plus.clone(),
                Expr::mul(vec![x.clone(), items[0].clone()]),
            ]);
            // If 1+sin(u)=0, then cos(u)=0 and the denominator also vanishes.
            (**d == den)
                .then(|| Expr::mul(vec![Expr::int(-1), plus, Expr::pow(den, Expr::int(-2))]))
        }
        _ => None,
    }
}
// A separated logarithm cannot represent the equilibrium at its own pole.
fn lost_equilibrium(eq: &Expr, s: &OdeSolution) -> Option<Expr> {
    use crate::ast::{FuncKind, RelOp};
    use crate::poly::multivar::MultiPoly as P;
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    if !matches!(l.as_ref(), Expr::Deriv { order: 1, .. }) {
        return None;
    }
    let p = P::from_expr(r).ok()??;
    let coeffs = p.coeffs_in(&s.dependent_var);
    if p.degree_in(&s.dependent_var) != 1 || p.degree_in(&s.independent_var) < 2 {
        return None;
    }
    let c = coeffs
        .get(&0)?
        .checked_neg()
        .ok()?
        .exact_div(coeffs.get(&1)?)
        .ok()??;
    let root = c.as_constant()?;
    fn pole(e: &Expr, s: &OdeSolution, c: &P) -> bool {
        if let Expr::Func(FuncKind::Ln, args) = e
            && let [Expr::Func(FuncKind::Abs, v)] = args.as_slice()
            && let [arg] = v.as_slice()
        {
            return P::from_expr(arg)
                .ok()
                .flatten()
                .and_then(|p| p.substitute_var(&s.dependent_var, c).ok())
                .is_some_and(|p| p.is_zero());
        }
        e.any_child(|v| pole(v, s, c))
    }
    pole(&s.relation, s, &c).then(|| crate::canon::surd::QuadSurd::from_rat(root).to_expr())
}
fn has_tangent(e: &Expr, x: &SymbolId) -> bool {
    matches!(e,Expr::Func(crate::ast::FuncKind::Tan,args) if args.as_slice()==[Expr::Symbol(x.clone())])
        || e.any_child(|v| has_tangent(v, x))
}
