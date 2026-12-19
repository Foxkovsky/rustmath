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
    let quadratic = Expr::add(vec![
        Expr::mul(vec![Expr::int(-2), x.clone(), y.clone()]),
        Expr::mul(vec![
            Expr::add(vec![
                Expr::pow(x.clone(), Expr::int(2)),
                Expr::pow(y.clone(), Expr::int(2)),
            ]),
            t.clone(),
        ]),
    ]);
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
    } else {
        positive_sum(eq, &x).ok_or(bad.clone())?
    };
    same(&total, &Expr::mul(vec![mu, raw]))
        .then_some(())
        .ok_or(bad)
}
