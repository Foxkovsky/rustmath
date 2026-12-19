//! Integrating factors for product potentials and quadratic homogeneous forms.
use super::super::{
    deriv_rules,
    m4_ode_support::{derivative, equation, kernel},
    ode_ivp,
};
use super::{KernelOutcome, OdeProblem, assemble, derivative_form};
use crate::ast::{
    Completeness, Expr, FuncKind, Obligation, OdeForm, OdeStepKind, RelOp, StepDetail,
};
use crate::canon::{canon, canon_expand};

fn square(a: Expr) -> Expr {
    Expr::pow(a, Expr::int(2))
}
fn factor(p: &OdeProblem, n: &Expr, m: &Expr) -> Option<(Expr, Expr, Vec<Expr>)> {
    let x = Expr::Symbol(p.independent.clone());
    let y = Expr::Symbol(p.dependent.clone());
    if *n == Expr::func(FuncKind::Tan, vec![x.clone()]) {
        let sec = Expr::func(FuncKind::Sec, vec![x.clone()]);
        let expected = Expr::add(vec![y.clone(), Expr::mul(vec![Expr::int(-1), sec])]);
        if *m != canon(&expected).ok()? {
            return None;
        }
        let product = Expr::mul(vec![y, Expr::func(FuncKind::Sin, vec![x.clone()])]);
        let phi = Expr::add(vec![product, Expr::mul(vec![Expr::int(-1), x.clone()])]);
        return Some((Expr::func(FuncKind::Cos, vec![x]), phi, vec![]));
    }
    if let Expr::Mul(items) = n {
        let sec = square(Expr::func(FuncKind::Sec, vec![y.clone()]));
        let v = items
            .iter()
            .find(|f| !f.free_symbols().contains(&p.dependent))?;
        let Expr::Add(parts) = v else { return None };
        let exp = Expr::pow(Expr::constant(crate::ast::MathConst::E), x.clone());
        if parts.len() != 2
            || !parts.contains(&exp)
            || !parts
                .iter()
                .any(|f| super::rat(f).is_some_and(|k| k.is_positive()))
        {
            return None;
        }
        if *n != canon(&Expr::mul(vec![v.clone(), sec])).ok()? {
            return None;
        }
        let dv = deriv_rules::differentiate(v, &p.independent).ok()?.0;
        let t = Expr::func(FuncKind::Tan, vec![y]);
        let expected = Expr::mul(vec![Expr::int(2), dv, t.clone()]);
        if canon_expand(&expected).ok()? != canon_expand(m).ok()? {
            return None;
        }
        return Some((v.clone(), Expr::mul(vec![square(v.clone()), t]), vec![]));
    }
    let sum = Expr::add(vec![square(x.clone()), square(y.clone())]);
    if canon(&sum).ok()? != *n
        || canon(&Expr::mul(vec![Expr::int(-2), x.clone(), y.clone()])).ok()? != *m
    {
        return None;
    }
    let phi = Expr::add(vec![
        y.clone(),
        Expr::mul(vec![
            Expr::int(-1),
            square(x),
            Expr::pow(y.clone(), Expr::int(-1)),
        ]),
    ]);
    Some((Expr::pow(y, Expr::int(-2)), phi, vec![Expr::int(0)]))
}

pub(super) fn solve(p: &OdeProblem) -> Option<KernelOutcome> {
    if p.order != 1 || !p.conditions.is_empty() || p.equation.node_count() > 96 {
        return None;
    }
    let (n, m) = derivative_form(&p.equation, &p.dependent, &p.independent, 1)?;
    let (mu, phi, singular) = factor(p, &n, &m)?;
    let relation = Expr::rel(RelOp::Eq, phi.clone(), Expr::Symbol(ode_ivp::constant()));
    let solution = ode_ivp::make_solution(
        p,
        OdeForm::Implicit,
        relation.clone(),
        vec![ode_ivp::constant()],
        singular,
        vec![],
        Completeness::SoundOnly,
    );
    let scaled = |f: Expr| canon(&Expr::mul(vec![mu.clone(), f])).ok();
    let (a, b) = (scaled(n)?, scaled(m)?);
    let eq = equation(Expr::add(vec![
        b.clone(),
        Expr::mul(vec![a.clone(), derivative(p)]),
    ]));
    let mut scale = kernel(
        "ode_linear_integrating_factor",
        eq,
        Obligation::OdeStep {
            dependent: p.dependent.clone(),
            independent: p.independent.clone(),
            kind: OdeStepKind::Algebraic { scale: Some(mu) },
        },
    );
    let mut checks = deriv_rules::derivative_rows(&b, &p.dependent, 1);
    checks.extend(deriv_rules::derivative_rows(&a, &p.independent, 1));
    scale.detail = Some(StepDetail::Calculations(checks));
    let total = equation(Expr::deriv(phi.clone(), Some(p.independent.clone()), 1));
    let integrate = kernel(
        "ode_first_exact",
        total,
        Obligation::OdeStep {
            dependent: p.dependent.clone(),
            independent: p.independent.clone(),
            kind: OdeStepKind::IntegratingFactor { mu: Expr::int(1) },
        },
    );
    let mut last = kernel(
        "ode_sep_integrate",
        relation,
        Obligation::OdeCheck {
            form: OdeForm::Implicit,
        },
    );
    let mut gradient = deriv_rules::derivative_rows(&phi, &p.independent, 1);
    gradient.extend(deriv_rules::derivative_rows(&phi, &p.dependent, 1));
    last.detail = Some(StepDetail::Calculations(gradient));
    assemble(vec![scale, integrate, last], p, solution)
}
