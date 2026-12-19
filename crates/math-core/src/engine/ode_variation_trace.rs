//! Wronskian and parameter primitives for repeated characteristic roots.
use super::super::{
    deriv_rules,
    kernels::KernelStep,
    m4_ode_second_steps::chain_line,
    m4_ode_support::{kernel, kernel_with_detail},
};
use super::{Expr, FuncKind, OdeProblem, OdeSolution, SymbolId, Unsupported, canon};
use crate::ast::{CalcKind, CalcLine, Confidence, Obligation, OdeStepKind, StepDetail, StepKind};

pub(super) fn radical(e: &Expr) -> bool {
    matches!(e, Expr::Func(FuncKind::Sqrt, _)) || e.any_child(radical)
}

pub(super) fn rows(
    x: &SymbolId,
    [a, b]: [&Expr; 2],
    g: &Expr,
    w: &Expr,
    [u, v]: [&Expr; 2],
) -> Result<Vec<CalcLine>, Unsupported> {
    let d = |e: &Expr| deriv_rules::differentiate(e, x).map(|p| p.0);
    let raw = Expr::add(vec![
        Expr::mul(vec![a.clone(), d(b)?]),
        Expr::mul(vec![Expr::int(-1), b.clone(), d(a)?]),
    ]);
    let mut rows = vec![chain_line("W", vec![raw, canon(w)?])];
    for (name, sign, y, primitive) in [("u₁′", -1, b, u), ("u₂′", 1, a, v)] {
        let value = canon(&Expr::mul(vec![Expr::int(sign), primitive.clone()]))?;
        let ratio = Expr::mul(vec![
            Expr::int(sign),
            y.clone(),
            g.clone(),
            Expr::pow(w.clone(), Expr::int(-1)),
        ]);
        let integrand = canon(&d(&value)?)?;
        rows.push(chain_line(name, vec![ratio, integrand.clone()]));
        rows.push(CalcLine {
            kind: CalcKind::Antideriv,
            lhs: None,
            var: Some(x.clone()),
            formula: Some(Expr::integral(integrand, Some(x.clone()), None)),
            chain: vec![value],
            confidence: Confidence::Proved,
        });
    }
    Ok(rows)
}

pub(super) fn steps(
    p: &OdeProblem,
    s: &OdeSolution,
    y_h: Expr,
    y_p: Expr,
    rows: Vec<CalcLine>,
) -> Vec<KernelStep> {
    if rows.is_empty() {
        return vec![];
    }
    let mut first = kernel_with_detail(
        "ode_second_const_coeff",
        p.equation.clone(),
        Obligation::EqAddSub,
        Some(StepDetail::Calculations(rows)),
    );
    first.kind = StepKind::Conclusion;
    let combine = kernel(
        "ode_second_general",
        s.relation.clone(),
        Obligation::OdeStep {
            dependent: p.dependent.clone(),
            independent: p.independent.clone(),
            kind: OdeStepKind::Superposition { y_h, y_p },
        },
    );
    let check = kernel(
        "kernel_verify_answer",
        s.relation.clone(),
        Obligation::OdeCheck { form: s.form },
    );
    vec![first, combine, check]
}
