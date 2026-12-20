//! Textbook step assembly for function analysis: intercepts, derivatives, summary.

use crate::ast::{
    Answer, CalcKind, CalcLine, Confidence, Expr, FuncKind, FunctionAnalysis, LimitDir, Obligation,
    RelOp, StepDetail, StepKind, SymbolId,
};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::eval_chain::equality_line;
use super::kernels::{KernelOutcome, KernelStep};
use super::m4_complex_steps::assemble;
use super::m4_series_conic_steps::derivative_detail;
use super::poly_extract::rat_expr;

/// Builds the three-step chain: domain/intercepts, derivatives, property summary.
pub(super) fn build_outcome(
    problem: &Expr,
    function: &Expr,
    var: &SymbolId,
    result: FunctionAnalysis,
) -> Option<KernelOutcome> {
    let obligation = identity_obligation(problem);
    let mut steps = Vec::new();
    let corner = absolute_corner(function, var);
    let intercepts = intercept_lines(&result);
    if !intercepts.is_empty() {
        steps.push(conclusion_step(
            problem.clone(),
            obligation.clone(),
            Some(StepDetail::Calculations(intercepts)),
            "func_domain_intercepts",
        ));
    }
    if let Some(detail) = derivative_detail(function, var, &result) {
        let mut step = conclusion_step(
            problem.clone(),
            obligation,
            Some(detail),
            derivative_rule(function, var),
        );
        if let Some((point, _)) = &corner {
            step.args.push(Expr::rel(
                RelOp::Neq,
                Expr::Symbol(var.clone()),
                point.clone(),
            ));
        }
        steps.push(step);
    }
    steps.push(conclusion_step(
        problem.clone(),
        Obligation::FunctionAnalysisCheck,
        extremum_detail(function, &result, corner).or_else(|| asymptote_detail(function, var)),
        "func_analyze_properties",
    ));
    assemble(steps, Some(Answer::FunctionAnalysis(result)))
}

fn extremum_detail(
    function: &Expr,
    result: &FunctionAnalysis,
    corner: Option<(Expr, Rat)>,
) -> Option<StepDetail> {
    let [point] = result.extrema.as_slice() else {
        return None;
    };
    let var = &result.var;
    let x = Expr::Symbol(var.clone());
    let f = |order, arg| Expr::func_call(SymbolId::new("f"), order, vec![arg]);
    let value = CalcLine {
        lhs: Some(f(0, point.x.clone())),
        ..equality_line(vec![
            super::ode::substitute(function, var, &point.x),
            point.y.clone(),
        ])
    };
    if let Some((at, slope)) = corner {
        let side = |dir, number| CalcLine {
            lhs: Some(Expr::limit(
                f(1, x.clone()),
                Some(var.clone()),
                at.clone(),
                dir,
            )),
            ..equality_line(vec![rat_expr(&number)])
        };
        return Some(StepDetail::Calculations(vec![
            side(LimitDir::Left, slope.neg_val()),
            side(LimitDir::Right, slope),
            value,
        ]));
    }
    quadratic_detail(function, var, &point.x, value)
}

fn quadratic_detail(
    function: &Expr,
    var: &SymbolId,
    root: &Expr,
    value: CalcLine,
) -> Option<StepDetail> {
    let poly = UniPoly::from_expr(function, var).ok()??;
    if poly.degree() != Some(2) {
        return None;
    }
    let first = poly.derivative().ok()?;
    let curvature = first.coeff(1);
    let sign = if curvature.is_positive() {
        RelOp::Gt
    } else {
        RelOp::Lt
    };
    let x = Expr::Symbol(var.clone());
    let derivative = Expr::func_call(SymbolId::new("f"), 2, vec![x.clone()]);
    let quotient = Expr::mul(vec![
        rat_expr(&first.coeff(0).neg_val()),
        Expr::pow(rat_expr(&curvature), Expr::int(-1)),
    ]);
    Some(StepDetail::Calculations(vec![
        equality_line(vec![Expr::rel(RelOp::Eq, first.to_expr(var), Expr::int(0))]),
        CalcLine {
            lhs: Some(x),
            ..equality_line(vec![quotient, root.clone()])
        },
        value,
        CalcLine {
            kind: CalcKind::Deriv,
            lhs: Some(derivative.clone()),
            var: Some(var.clone()),
            formula: Some(Expr::deriv(function.clone(), Some(var.clone()), 2)),
            chain: vec![rat_expr(&curvature)],
            confidence: Confidence::Proved,
        },
        equality_line(vec![Expr::rel(sign, derivative, Expr::int(0))]),
    ]))
}

fn limit_line(body: &Expr, var: &SymbolId, point: Expr, dir: LimitDir, value: Expr) -> CalcLine {
    CalcLine {
        kind: CalcKind::Limit {
            indeterminate: None,
        },
        lhs: None,
        var: Some(var.clone()),
        formula: Some(Expr::limit(body.clone(), Some(var.clone()), point, dir)),
        chain: vec![value],
        confidence: Confidence::Proved,
    }
}

fn asymptote_detail(function: &Expr, var: &SymbolId) -> Option<StepDetail> {
    if let Expr::Func(FuncKind::Ln | FuncKind::Log10, args) = function
        && let [arg] = args.as_slice()
    {
        let line = UniPoly::from_expr(arg, var).ok()??;
        if line.degree() != Some(1) {
            return None;
        }
        let pole = super::functions::roots_from_poly(&line).ok()?.pop()?;
        let dir = if line.coeff(1).is_positive() {
            LimitDir::Right
        } else {
            LimitDir::Left
        };
        return Some(StepDetail::Calculations(vec![limit_line(
            function,
            var,
            pole,
            dir,
            Expr::neg_infinity(),
        )]));
    }
    // The reduced denominator is monic, so the remainder determines the sign on the right.
    let form = crate::poly::rational::extract_rational(function, var).ok()??;
    if form.denom.degree() != Some(1) || form.numer.degree() != Some(1) {
        return None;
    }
    let (quotient, remainder) = form.numer.checked_div_rem(&form.denom).ok()?;
    let horizontal = quotient.to_expr(var);
    let pole = super::poly_extract::rat_expr(&form.denom.coeff(0).neg_val());
    let split = Expr::add(vec![
        horizontal.clone(),
        Expr::mul(vec![
            remainder.to_expr(var),
            Expr::pow(form.denom.to_expr(var), Expr::int(-1)),
        ]),
    ]);
    let mut lines = Vec::with_capacity(5);
    if crate::display_ast::expr_to_display(function) != crate::display_ast::expr_to_display(&split)
    {
        lines.push(CalcLine {
            var: Some(var.clone()),
            ..equality_line(vec![function.clone(), split.clone()])
        });
    }
    let limit = |at, dir, value| limit_line(&split, var, at, dir, value);
    let (left, right) = if remainder.coeff(0).is_positive() {
        (Expr::neg_infinity(), Expr::infinity())
    } else {
        (Expr::infinity(), Expr::neg_infinity())
    };
    lines.extend([
        limit(pole.clone(), LimitDir::Left, left),
        limit(pole, LimitDir::Right, right),
        limit(Expr::neg_infinity(), LimitDir::Both, horizontal.clone()),
        limit(Expr::infinity(), LimitDir::Both, horizontal),
    ]);
    Some(StepDetail::Calculations(lines))
}

// Only |ax+b|+c with a nonzero slope guarantees a corner at the inner zero.
fn absolute_corner(function: &Expr, var: &SymbolId) -> Option<(Expr, Rat)> {
    let absolute = match function {
        Expr::Add(terms) => match terms.as_slice() {
            [c, f] if super::steps_m1_arith::numeric(c).is_some() => f,
            [f, c] if super::steps_m1_arith::numeric(c).is_some() => f,
            _ => return None,
        },
        f => f,
    };
    let Expr::Func(FuncKind::Abs, args) = absolute else {
        return None;
    };
    let [inner] = args.as_slice() else {
        return None;
    };
    let poly = UniPoly::from_expr(inner, var).ok()??;
    if poly.degree() != Some(1) {
        return None;
    }
    Some((
        super::functions::roots_from_poly(&poly).ok()?.pop()?,
        poly.coeff(1).abs(),
    ))
}

fn derivative_rule(function: &Expr, var: &SymbolId) -> &'static str {
    if let Expr::Func(FuncKind::Sqrt, args) = function
        && let [Expr::Add(terms)] = args.as_slice()
        && matches!(terms.as_slice(),
            [Expr::Symbol(x), c] | [c, Expr::Symbol(x)]
                if x == var && super::steps_m1_arith::numeric(c).is_some())
    {
        return "func_translated_sqrt";
    }
    "func_deriv_extrema"
}

fn identity_obligation(problem: &Expr) -> Obligation {
    if matches!(problem, Expr::Rel(RelOp::Eq, _, _)) {
        Obligation::EqAddSub
    } else {
        Obligation::ExprIdentity
    }
}

fn conclusion_step(
    after: Expr,
    obligation: Obligation,
    detail: Option<StepDetail>,
    rule: &'static str,
) -> KernelStep {
    KernelStep {
        after,
        obligation,
        args: Vec::new(),
        kind: StepKind::Conclusion,
        rule: Some(rule),
        detail,
        substeps: Vec::new(),
    }
}

/// Intercept lines: `f_0 = f(0)` plus `x_k = root_k` rows (capped at 6 total).
/// When intercepts are absent, shows up to 4 discovered asymptote rows (`x_a*` / `y_a*`)
/// so the domain/property step is never silently omitted.
fn intercept_lines(result: &FunctionAnalysis) -> Vec<CalcLine> {
    let mut lines = Vec::new();
    if let Some(intercept) = &result.y_intercept {
        lines.push(chain_line("f_0", intercept));
    }
    let root_cap = 6usize.saturating_sub(lines.len());
    for (index, root) in result.x_intercepts.iter().take(root_cap).enumerate() {
        lines.push(chain_line(&format!("x_{}", index + 1), root));
    }
    if lines.is_empty() {
        let (mut v_idx, mut h_idx) = (0usize, 0usize);
        for asym in result.asymptotes.iter().take(4) {
            if let Expr::Rel(RelOp::Eq, _, rhs) = &asym.expr {
                let label = match asym.kind {
                    crate::ast::AsymptoteKind::Vertical => {
                        v_idx += 1;
                        format!("x_a{v_idx}")
                    }
                    crate::ast::AsymptoteKind::Horizontal | crate::ast::AsymptoteKind::Oblique => {
                        h_idx += 1;
                        format!("y_a{h_idx}")
                    }
                };
                lines.push(chain_line(&label, rhs));
            }
        }
    }
    lines
}

fn chain_line(name: &str, value: &Expr) -> CalcLine {
    CalcLine {
        kind: CalcKind::ExprChain,
        lhs: Some(Expr::Symbol(SymbolId::new(name))),
        var: None,
        formula: None,
        chain: vec![value.clone()],
        confidence: Confidence::Proved,
    }
}
