//! Structured textbook steps for series tests, finite sums and conic sections.
//!
//! The series-test limit is a real verified sub-problem solved by the ordinary
//! limit planner, so every convergence certificate carries a checkable proof.

#![forbid(unsafe_code)]

use crate::ast::{
    CalcKind, CalcLine, Confidence, ConvergenceVerdict, Expr, LimitDir, Obligation, Opts,
    SeriesConvergence, SeriesTestKind, StepDetail, StepKind, SubProof, SubProofRole, SymbolId,
};

use super::kernels::KernelStep;
use super::limits_helpers::{rat_expr, substitute};

/// Exact `a(n+1) / a(n)` quotient for a series body.
pub(crate) fn shifted_ratio(body: &Expr, var: &SymbolId) -> Expr {
    let next = Expr::add(vec![Expr::Symbol(var.clone()), Expr::int(1)]);
    let shifted = substitute(body, var, &next);
    Expr::mul(vec![shifted, Expr::pow(body.clone(), Expr::int(-1))])
}

/// Limit expression identifying the chosen convergence test.
pub(crate) fn test_quotient(
    body: &Expr,
    var: &SymbolId,
    answer: &SeriesConvergence,
    comparison: Option<&Expr>,
) -> Option<Expr> {
    let candidate = match answer.test {
        SeriesTestKind::RootTest => super::series_conv::root_base(body, var)
            .or_else(|| super::series_conv::geometric_parts(body, var).map(|parts| parts.ratio))
            .unwrap_or_else(|| shifted_ratio(body, var)),
        SeriesTestKind::RatioTest | SeriesTestKind::Geometric => {
            super::series_conv::geometric_parts(body, var)
                .map(|parts| parts.ratio)
                .or_else(|| super::series::simplified_ratio(body, var))
                .unwrap_or_else(|| shifted_ratio(body, var))
        }
        SeriesTestKind::NthTermDivergence => body.clone(),
        SeriesTestKind::PSeries => {
            let power = super::series_conv::pseries_power(body, var)?;
            let scale = Expr::pow(Expr::Symbol(var.clone()), rat_expr(&power));
            Expr::mul(vec![body.clone(), scale])
        }
        SeriesTestKind::LimitComparison => Expr::mul(vec![
            body.clone(),
            Expr::pow(comparison?.clone(), Expr::int(-1)),
        ]),
        SeriesTestKind::AlternatingLeibniz => alternating_base(body, var)?,
        SeriesTestKind::IntegralTest
        | SeriesTestKind::DirectFinite
        | SeriesTestKind::Telescoping => return None,
    };
    Some(candidate)
}

/// Splits `(-1)^n * base` into the alternating factor and its base.
pub(crate) fn alternating_base(body: &Expr, var: &SymbolId) -> Option<Expr> {
    let Expr::Mul(items) = body else {
        return None;
    };
    let mut kept = Vec::new();
    let mut found = false;
    for item in items {
        let alt = match item {
            Expr::Pow(base, exponent) => {
                crate::canon::canon(base)
                    .ok()
                    .and_then(|v| super::series_conv::rat_value(&v))
                    == Some(crate::num::Rat::from_i64(-1))
                    && crate::poly::unipoly::total_polynomial(exponent)
                    && crate::poly::unipoly::UniPoly::from_expr(exponent, var)
                        .ok()
                        .flatten()
                        .is_some_and(|p| {
                            p.degree() == Some(1)
                                && p.coeff(1).abs().is_one()
                                && p.coeff(0).is_integer()
                        })
            }
            _ => false,
        };
        if alt {
            if found {
                return None;
            }
            found = true;
        } else {
            kept.push(item.clone());
        }
    }
    if !found {
        return None;
    }
    if kept.len() == 1 {
        return kept.pop();
    }
    Some(if kept.is_empty() {
        Expr::int(1)
    } else {
        Expr::mul(kept)
    })
}

/// Limit setup for a power-series radius, with a calculation fallback.
pub(crate) fn radius_detail(coeff: &Expr, var: &SymbolId) -> Option<StepDetail> {
    let quotient = crate::canon::canon(&shifted_ratio(coeff, var)).ok()?;
    limit_proof(quotient.clone(), var)
        .or_else(|| Some(super::m4_complex_steps::labelled_calculation("q", quotient)))
}

/// Faulhaber closed form for a polynomial body with concrete bounds.
pub(crate) fn poly_formula(body: &Expr, var: &SymbolId, lower: i64, upper: i64) -> Option<Expr> {
    let point = SymbolId::new("sum_upper");
    let formula = super::series::poly_closed(body, var, &point, lower)?;
    Some(substitute(&formula, &point, &Expr::int(upper)))
}

/// Explicit summand list as the last-resort exact closed form.
pub(crate) fn expanded_terms(body: &Expr, var: &SymbolId, lower: i64, upper: i64) -> Option<Expr> {
    if upper < lower {
        return None;
    }
    let mut terms = Vec::new();
    let mut index = lower;
    while index <= upper {
        terms.push(substitute(body, var, &Expr::int(index)));
        index = index.checked_add(1)?;
    }
    Some(Expr::add(terms))
}

/// Solves `lim_{var -> +infinity} body` and packages it as a series sub-proof.
pub(crate) fn limit_proof(body: Expr, var: &SymbolId) -> Option<StepDetail> {
    let problem = Expr::limit(body, Some(var.clone()), Expr::infinity(), LimitDir::Both);
    let solution = crate::engine::solve(&problem, &Opts::new()).ok()?;
    if solution.confidence != Confidence::Proved {
        return None;
    }
    // The limit planner may flatten powers before its first step; anchor the
    // compact proof on that exact starting form.
    let problem = solution
        .steps
        .first()
        .map(|step| step.before.clone())
        .unwrap_or(problem);
    Some(StepDetail::SubProof(Box::new(SubProof {
        role: SubProofRole::SeriesTestLimit,
        problem,
        method: solution.method,
        target_vars: vec![var.clone()],
        domain: solution.domain,
        steps: solution.steps,
        answer: solution.answer,
        confidence: solution.confidence,
    })))
}

/// Builds a conclusion step with an optional structured detail.
pub(crate) fn conclusion(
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

/// Geometric-series parameter card: first term, ratio and exact sum substitution.
fn geometric_detail(node: &Expr, answer: &SeriesConvergence) -> Option<StepDetail> {
    let Expr::Sum {
        body, var, lower, ..
    } = node
    else {
        return None;
    };
    let parts = super::series_conv::geometric_parts(body, var)?;
    let first = crate::canon::canon(&substitute(body, var, lower)).ok()?;
    let ratio = crate::canon::canon(&parts.ratio).ok()?;
    // Constant-zero series and ratio-1 degenerate shapes have no closed-form a_1/(1-r) quotient.
    if first == Expr::int(0) || ratio == Expr::int(1) {
        return None;
    }
    let first_name = match lower.as_ref() {
        Expr::Int(v) if v.to_i64() == Some(0) => "a_0",
        _ => "a_1",
    };
    let mut lines = vec![
        geometric_line(first_name, vec![first.clone()]),
        geometric_line("r", vec![parts.ratio.clone()]),
    ];
    if !matches!(answer.verdict, ConvergenceVerdict::Diverges)
        && let Some(total) = &answer.sum
    {
        let denominator = Expr::add(vec![
            Expr::int(1),
            Expr::mul(vec![Expr::int(-1), parts.ratio]),
        ]);
        if matches!(crate::canon::canon(&denominator), Ok(ref d) if *d != Expr::int(0)) {
            let formula = Expr::mul(vec![first, Expr::pow(denominator, Expr::int(-1))]);
            lines.push(geometric_line(
                "S",
                super::eval_chain::arith_eval_chain(&formula, total),
            ));
        }
    }
    Some(StepDetail::Calculations(lines))
}

fn geometric_line(name: &str, chain: Vec<Expr>) -> CalcLine {
    CalcLine {
        kind: CalcKind::ExprChain,
        lhs: Some(Expr::Symbol(SymbolId::new(name))),
        var: None,
        formula: None,
        chain,
        confidence: Confidence::Proved,
    }
}

/// Builds a two-step series derivation: test proof/detail, then final check.
pub(crate) fn two_step_series(
    node: &Expr,
    kind: crate::ast::SeriesCheckKind,
    detail: Option<StepDetail>,
    args: Vec<Expr>,
    rule: &'static str,
    answer: SeriesConvergence,
) -> Option<super::kernels::KernelOutcome> {
    let (test_rule, detail) = match answer.test {
        SeriesTestKind::Geometric => match geometric_detail(node, &answer) {
            Some(geo) => ("series_geometric_params", Some(geo)),
            None if matches!(detail, Some(StepDetail::SubProof(_))) => ("limit_infinity", detail),
            None if rule == "series_power_radius" => ("kernel_series_find_radius", detail),
            None => ("limit_infinity", detail),
        },
        SeriesTestKind::RootTest if geometric_detail(node, &answer).is_some() => {
            if matches!(detail, Some(StepDetail::SubProof(_))) {
                ("series_geometric_params", detail)
            } else {
                ("series_geometric_params", geometric_detail(node, &answer))
            }
        }
        _ if matches!(detail, Some(StepDetail::SubProof(_))) => ("limit_infinity", detail),
        _ if rule == "series_power_radius" => ("kernel_series_find_radius", detail),
        _ => ("limit_infinity", detail),
    };
    let mut test_step = conclusion(node.clone(), Obligation::ExprIdentity, detail, test_rule);
    test_step.args = args.clone();
    let mut final_step = conclusion(node.clone(), Obligation::SeriesCheck { kind }, None, rule);
    final_step.args = args;
    let steps = vec![test_step, final_step];
    super::m4_complex_steps::assemble(steps, Some(crate::ast::Answer::Series(answer)))
}

/// Builds a finite-sum step certified by `SumStep`.
pub(crate) fn sum_step(after: Expr, rule: &'static str) -> KernelStep {
    KernelStep {
        after,
        obligation: Obligation::SumStep,
        args: Vec::new(),
        kind: StepKind::Transform,
        rule: Some(rule),
        detail: None,
        substeps: Vec::new(),
    }
}

/// Builds a derivative calculation line for function analysis.
pub(crate) fn derivative_detail(
    function: &Expr,
    var: &SymbolId,
    result: &crate::ast::FunctionAnalysis,
) -> Option<StepDetail> {
    let (first, _) = super::deriv_rules::differentiate(function, var).ok()?;
    let simplified = super::poly_extract::rational_rewrite(&first, var)
        .ok()
        .flatten()
        .map(|rw| rw.after)
        .filter(|expr| expr != &first);
    let mut chain = vec![first];
    if let Some(s) = simplified {
        chain.push(s);
    }
    let mut lines = vec![CalcLine {
        kind: CalcKind::Deriv,
        lhs: Some(Expr::func_call(
            SymbolId::new("f"),
            1,
            vec![Expr::Symbol(var.clone())],
        )),
        var: Some(var.clone()),
        formula: Some(Expr::deriv(function.clone(), Some(var.clone()), 1)),
        chain,
        confidence: Confidence::Proved,
    }];
    if let Some(extra) = cubic_detail(function, var, result) {
        lines.extend(extra);
    }
    Some(StepDetail::Calculations(lines))
}

fn cubic_detail(
    function: &Expr,
    var: &SymbolId,
    result: &crate::ast::FunctionAnalysis,
) -> Option<Vec<CalcLine>> {
    use crate::ast::RelOp;
    use crate::poly::unipoly::UniPoly;
    let [left, right] = result.critical_points.as_slice() else {
        return None;
    };
    let poly = UniPoly::from_expr(function, var).ok()??;
    if poly.degree() != Some(3) || !poly.coeff(2).is_zero() || !poly.coeff(0).is_zero() {
        return None;
    }
    let first = poly.derivative().ok()?;
    let second = first.derivative().ok()?.to_expr(var);
    let leading = first.coeff(2);
    let offset = first.coeff(0).checked_div(&leading).ok()?;
    let x = Expr::Symbol(var.clone());
    let factor = Expr::add(vec![Expr::pow(x.clone(), Expr::int(2)), rat_expr(&offset)]);
    let relation = |a, op, b| CalcLine {
        kind: CalcKind::ExprChain,
        lhs: None,
        var: None,
        formula: None,
        chain: vec![Expr::rel(op, a, b)],
        confidence: Confidence::Proved,
    };
    let eq = |a, b| relation(a, RelOp::Eq, b);
    let neg = |v| Expr::mul(vec![Expr::int(-1), v]);
    let curvature = |point| {
        let value = substitute(&second, var, point);
        let sign = match super::functions_extrema::sign_at(&second, var, point)? {
            core::cmp::Ordering::Less => RelOp::Lt,
            core::cmp::Ordering::Greater => RelOp::Gt,
            core::cmp::Ordering::Equal => return None,
        };
        Some(relation(value, sign, Expr::int(0)))
    };
    Some(vec![
        eq(
            substitute(function, var, &neg(x.clone())),
            neg(function.clone()),
        ),
        eq(Expr::mul(vec![rat_expr(&leading), factor]), Expr::int(0)),
        eq(x.clone(), left.clone()),
        eq(x.clone(), right.clone()),
        CalcLine {
            kind: CalcKind::Deriv,
            lhs: None,
            var: Some(var.clone()),
            formula: Some(Expr::deriv(function.clone(), Some(var.clone()), 2)),
            chain: vec![second.clone()],
            confidence: Confidence::Proved,
        },
        curvature(left)?,
        curvature(right)?,
        eq(second, Expr::int(0)),
        eq(x, Expr::int(0)),
    ])
}

/// Completed-square form `A(x - h)^2 + C(y - k)^2 + F' = 0` and its constant-shift line.
pub(crate) fn completed_square_eq(
    coeffs: &super::conics::Coeffs,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<(Expr, CalcLine)> {
    if !coeffs.b.is_zero() || coeffs.a.is_zero() || coeffs.c.is_zero() {
        return None;
    }
    if coeffs.d.is_zero() && coeffs.e.is_zero() {
        return None;
    }
    let two = super::conics::rat(2);
    let h = super::conics::qdiv(&coeffs.d, &super::conics::qmul(&two, &coeffs.a).ok()?).ok()?;
    let k = super::conics::qdiv(&coeffs.e, &super::conics::qmul(&two, &coeffs.c).ok()?).ok()?;
    let ah2 = super::conics::qmul(&coeffs.a, &super::conics::qmul(&h, &h).ok()?).ok()?;
    let ck2 = super::conics::qmul(&coeffs.c, &super::conics::qmul(&k, &k).ok()?).ok()?;
    let rem = super::conics::qsub(&super::conics::qsub(&coeffs.f, &ah2).ok()?, &ck2).ok()?;
    let shifted = |var: &SymbolId, shift: &crate::canon::surd::QuadSurd| {
        if shift.is_zero() {
            Expr::pow(Expr::Symbol(var.clone()), Expr::int(2))
        } else {
            Expr::pow(
                Expr::add(vec![Expr::Symbol(var.clone()), super::conics::qexpr(shift)]),
                Expr::int(2),
            )
        }
    };
    let lhs = super::conics::sum_terms(vec![
        super::conics::term(&coeffs.a, vec![shifted(x, &h)]),
        super::conics::term(&coeffs.c, vec![shifted(y, &k)]),
        super::conics::term(&rem, Vec::new()),
    ]);
    let shift_line = completed_const_shift_line(&coeffs.f, &ah2, &ck2, &rem);
    Some((
        Expr::rel(crate::ast::RelOp::Eq, lhs, Expr::int(0)),
        shift_line,
    ))
}

/// Shows the exact constant shift `F - A*h^2 - C*k^2 = F'` during square completion.
fn completed_const_shift_line(
    f: &crate::canon::surd::QuadSurd,
    ah2: &crate::canon::surd::QuadSurd,
    ck2: &crate::canon::surd::QuadSurd,
    rem: &crate::canon::surd::QuadSurd,
) -> CalcLine {
    let neg_term = |val: &crate::canon::surd::QuadSurd| {
        Expr::mul(vec![Expr::int(-1), super::conics::qexpr(val)])
    };
    let mut sum_parts = Vec::with_capacity(3);
    if !f.is_zero() || (ah2.is_zero() != ck2.is_zero()) {
        sum_parts.push(super::conics::qexpr(f));
    }
    if !ah2.is_zero() {
        sum_parts.push(neg_term(ah2));
    }
    if !ck2.is_zero() {
        sum_parts.push(neg_term(ck2));
    }
    let raw_const = if sum_parts.len() >= 2 {
        Expr::add(sum_parts)
    } else {
        sum_parts.pop().unwrap_or_else(|| Expr::int(0))
    };
    let rem_expr = super::conics::qexpr(rem);
    let mut chain = vec![raw_const];
    if chain.last().is_some_and(|prev| {
        prev != &rem_expr
            && crate::display_ast::expr_to_display(prev)
                != crate::display_ast::expr_to_display(&rem_expr)
    }) {
        chain.push(rem_expr);
    }
    CalcLine {
        kind: CalcKind::ExprChain,
        lhs: None,
        var: None,
        formula: None,
        chain,
        confidence: Confidence::Proved,
    }
}

/// True when completing the square only rewrites the same polynomial residual.
pub(crate) fn same_residual(left: &Expr, right: &Expr) -> bool {
    let residual = |equation: &Expr| {
        let Expr::Rel(crate::ast::RelOp::Eq, lhs, rhs) = equation else {
            return None;
        };
        let difference = Expr::add(vec![
            lhs.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), rhs.as_ref().clone()]),
        ]);
        crate::canon::canon_expand(&difference).ok()
    };
    match (residual(left), residual(right)) {
        (Some(a), Some(b)) => match (
            crate::poly::multivar::MultiPoly::from_expr(&a)
                .ok()
                .flatten(),
            crate::poly::multivar::MultiPoly::from_expr(&b)
                .ok()
                .flatten(),
        ) {
            (Some(first), Some(second)) => first == second,
            _ => false,
        },
        _ => false,
    }
}
