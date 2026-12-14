//! By-parts choice and partial-fraction evidence for M3 indefinite integrals.
//!
//! Each builder keeps the `u`, `dv`, `du`, `v` split (or the coefficient
//! system) directly next to the rewrite instead of jumping to the answer.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, AssignRole, CalcKind, CalcLine, Confidence, Domain, Expr, MethodId, Obligation, RuleId,
    Step, StepDetail, SubProof, SubProofRole, SymbolId, Unsupported,
};

use crate::canon::eval::rat_to_expr;
use crate::num::Rat;
use crate::poly::rational::extract_rational;

use super::kernels::KernelStep;
use super::m3_int_steps::{PartsKind, final_step, occurs, step};
use super::{integrate, integrate_expand, integrate_frac, integrate_parts};

/// Textbook intermediates for one by-parts or partial-fraction solve.
pub(crate) fn parts_steps(
    body: &Expr,
    var: &SymbolId,
    antiderivative: &Expr,
) -> Result<Vec<KernelStep>, Unsupported> {
    let Some(trace) = super::m3_int_steps::parts_trace(body, var)? else {
        if let Some(expanded) = integrate_expand::expand_for_integration(body, var)? {
            return Ok(vec![
                step(
                    Expr::integral(expanded.clone(), Some(var.clone()), None),
                    Obligation::IntegralStep { subst: None },
                    "integrate_expand",
                    vec![expanded],
                    None,
                ),
                final_step(antiderivative.clone(), "integrate_by_parts", Vec::new()),
            ]);
        }
        let Some(rewrite) = super::steps_m3_integral::linearity_rewrite(body, var) else {
            return Ok(Vec::new());
        };
        return Ok(vec![
            step(
                rewrite.clone(),
                Obligation::IntegralStep { subst: None },
                "integrate_linearity",
                vec![rewrite],
                None,
            ),
            final_step(antiderivative.clone(), "integrate_by_parts", Vec::new()),
        ]);
    };
    Ok(match trace.kind {
        PartsKind::Standard(plan) => standard_steps(body, var, antiderivative, &plan),
        PartsKind::Cyclic { expansion } => vec![
            step(
                expansion,
                Obligation::IntegralStep { subst: None },
                "integrate_parts_apply",
                Vec::new(),
                None,
            ),
            final_step(antiderivative.clone(), "integrate_by_parts", Vec::new()),
        ],
        PartsKind::Rewrite { rewritten } => vec![
            step(
                Expr::integral(rewritten.clone(), Some(var.clone()), None),
                Obligation::IntegralStep { subst: None },
                "integrate_trig_rewrite",
                vec![rewritten],
                None,
            ),
            final_step(antiderivative.clone(), "integrate_by_parts", Vec::new()),
        ],
    })
}

/// LIATE choice, expansion and terminal answer for a standard by-parts solve.
fn standard_steps(
    body: &Expr,
    var: &SymbolId,
    antiderivative: &Expr,
    plan: &integrate_parts::Plan,
) -> Vec<KernelStep> {
    let mut steps = Vec::with_capacity(3);
    if let Some(choose) = parts_choose(body, var, plan) {
        steps.push(choose);
    }
    steps.push(step(
        plan.expansion.clone(),
        Obligation::IntegralStep { subst: None },
        "integrate_parts_apply",
        vec![
            plan.u.clone(),
            plan.dv.clone(),
            plan.v.clone(),
            plan.du.clone(),
        ],
        Some(StepDetail::SubProof(Box::new(remainder_proof(
            plan.product.clone(),
            plan.tail.clone(),
            var,
        )))),
    ));
    steps.push(final_step(
        antiderivative.clone(),
        "integrate_by_parts",
        Vec::new(),
    ));
    steps
}

/// `u`, `du/dx` and `v` evidence shown before the by-parts expansion.
fn parts_choose(body: &Expr, var: &SymbolId, plan: &integrate_parts::Plan) -> Option<KernelStep> {
    if !occurs(body, &plan.u) {
        return None;
    }
    let mut lines = Vec::with_capacity(3);
    if let Some(line) = assign_subexpr(body, var, plan) {
        lines.push(line);
    }
    lines.push(CalcLine {
        kind: CalcKind::Deriv,
        lhs: None,
        var: Some(var.clone()),
        formula: Some(Expr::deriv(plan.u.clone(), Some(var.clone()), 1)),
        chain: vec![plan.du.clone()],
        confidence: Confidence::Proved,
    });
    lines.push(CalcLine {
        kind: CalcKind::Antideriv,
        lhs: None,
        var: Some(var.clone()),
        formula: Some(Expr::integral(plan.dv.clone(), Some(var.clone()), None)),
        chain: vec![plan.v.clone()],
        confidence: Confidence::Proved,
    });
    Some(KernelStep {
        after: Expr::integral(body.clone(), Some(var.clone()), None),
        obligation: Obligation::IntegralStep { subst: None },
        args: vec![
            plan.u.clone(),
            plan.dv.clone(),
            plan.v.clone(),
            plan.du.clone(),
        ],
        kind: crate::ast::StepKind::Conclusion,
        rule: Some("integrate_parts_choose"),
        detail: Some(StepDetail::Calculations(lines)),
        substeps: Vec::new(),
    })
}

/// `u = ...` line, skipped when the textbook `u` name is already taken.
fn assign_subexpr(body: &Expr, var: &SymbolId, plan: &integrate_parts::Plan) -> Option<CalcLine> {
    let name = SymbolId::new("u");
    if *var == name || body.free_symbols().contains(&name) {
        return None;
    }
    Some(CalcLine {
        kind: CalcKind::Assign {
            role: AssignRole::SubExpr,
        },
        lhs: Some(Expr::Symbol(name)),
        var: None,
        formula: None,
        chain: vec![plan.u.clone()],
        confidence: Confidence::Proved,
    })
}

fn remainder_proof(integrand: Expr, antiderivative: Expr, var: &SymbolId) -> SubProof {
    let problem = Expr::integral(integrand, Some(var.clone()), None);
    let step = Step::conclusion(
        RuleId::new("integrate_by_parts"),
        problem.clone(),
        antiderivative.clone(),
        Obligation::AntiderivativeCheck,
        Confidence::Proved,
        Vec::new(),
    );
    SubProof {
        role: SubProofRole::IntegralRemainder,
        problem,
        method: MethodId::IntegralByParts,
        target_vars: vec![var.clone()],
        domain: Domain::real(),
        steps: vec![step],
        answer: integrate::antiderivative_answer(antiderivative, var.clone()),
        confidence: Confidence::Proved,
    }
}

/// Partial-fraction rewrite plus its coefficient system evidence.
pub(crate) fn fraction_steps(
    body: &Expr,
    var: &SymbolId,
    antiderivative: &Expr,
) -> Result<Vec<KernelStep>, Unsupported> {
    let Some(trace) = integrate_frac::trace(body, var)? else {
        return Ok(Vec::new());
    };
    if same_visible(body, &trace.integrand) {
        let Some(rewrite) = quadratic_split(body, var)? else {
            return Ok(Vec::new());
        };
        if same_visible(body, &rewrite) {
            return Ok(Vec::new());
        }
        return Ok(vec![
            step(
                Expr::integral(rewrite.clone(), Some(var.clone()), None),
                Obligation::IntegralStep { subst: None },
                "integrate_partial_decomp",
                vec![body.clone(), rewrite],
                None,
            ),
            final_step(
                antiderivative.clone(),
                "integrate_partial_fractions",
                vec![body.clone()],
            ),
        ]);
    }
    let detail = trace
        .system
        .map(|(problem, answer)| StepDetail::SubProof(Box::new(fraction_proof(problem, answer))));
    Ok(vec![
        step(
            Expr::integral(trace.integrand.clone(), Some(var.clone()), None),
            Obligation::IntegralStep { subst: None },
            "integrate_partial_decomp",
            vec![body.clone(), trace.integrand],
            detail,
        ),
        final_step(
            antiderivative.clone(),
            "integrate_partial_fractions",
            vec![body.clone()],
        ),
    ])
}

/// Textbook split of a proper `(A*x + B)/(x^2 + p*x + q)` with `p^2 - 4q < 0`:
/// `(A/2)*(2x + p)/(x^2 + p*x + q) + (B - A*p/2)/((x + p/2)^2 + q - p^2/4)`.
fn quadratic_split(body: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Some(form) = extract_rational(body, var)? else {
        return Ok(None);
    };
    if form.numer.degree() != Some(1) || form.denom.degree() != Some(2) {
        return Ok(None);
    }
    if !form.denom.coeff(2).is_one() {
        return Ok(None);
    }
    let p = form.denom.coeff(1);
    let q = form.denom.coeff(0);
    let p_squared = p.checked_mul(&p).map_err(num)?;
    let four_q = Rat::from_i64(4).checked_mul(&q).map_err(num)?;
    let discriminant = p_squared.checked_sub(&four_q).map_err(num)?;
    if !discriminant.is_negative() {
        return Ok(None);
    }
    let a = form.numer.coeff(1);
    let b = form.numer.coeff(0);
    if a.is_zero() {
        return Ok(None);
    }
    let residual = b
        .checked_sub(
            &a.checked_mul(&p)
                .map_err(num)?
                .checked_div(&Rat::from_i64(2))
                .map_err(num)?,
        )
        .map_err(num)?;
    if residual.is_zero() {
        return Ok(None);
    }
    let half_a = a.checked_div(&Rat::from_i64(2)).map_err(num)?;
    let half_p = p.checked_div(&Rat::from_i64(2)).map_err(num)?;
    let constant = q
        .checked_sub(&p_squared.checked_div(&Rat::from_i64(4)).map_err(num)?)
        .map_err(num)?;
    Ok(Some(build_quadratic_split(
        var,
        form.denom.to_expr(var),
        &a,
        &p,
        &half_a,
        &half_p,
        &constant,
        &residual,
    )))
}

#[allow(clippy::too_many_arguments)]
fn build_quadratic_split(
    var: &SymbolId,
    denom: Expr,
    a: &Rat,
    p: &Rat,
    half_a: &Rat,
    half_p: &Rat,
    constant: &Rat,
    residual: &Rat,
) -> Expr {
    let x = Expr::Symbol(var.clone());
    let shifted = if p.is_zero() {
        x.clone()
    } else {
        Expr::add(vec![x.clone(), rat_to_expr(half_p)])
    };
    let mut deriv_factors = Vec::with_capacity(3);
    if p.is_zero() {
        if !a.is_one() {
            deriv_factors.push(rat_to_expr(a));
        }
        deriv_factors.push(x);
    } else {
        if !half_a.is_one() {
            deriv_factors.push(rat_to_expr(half_a));
        }
        deriv_factors.push(Expr::add(vec![
            Expr::mul(vec![Expr::int(2), x]),
            rat_to_expr(p),
        ]));
    }
    deriv_factors.push(Expr::pow(denom, Expr::int(-1)));
    let square = Expr::add(vec![
        Expr::pow(shifted, Expr::int(2)),
        rat_to_expr(constant),
    ]);
    let residual_part = if residual.is_one() {
        Expr::pow(square, Expr::int(-1))
    } else {
        Expr::mul(vec![
            rat_to_expr(residual),
            Expr::pow(square, Expr::int(-1)),
        ])
    };
    Expr::add(vec![Expr::mul(deriv_factors), residual_part])
}

fn num(error: crate::num::NumError) -> Unsupported {
    crate::canon::eval::to_unsupported(error)
}

/// `u = g(x)` and `du/dx = g'(x)` shown next to the forward substitution.
pub(crate) fn substitution_detail(
    body: &Expr,
    var: &SymbolId,
    u: &SymbolId,
    inner: &Expr,
    differential: &Expr,
) -> StepDetail {
    let mut lines = Vec::with_capacity(2);
    if super::m3_int_steps::occurs(body, inner) && *var != *u && !body.free_symbols().contains(u) {
        lines.push(CalcLine {
            kind: CalcKind::Assign {
                role: AssignRole::SubExpr,
            },
            lhs: Some(Expr::Symbol(u.clone())),
            var: None,
            formula: None,
            chain: vec![inner.clone()],
            confidence: Confidence::Proved,
        });
    }
    lines.push(CalcLine {
        kind: CalcKind::Deriv,
        lhs: None,
        var: Some(var.clone()),
        formula: Some(Expr::deriv(inner.clone(), Some(var.clone()), 1)),
        chain: vec![differential.clone()],
        confidence: Confidence::Proved,
    });
    StepDetail::Calculations(lines)
}

/// Visible equality, so a decomposition that restates the integrand is skipped.
fn same_visible(left: &Expr, right: &Expr) -> bool {
    left == right
        || crate::display_ast::expr_to_display(left) == crate::display_ast::expr_to_display(right)
}

fn fraction_proof(problem: Expr, answer: Answer) -> SubProof {
    let target_vars = match &answer {
        Answer::SystemSolution { assignments, .. } => assignments.keys().cloned().collect(),
        _ => Vec::new(),
    };
    let step = Step::conclusion(
        RuleId::new("integrate_partial_decomp"),
        problem.clone(),
        problem.clone(),
        Obligation::SystemSubstitution,
        Confidence::Proved,
        Vec::new(),
    );
    SubProof {
        role: SubProofRole::PartialFracSystem,
        problem,
        method: MethodId::IntegralPartialFractions,
        target_vars,
        domain: Domain::real(),
        steps: vec![step],
        answer,
        confidence: Confidence::Proved,
    }
}
