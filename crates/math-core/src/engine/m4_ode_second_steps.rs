//! Multi-step textbook traces for constant-coefficient second-order ODEs.

use crate::ast::{
    CalcKind, CalcLine, Confidence, Expr, MethodId, Obligation, OdeSolution, OdeStepKind, Opts,
    RelOp, StepDetail, StepKind, SubProof, SubProofRole, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::num::Rat;

use super::kernels::KernelStep;
use super::m4_ode_support::{kernel, kernel_with_detail, wrap};
use super::ode::{self, OdeProblem};
use super::ode_ivp;
use super::ode_second::{self, Coeffs};
use super::ode_second_rhs::particular;

/// Multi-step trace for the constant-coefficient second-order class.
pub(super) fn second_trace(
    problem: &OdeProblem,
    solution: &OdeSolution,
) -> Result<Option<Vec<KernelStep>>, Unsupported> {
    let Some(coeffs) =
        ode_second::coefficients(&problem.equation, &problem.dependent, &problem.independent)
    else {
        return Ok(None);
    };
    let rule = "ode_second_const_coeff";
    let y_h = ode_second::homogeneous(&coeffs, &problem.independent)?;
    let homogeneous_only = ode::is_zero(&coeffs.forcing);
    let (value, kind) = if homogeneous_only {
        (y_h.clone(), OdeStepKind::CharPolyHomogeneous { y_h })
    } else {
        let Some(y_p) = particular(&coeffs, &problem.independent)? else {
            return Ok(None);
        };
        (
            canon(&Expr::add(vec![y_h.clone(), y_p.clone()]))?,
            OdeStepKind::Superposition { y_h, y_p },
        )
    };
    let relation = Expr::rel(RelOp::Eq, Expr::Symbol(problem.dependent.clone()), value);
    let Some(characteristic) = ode_second::characteristic_shape(problem) else {
        return Ok(None);
    };
    let characteristic = canon(&characteristic)?;
    let Some(detail) = char_proof(&coeffs, characteristic.clone()) else {
        return Ok(None);
    };
    let mut steps = Vec::new();
    // The characteristic-equation conclusion only fits the bare equation shape:
    // IVP systems are anchored by the IVP sub-proof instead.
    if problem.conditions.is_empty()
        && let Some(calculations) = resonance_detail(&coeffs, &problem.independent)
    {
        steps.push(char_step(problem, characteristic.clone(), calculations));
    }
    steps.push(kernel_with_detail(
        rule,
        wrap(problem, relation),
        Obligation::OdeStep {
            dependent: problem.dependent.clone(),
            independent: problem.independent.clone(),
            kind,
        },
        Some(StepDetail::SubProof(Box::new(detail))),
    ));
    if let Some(step) = steps.last_mut() {
        step.args = vec![characteristic, coeffs.forcing.clone()];
    }
    if problem.conditions.is_empty() {
        steps.push(kernel(
            "ode_second_general",
            solution.relation.clone(),
            Obligation::OdeCheck {
                form: solution.form,
            },
        ));
    }
    Ok(Some(steps))
}
fn resonance_detail(c: &Coeffs, x: &SymbolId) -> Option<StepDetail> {
    let mut detail = char_detail(c)?;
    if let Some((alpha, w)) = super::ode_second_rhs::resonance(c, x)
        && let StepDetail::Calculations(rows) = &mut detail
    {
        let [a, b, k, r, t] = [&c.a, &c.b, &c.c, &alpha, &w].map(ode::number);
        if matches!(&c.forcing,Expr::Pow(_,n) if **n==Expr::int(2))
            && let Some(parts) = ode_second::decompose(&c.forcing, x).ok()?
        {
            let angle = Expr::mul(vec![t.clone(), Expr::Symbol(x.clone())]);
            let harmonic = Expr::func(crate::ast::FuncKind::Cos, vec![angle]);
            let scale = ode::number(&parts.trigonometric.first()?.1);
            let reduced = Expr::add(vec![
                parts.polynomial.to_expr(x),
                Expr::mul(vec![scale, harmonic]),
            ]);
            rows.push(chain_line("f", vec![c.forcing.clone(), reduced]));
        }
        let re = Expr::add(vec![
            Expr::mul(vec![a.clone(), Expr::pow(r.clone(), Expr::int(2))]),
            Expr::mul(vec![
                Expr::int(-1),
                a.clone(),
                Expr::pow(t.clone(), Expr::int(2)),
            ]),
            Expr::mul(vec![b.clone(), r.clone()]),
            k,
        ]);
        let im = Expr::mul(vec![
            t,
            Expr::add(vec![Expr::mul(vec![Expr::int(2), a, r]), b]),
        ]);
        rows.push(chain_line("Re P", vec![re, Expr::int(0)]));
        rows.push(chain_line("Im P", vec![im, Expr::int(0)]));
    }
    Some(detail)
}

/// Main-spine conclusion that forms and solves the characteristic equation.
fn char_step(problem: &OdeProblem, characteristic: Expr, calculations: StepDetail) -> KernelStep {
    KernelStep {
        after: wrap(problem, problem.equation.clone()),
        obligation: Obligation::EqAddSub,
        args: vec![characteristic],
        kind: StepKind::Conclusion,
        rule: Some("ode_char_equation"),
        detail: Some(calculations),
        substeps: Vec::new(),
    }
}

/// Shows the discriminant and the root classification on the main spine.
fn char_detail(coeffs: &Coeffs) -> Option<StepDetail> {
    let b_squared = ode_ivp::mul(&coeffs.b, &coeffs.b).ok()?;
    let four_ac =
        ode_ivp::mul(&ode_ivp::mul(&coeffs.a, &coeffs.c).ok()?, &Rat::from_i64(4)).ok()?;
    let discriminant = ode_ivp::sub(&b_squared, &four_ac).ok()?;
    let two_a = ode_ivp::mul(&coeffs.a, &Rat::from_i64(2)).ok()?;
    let inverse = ode_ivp::recip(&two_a).ok()?;
    let minus_b = coeffs.b.neg_val();
    let raw_discriminant = Expr::add(vec![
        Expr::pow(ode::number(&coeffs.b), Expr::int(2)),
        Expr::mul(vec![
            Expr::int(-4),
            ode::number(&coeffs.a),
            ode::number(&coeffs.c),
        ]),
    ]);
    let mut lines = vec![chain_line(
        "D",
        vec![raw_discriminant, ode::number(&discriminant)],
    )];
    let scaled = |inner: Expr| Expr::mul(vec![ode::number(&inverse), inner]);
    if discriminant.is_negative() {
        let root = ode_ivp::sqrt_expr(&discriminant.neg_val()).ok()?;
        lines.push(root_line("alpha", scaled(ode::number(&minus_b)))?);
        lines.push(root_line("beta", scaled(root))?);
    } else if discriminant.is_zero() {
        lines.push(root_line("r_1", scaled(ode::number(&minus_b)))?);
    } else {
        let root = ode_ivp::sqrt_expr(&discriminant).ok()?;
        lines.push(root_line(
            "r_1",
            scaled(Expr::add(vec![ode::number(&minus_b), root.clone()])),
        )?);
        lines.push(root_line(
            "r_2",
            scaled(Expr::add(vec![
                ode::number(&minus_b),
                Expr::mul(vec![Expr::int(-1), root]),
            ])),
        )?);
    }
    Some(StepDetail::Calculations(lines))
}

pub(super) fn chain_line(name: &str, chain: Vec<Expr>) -> CalcLine {
    CalcLine {
        kind: CalcKind::ExprChain,
        lhs: Some(Expr::sym(name)),
        var: None,
        formula: None,
        chain,
        confidence: Confidence::Proved,
    }
}

fn root_line(name: &str, raw: Expr) -> Option<CalcLine> {
    let value = canon(&raw).ok()?;
    let chain = if value == raw {
        vec![value]
    } else {
        vec![raw, value]
    };
    Some(chain_line(name, chain))
}

fn char_proof(coeffs: &Coeffs, characteristic: Expr) -> Option<SubProof> {
    let b_squared = ode_ivp::mul(&coeffs.b, &coeffs.b).ok()?;
    let four_ac =
        ode_ivp::mul(&ode_ivp::mul(&coeffs.a, &coeffs.c).ok()?, &Rat::from_i64(4)).ok()?;
    let discriminant = ode_ivp::sub(&b_squared, &four_ac).ok()?;
    let var = SymbolId::new("r");
    let opts = if discriminant.is_negative() {
        Opts::default()
            .with_target_var(var.clone())
            .with_allow_complex(true)
    } else {
        Opts::default()
            .with_target_var(var.clone())
            .with_method(MethodId::QuadraticFormula)
    };
    let solved = super::solve(&characteristic, &opts).ok()?;
    Some(SubProof {
        role: SubProofRole::OdeCharPoly,
        problem: solved.problem,
        method: solved.method,
        target_vars: vec![var],
        domain: solved.domain,
        steps: solved.steps,
        answer: solved.answer,
        confidence: solved.confidence,
    })
}
