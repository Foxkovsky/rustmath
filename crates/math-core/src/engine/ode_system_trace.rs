//! Spectral data and the two independent modes of a constant system.
use super::super::kernels::KernelStep;
use super::super::m4_ode_support::kernel;
use super::super::ode::number;
use super::super::ode_system::SystemProblem;
use crate::ast::{Expr, MathConst, Obligation, OdeStepKind, RelOp, Unsupported};
use crate::canon::{canon, canon_expand};
use crate::num::Rat;

fn eq(name: &str, rhs: Expr) -> Expr {
    Expr::rel(RelOp::Eq, Expr::sym(name), rhs)
}

pub(super) fn trace(
    problem: &SystemProblem,
    general: Expr,
) -> Result<Vec<KernelStep>, Unsupported> {
    let [a, b, c, d] = problem.matrix.clone().map(|r| number(&r));
    let trace = canon(&Expr::add(vec![a.clone(), d.clone()]))?;
    let det = canon(&Expr::add(vec![
        Expr::mul(vec![a, d]),
        Expr::mul(vec![Expr::int(-1), b, c]),
    ]))?;
    let lambda = Expr::sym("λ");
    let polynomial = canon(&Expr::add(vec![
        Expr::pow(lambda.clone(), Expr::int(2)),
        Expr::mul(vec![Expr::int(-1), trace.clone(), lambda]),
        det.clone(),
    ]))?;
    let characteristic = Expr::rel(RelOp::Eq, polynomial, Expr::int(0));
    let step = |rule, after, kind| {
        kernel(
            rule,
            after,
            Obligation::OdeStep {
                dependent: problem.dependent[0].clone(),
                independent: problem.independent.clone(),
                kind,
            },
        )
    };
    let mut steps = vec![
        step(
            "matrix_eigen_charpoly",
            characteristic,
            OdeStepKind::SystemCharacteristic,
        ),
        step(
            "matrix_eigen_eval",
            modes(problem, trace, det)?,
            OdeStepKind::SystemModes,
        ),
    ];
    if !problem.initial.is_empty() {
        steps.push(step(
            "ode_second_general",
            general,
            OdeStepKind::SystemGeneral,
        ));
    }
    Ok(steps)
}

fn modes(problem: &SystemProblem, trace: Expr, det: Expr) -> Result<Expr, Unsupported> {
    let error = Unsupported::OutOfScope("ode_system_modes");
    let disc = super::super::ode::rat(&Expr::add(vec![
        Expr::pow(trace.clone(), Expr::int(2)),
        Expr::mul(vec![Expr::int(-4), det]),
    ]))
    .ok_or(error)?;
    let root = super::super::ode_ivp::sqrt_expr(&disc.abs())?;
    let delta = if disc.is_negative() {
        Expr::mul(vec![Expr::constant(MathConst::I), root])
    } else {
        root
    };
    let mut rows = Vec::new();
    let half = number(
        &Rat::from_i64(2)
            .checked_recip()
            .map_err(crate::canon::eval::to_unsupported)?,
    );
    for (idx, sign) in [1, -1].into_iter().enumerate() {
        let lambda = canon_expand(&Expr::mul(vec![
            half.clone(),
            Expr::add(vec![
                trace.clone(),
                Expr::mul(vec![Expr::int(sign), delta.clone()]),
            ]),
        ]))?;
        let (x, y) = vector(problem, &lambda, &disc, idx, sign)?;
        rows.push(eq(if idx == 0 { "λ1" } else { "λ2" }, lambda));
        rows.push(eq(
            if idx == 0 { "v1" } else { "v2" },
            Expr::matrix(vec![vec![x], vec![y]]),
        ));
    }
    Ok(Expr::system(rows))
}

fn vector(
    problem: &SystemProblem,
    lambda: &Expr,
    disc: &Rat,
    idx: usize,
    sign: i64,
) -> Result<(Expr, Expr), Unsupported> {
    let [a, b, c, d] = &problem.matrix;
    Ok(if !disc.is_zero() {
        if b.is_zero() && *lambda == number(d) {
            (Expr::int(0), Expr::int(1))
        } else if b.is_zero() {
            (
                canon(&Expr::add(vec![
                    number(d),
                    Expr::mul(vec![Expr::int(-1), number(a)]),
                ]))?,
                number(&c.neg_val()),
            )
        } else {
            (
                number(b),
                canon(&Expr::add(vec![lambda.clone(), number(&a.neg_val())]))?,
            )
        }
    } else if b.is_zero() && c.is_zero() {
        (Expr::int(sign.max(0)), Expr::int((-sign).max(0)))
    } else if b.is_zero() {
        if idx == 0 {
            (Expr::int(0), number(c))
        } else {
            (Expr::int(1), Expr::int(0))
        }
    } else if idx == 0 {
        (
            number(b),
            canon(&Expr::add(vec![lambda.clone(), number(&a.neg_val())]))?,
        )
    } else {
        (Expr::int(0), Expr::int(1))
    })
}
