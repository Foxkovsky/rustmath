//! 2x2 first-order linear constant-coefficient ODE systems.

use crate::ast::{Answer, Completeness, Expr, MethodId, Opts, RelOp, SymbolId, Unsupported};
use crate::num::Rat;

use super::classifier::{Classification, ProblemKind};
use super::kernels::{KernelOutcome, outcome};
use super::ode;

#[path = "ode_system_trace.rs"]
mod trace;

/// Parsed `x' = a*x + b*y`, `y' = c*x + d*y` system.
#[derive(Clone, Debug)]
pub(super) struct SystemProblem {
    pub(super) matrix: [Rat; 4],
    pub(super) dependent: [SymbolId; 2],
    pub(super) independent: SymbolId,
    pub(super) initial: Vec<(usize, Expr)>,
}

/// Detects a 2x2 first-order linear ODE system (standard `x' = ax + by` or general `c1 x' + c2 y' + a1 x + b1 y = 0`).
pub(super) fn parse(input: &Expr) -> Option<SystemProblem> {
    let Expr::System(items) = input else {
        return None;
    };
    let mut eqs: Vec<&Expr> = Vec::new();
    let mut initial = Vec::new();
    for item in items {
        let Expr::Rel(RelOp::Eq, left, right) = item else {
            return None;
        };
        if let Some((dependent, value)) = initial_row(left, right) {
            initial.push((dependent, value));
        } else {
            eqs.push(item);
        }
    }
    if eqs.len() != 2 {
        return None;
    }
    let mut deps = std::collections::BTreeSet::new();
    let mut independent = None;
    for eq in &eqs {
        collect_first_derivs(eq, &mut deps, &mut independent)?;
    }
    if deps.len() != 2 {
        return None;
    }
    let independent = independent?;
    let mut iter = deps.into_iter();
    let dependent = [iter.next()?, iter.next()?];
    if dependent.contains(&independent)
        || ["C1", "C2", "λ", "v1", "v2", "λ1", "λ2"]
            .iter()
            .any(|name| input.free_symbols().contains(&SymbolId::new(*name)))
    {
        return None;
    }
    let matrix = general_matrix(&eqs, &dependent, &independent)?;
    let initial = index_initial(&dependent, initial)?;
    Some(SystemProblem {
        matrix,
        dependent,
        independent,
        initial,
    })
}

fn collect_first_derivs(
    expr: &Expr,
    deps: &mut std::collections::BTreeSet<SymbolId>,
    indep: &mut Option<SymbolId>,
) -> Option<()> {
    match expr {
        Expr::Deriv { body, var, order } => {
            if *order != 1 {
                return None;
            }
            let Expr::Symbol(dep) = body.as_ref() else {
                return None;
            };
            let v = var.clone().unwrap_or_else(var_default);
            if indep.as_ref().is_some_and(|cur| cur != &v) {
                return None;
            }
            *indep = Some(v);
            deps.insert(dep.clone());
            Some(())
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) | Expr::FuncCall { args: xs, .. } => {
            for x in xs {
                collect_first_derivs(x, deps, indep)?;
            }
            Some(())
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_first_derivs(a, deps, indep)?;
            collect_first_derivs(b, deps, indep)
        }
        _ => Some(()),
    }
}

fn general_matrix(eqs: &[&Expr], dep: &[SymbolId; 2], indep: &SymbolId) -> Option<[Rat; 4]> {
    let mut d: [[Rat; 2]; 2] = core::array::from_fn(|_| core::array::from_fn(|_| Rat::zero()));
    let mut s: [[Rat; 2]; 2] = core::array::from_fn(|_| core::array::from_fn(|_| Rat::zero()));
    for (row, eq) in eqs.iter().enumerate() {
        let (d0, r1) = ode::linear_form(eq, &dep[0], indep, 1)?;
        let (d1, r2) =
            ode::linear_form(&Expr::rel(RelOp::Eq, r1, Expr::int(0)), &dep[1], indep, 1)?;
        let (s0, r3) = ode::split_linear(&r2, &Expr::Symbol(dep[0].clone()))?;
        let (s1, r4) = ode::split_linear(&r3, &Expr::Symbol(dep[1].clone()))?;
        if !ode::is_zero(&r4) {
            return None;
        }
        d[row] = [ode::rat(&d0)?, ode::rat(&d1)?];
        s[row] = [ode::rat(&s0)?.neg_val(), ode::rat(&s1)?.neg_val()];
    }
    let det = d[0][0]
        .checked_mul(&d[1][1])
        .ok()?
        .checked_sub(&d[0][1].checked_mul(&d[1][0]).ok()?)
        .ok()?;
    if det.is_zero() {
        return None;
    }
    let cell = |r: usize, c: usize| -> Option<Rat> {
        let num = if r == 0 {
            d[1][1]
                .checked_mul(&s[0][c])
                .ok()?
                .checked_sub(&d[0][1].checked_mul(&s[1][c]).ok()?)
                .ok()?
        } else {
            d[0][0]
                .checked_mul(&s[1][c])
                .ok()?
                .checked_sub(&d[1][0].checked_mul(&s[0][c]).ok()?)
                .ok()?
        };
        num.checked_div(&det).ok()
    };
    Some([cell(0, 0)?, cell(0, 1)?, cell(1, 0)?, cell(1, 1)?])
}

fn index_initial(
    names: &[SymbolId; 2],
    initial: Vec<(SymbolId, Expr)>,
) -> Option<Vec<(usize, Expr)>> {
    if !initial.is_empty() && (initial.len() != 2 || initial[0].0 == initial[1].0) {
        return None;
    }
    initial
        .into_iter()
        .map(|(name, value)| {
            let index = names.iter().position(|item| *item == name)?;
            Some((index, ode::number(&ode::rat(&value)?)))
        })
        .collect()
}

fn var_default() -> SymbolId {
    SymbolId::new("t")
}

fn initial_row(call: &Expr, value: &Expr) -> Option<(SymbolId, Expr)> {
    let Expr::FuncCall { name, order, args } = call else {
        return None;
    };
    if *order != 0 || args.len() != 1 || !ode::rat(&args[0])?.is_zero() {
        return None;
    }
    Some((name.clone(), value.clone()))
}

/// Phase plan for the 2x2 system method.
pub(super) fn phases(method: MethodId) -> Option<&'static [crate::ast::PhaseId]> {
    (method == MethodId::OdeSystem).then_some(&[
        crate::ast::PhaseId::OdeSystemSolve,
        crate::ast::PhaseId::VerifyAnswer,
    ])
}

/// Routes a 2x2 system to its method.
pub(super) fn classify(input: &Expr, opts: &Opts) -> Option<Result<Classification, Unsupported>> {
    let problem = parse(input)?;
    if opts.deriv_order().is_some() || opts.area_mode() {
        return Some(Err(Unsupported::OutOfScope("method_problem_mismatch")));
    }
    if let Some(method) = opts.method()
        && method != MethodId::OdeSystem
    {
        return Some(Err(Unsupported::OutOfScope("method_problem_mismatch")));
    }
    Some(Ok(Classification {
        problem: input.clone(),
        kind: ProblemKind::M4Direct(MethodId::OdeSystem),
        target_vars: problem.dependent.to_vec(),
        target: Some(problem.dependent[0].clone()),
    }))
}

/// Solves the system and returns its terminal certificate.
pub(super) fn solve(input: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(problem) = parse(input) else {
        return Ok(None);
    };
    let (assignments, constants) = super::ode_system_eigen::eigen_solution(&problem)?;
    let system = |assignments: &std::collections::BTreeMap<SymbolId, Expr>| {
        Expr::system(
            assignments
                .iter()
                .map(|(name, value)| {
                    Expr::rel(RelOp::Eq, Expr::Symbol(name.clone()), value.clone())
                })
                .collect(),
        )
    };
    let general = system(&assignments);
    let mut steps = trace::trace(&problem, general)?;
    let assignments = super::ode_system_ivp::solve_initial(&problem, assignments, &constants)?;
    let free_vars = if problem.initial.len() == 2 {
        Vec::new()
    } else {
        constants
    };
    let answer = Answer::SystemSolution {
        assignments: assignments.clone(),
        free_vars,
        completeness: Completeness::Complete,
    };
    let mut result = outcome(
        system(&assignments),
        crate::ast::Obligation::OdeSystemCheck,
        Some(answer),
        Vec::new(),
    );
    result.step.rule = Some(if problem.initial.is_empty() {
        "ode_system_2x2"
    } else {
        "ode_apply_ivp"
    });
    steps.push(result.step);
    result.step = steps.remove(0);
    result.extra_steps = steps.into_iter().map(|step| (step.rule, step)).collect();
    Ok(Some(result))
}
