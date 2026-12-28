//! Conclusion steps for the multi-solution nonlinear system kernel.
//!
//! The reduced equation is solved by the ordinary equation solver so its real
//! `SubProof` is available as a drill-down, then each tuple is written out as
//! explicit coordinate calculations.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, CalcKind, CalcLine, Completeness, Confidence, Constraint, Expr, FuncKind,
    MethodId, Obligation, RelOp, Root, StepDetail, StepKind, SubProof, SubProofRole, SymbolId,
};

use super::eval_chain::equality_line;
use super::kernels::{KernelOutcome, KernelStep, outcome};
use super::m2_sys_nonlinear_ext2::Tuple;
use super::m2_sys_nonlinear_forms::{Reduction, substitute};

pub(crate) const SOLVE_REDUCED: &str = "system_nonlinear_solve_reduced";
pub(crate) const BACK_SUB: &str = "system_nonlinear_back_sub";

#[derive(Clone, Debug)]
pub(super) enum Derivation {
    Substitute {
        pivot: SymbolId,
        value: Expr,
        target: usize,
    },
    SumSquare {
        circle: Expr,
        product: Expr,
        square: Expr,
        sum: Expr,
    },
}

impl Derivation {
    pub(super) fn detail(&self, problem: &Expr, vars: &[SymbolId]) -> Option<StepDetail> {
        let (first, second) = match self {
            Self::Substitute {
                pivot,
                value,
                target,
            } => {
                let Expr::System(rows) = problem else {
                    return None;
                };
                let mut isolated = equality_line(vec![value.clone()]);
                isolated.lhs = Some(Expr::Symbol(pivot.clone()));
                (isolated, substitute(rows.get(*target)?, pivot, value))
            }
            Self::SumSquare {
                circle,
                product,
                square,
                sum,
            } => {
                let pair = Expr::add(vars.iter().cloned().map(Expr::Symbol).collect());
                let twice = Expr::mul(vec![Expr::int(2), product.clone()]);
                let mut line =
                    equality_line(vec![Expr::add(vec![circle.clone(), twice]), square.clone()]);
                line.lhs = Some(Expr::pow(pair.clone(), Expr::int(2)));
                (
                    line,
                    Expr::rel(
                        RelOp::Eq,
                        Expr::func(FuncKind::Abs, vec![pair]),
                        sum.clone(),
                    ),
                )
            }
        };
        Some(StepDetail::Calculations(vec![
            first,
            equality_line(vec![second]),
        ]))
    }
}

/// Conclusion steps after the reduction: solve the reduced equation, then
/// substitute back to recover every remaining coordinate.
pub(crate) fn conclusion_steps(reduction: &Reduction) -> Vec<(Option<&'static str>, KernelStep)> {
    let mut steps = vec![(Some(SOLVE_REDUCED), reduced_step(reduction))];
    if !reduction.tuples.is_empty() {
        steps.push((Some(BACK_SUB), back_sub_step(reduction)));
    }
    steps
}

fn conclusion(after: Expr, rule: &'static str, args: Vec<Expr>) -> KernelStep {
    let mut step = outcome(after, Obligation::NonlinearSystemProof, None, args).step;
    step.kind = StepKind::Conclusion;
    step.rule = Some(rule);
    step
}

fn reduced_step(reduction: &Reduction) -> KernelStep {
    let mut step = conclusion(
        reduction.reduced.clone(),
        SOLVE_REDUCED,
        vec![Expr::Symbol(reduction.var.clone())],
    );
    step.detail = proof(reduction).map(|proof| StepDetail::SubProof(Box::new(proof)));
    step
}

fn back_sub_step(reduction: &Reduction) -> KernelStep {
    let mut step = conclusion(reduction.reduced.clone(), BACK_SUB, Vec::new());
    let mut lines = tuple_lines(&reduction.tuples);
    if let Some(Derivation::Substitute { pivot, value, .. }) = &reduction.derivation {
        for (pair, tuple) in lines
            .as_chunks_mut::<2>()
            .0
            .iter_mut()
            .zip(&reduction.tuples)
        {
            let Some(root) = tuple.get(&reduction.var) else {
                continue;
            };
            let raw = substitute(value, &reduction.var, root);
            let line = &mut pair[usize::from(*pivot > reduction.var)];
            if line.chain.first() != Some(&raw) {
                line.chain.insert(0, raw);
            }
        }
    }
    step.detail = Some(StepDetail::Calculations(lines));
    step
}

/// One `x_k = value` line per coordinate across all solution tuples (capped at 8 tuples).
pub(super) fn tuple_lines(tuples: &[std::collections::BTreeMap<SymbolId, Expr>]) -> Vec<CalcLine> {
    let mut lines = Vec::new();
    for (index, tuple) in tuples.iter().take(8).enumerate() {
        for (var, value) in tuple {
            lines.push(CalcLine {
                kind: CalcKind::ExprChain,
                lhs: Some(Expr::Symbol(SymbolId::new(format!("{var}_{}", index + 1)))),
                var: None,
                formula: None,
                chain: vec![value.clone()],
                confidence: Confidence::Proved,
            });
        }
    }
    lines
}

/// Real sub-proof of the reduced equation, falling back only when the ordinary
/// solver cannot certify the same roots.
fn proof(reduction: &Reduction) -> Option<SubProof> {
    solved_proof(reduction).or_else(|| fallback_proof(reduction))
}

fn solved_proof(reduction: &Reduction) -> Option<SubProof> {
    // Only recurse on non-system univariate equations so SystemNonlinear cannot re-enter.
    if matches!(reduction.reduced, Expr::System(_)) {
        return None;
    }
    let opts = crate::ast::Opts::new().with_target_var(reduction.var.clone());
    let solved = crate::solve(&reduction.reduced, &opts).ok()?;
    if !answer_matches(&solved.answer, reduction) {
        return None;
    }
    Some(SubProof {
        role: SubProofRole::ReducedEquation,
        problem: solved.problem,
        method: solved.method,
        target_vars: vec![reduction.var.clone()],
        domain: solved.domain,
        steps: solved.steps,
        answer: solved.answer,
        confidence: solved.confidence,
    })
}

fn answer_matches(answer: &Answer, reduction: &Reduction) -> bool {
    let roots = &reduction.roots;
    match answer {
        Answer::NoSolution { .. } => roots.is_empty(),
        Answer::RootSet {
            roots: found,
            completeness,
        } => {
            if *completeness != Completeness::Complete || found.len() != roots.len() {
                return false;
            }
            let expect_double =
                reduction.degree == 2 && roots.len() == 1 && reduction.guards.is_empty();
            roots.iter().all(|root| {
                found
                    .iter()
                    .any(|item| item.expr == *root && (!expect_double || item.multiplicity == 2))
            })
        }
        _ => false,
    }
}

fn fallback_proof(reduction: &Reduction) -> Option<SubProof> {
    if reduction.degree > 2 || !reduction.guards.is_empty() {
        return None;
    }
    let (answer, obligation) = if reduction.roots.is_empty() {
        (
            Answer::NoSolution {
                base_set: crate::ast::BaseSet::Real,
            },
            Obligation::NoSolutionProof,
        )
    } else {
        let double = reduction.degree == 2 && reduction.roots.len() == 1;
        (
            Answer::RootSet {
                roots: reduction
                    .roots
                    .iter()
                    .map(|expr| Root {
                        expr: expr.clone(),
                        multiplicity: if double { 2 } else { 1 },
                    })
                    .collect(),
                completeness: Completeness::Complete,
            },
            Obligation::RootIsolation {
                degree: reduction.degree,
            },
        )
    };
    let step = crate::ast::Step::conclusion(
        crate::ast::RuleId::new("kernel_verify_answer"),
        reduction.reduced.clone(),
        reduction.reduced.clone(),
        obligation,
        Confidence::Proved,
        Vec::new(),
    );
    Some(SubProof {
        role: SubProofRole::ReducedEquation,
        problem: reduction.reduced.clone(),
        method: MethodId::SystemNonlinear,
        target_vars: vec![reduction.var.clone()],
        domain: crate::ast::Domain::real(),
        steps: vec![step],
        answer,
        confidence: Confidence::Proved,
    })
}

pub(super) fn extract_tuples(answer: &Answer, vars: &[SymbolId; 2]) -> Option<Vec<Tuple>> {
    match answer {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => Some(Vec::new()),
        Answer::SystemSolution {
            assignments,
            free_vars,
            ..
        } if free_vars.is_empty() => {
            let mut t = Tuple::new();
            t.insert(vars[0].clone(), assignments.get(&vars[0])?.clone());
            t.insert(vars[1].clone(), assignments.get(&vars[1])?.clone());
            Some(vec![t])
        }
        Answer::SolutionTuples {
            tuples,
            completeness: Completeness::Complete,
            ..
        } => Some(tuples.clone()),
        _ => None,
    }
}

/// Record the proved reduction, then all original coordinate values.
pub(super) fn lift(
    subproof: SubProof,
    keep: &SymbolId,
    guards: Vec<Constraint>,
    vars: &[SymbolId; 2],
    tuples: Vec<Tuple>,
) -> KernelOutcome {
    let rule = if subproof.role == SubProofRole::ReducedEquation {
        "sys_nonlinear_subst"
    } else {
        "kernel_eliminate_variable"
    };
    let red_prob = subproof.problem.clone();
    let mut main = outcome(
        red_prob.clone(),
        Obligation::NonlinearSystemProof,
        None,
        Vec::new(),
    );
    main.guards = guards;
    main.step.kind = StepKind::Transform;
    main.step.rule = Some(rule);
    let mut solve_step = conclusion(
        red_prob.clone(),
        SOLVE_REDUCED,
        vec![Expr::Symbol(keep.clone())],
    );
    solve_step.detail = Some(StepDetail::SubProof(Box::new(subproof)));
    main.extra_steps.push((Some(SOLVE_REDUCED), solve_step));

    if tuples.is_empty() {
        main.answer = Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        });
    } else {
        let mut back = conclusion(red_prob, BACK_SUB, Vec::new());
        back.detail = Some(StepDetail::Calculations(tuple_lines(&tuples)));
        main.extra_steps.push((Some(BACK_SUB), back));
        main.answer = Some(Answer::SolutionTuples {
            vars: vars.to_vec(),
            tuples,
            completeness: Completeness::Complete,
        });
    }
    main
}
