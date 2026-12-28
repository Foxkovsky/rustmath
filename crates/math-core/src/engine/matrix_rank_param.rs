//! Single-parameter matrix rank changes precisely at the real zeros
//! of the maximal determinantal divisor. At a rational zero reuse the
//! original matrix and the ordinary numeric row-operation trace.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{
    Answer, Condition, ConditionalBranch, Confidence, Domain, Expr, Guard, MatrixCheckKind,
    Obligation, RuleId, Step, StepKind, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::poly::unipoly::UniPoly;

use super::kernels::{KernelOutcome, KernelStep};
use super::matrix_ops::Matrix;

/// Return a uniform rank when the divisor has no real zeros.
pub(super) fn parametric_rank(
    problem: &Expr,
    matrix: &Matrix,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let symbols = problem.free_symbols();
    if symbols.len() != 1 {
        return Ok(None);
    }
    let Some(param) = symbols.into_iter().next() else {
        return Ok(None);
    };
    let Some(rows) = matrix
        .iter()
        .map(|r| {
            r.iter()
                .map(|x| UniPoly::from_expr(x, &param).ok().flatten())
                .collect::<Option<Vec<_>>>()
        })
        .collect::<Option<Vec<_>>>()
    else {
        return Ok(None);
    };
    let family = crate::poly::algebra_bridge::rank_profile(&rows)?;
    if family.exceptions.is_empty() {
        return uniform(matrix, family.regular);
    }
    if family.exceptions.len() + 1 > crate::ast::MAX_CONDITIONAL_BRANCHES {
        return Err(Unsupported::OutOfScope("conditional_branch_budget"));
    }
    let branches = build_rank_branches(problem, matrix, &param, family)?;
    let step = KernelStep {
        after: problem.clone(),
        obligation: Obligation::ParametricCaseSplit,
        args: Vec::new(),
        kind: StepKind::Conclusion,
        rule: None,
        detail: Some(super::parametric_helpers::split_detail(&branches)),
        substeps: Vec::new(),
    };
    Ok(Some(KernelOutcome {
        step,
        answer: Some(Answer::Conditional { branches }),
        guards: Vec::new(),
        extra_steps: Vec::new(),
    }))
}

fn rank_expr(generic_rank: usize) -> Result<Expr, Unsupported> {
    Ok(Expr::int(i64::try_from(generic_rank).map_err(|_| {
        Unsupported::OutOfScope("matrix_rank_out_of_range")
    })?))
}

fn uniform(matrix: &Matrix, generic_rank: usize) -> Result<Option<KernelOutcome>, Unsupported> {
    let rank = rank_expr(generic_rank)?;
    let mut step = super::m4_matrix_steps::step(
        rank.clone(),
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::Rank,
        },
        StepKind::Conclusion,
        "matrix_rank_eval",
    );
    step.args.push(Expr::Matrix(matrix.clone()));
    Ok(super::m4_matrix_steps::assemble(
        vec![step],
        Some(Answer::Expr(rank)),
    ))
}

fn rank_step(problem: &Expr, rank: &Expr) -> Step {
    Step::conclusion(
        RuleId::new("matrix_rank_eval"),
        problem.clone(),
        rank.clone(),
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::Rank,
        },
        Confidence::Proved,
        Vec::new(),
    )
}

fn build_rank_branches(
    problem: &Expr,
    matrix: &Matrix,
    param: &SymbolId,
    family: crate::poly::algebra_bridge::Family<usize>,
) -> Result<Vec<ConditionalBranch>, Unsupported> {
    let mut branches = Vec::with_capacity(family.exceptions.len() + 1);
    let mut generic_guards = Vec::with_capacity(family.exceptions.len());
    let mut generic_domain = Domain::real();
    for (p, value) in family.exceptions {
        let factor = canon(&p.to_expr(param))?;
        generic_guards.push(Guard::non_zero(factor.clone()));
        generic_domain.insert(crate::ast::Constraint::non_zero(factor.clone()));
        let mut eq_domain = Domain::real();
        eq_domain.insert(crate::ast::Constraint::zero(factor.clone()));
        let rank = rank_expr(value)?;
        let steps = if p.degree() == Some(1) {
            // The defining polynomial is monic.
            let root = super::poly_extract::rat_expr(&p.coeff(0).neg_val());
            let sub = substitute_matrix(matrix, &BTreeMap::from([(param.clone(), root)]))?;
            concrete_branch_steps(&sub, value, &rank)?
        } else {
            vec![rank_step(problem, &rank)]
        };
        branches.push(ConditionalBranch::new(
            Condition::from_guards([Guard::zero(factor)]),
            steps,
            Answer::Expr(rank),
            eq_domain,
            Confidence::Proved,
        ));
    }
    let rank = rank_expr(family.regular)?;
    branches.push(ConditionalBranch::new(
        Condition::from_guards(generic_guards),
        vec![rank_step(problem, &rank)],
        Answer::Expr(rank),
        generic_domain,
        Confidence::Proved,
    ));
    Ok(branches)
}

fn concrete_branch_steps(
    sub_matrix: &Matrix,
    rank: usize,
    answer: &Expr,
) -> Result<Vec<Step>, Unsupported> {
    let ksteps = super::m4_matrix_steps::rank_steps(sub_matrix, rank)?;
    let mut cur = Expr::matrix(sub_matrix.clone());
    let mut out = Vec::with_capacity(ksteps.len());
    for ks in ksteps {
        let step = Step {
            rule: RuleId::new(ks.rule.unwrap_or("matrix_rank_eval")),
            before: cur.clone(),
            after: ks.after.clone(),
            kind: ks.kind,
            obligation: ks.obligation,
            confidence: Confidence::Proved,
            args: ks.args,
            detail: ks.detail,
            substeps: ks.substeps,
        };
        cur = ks.after;
        out.push(step);
    }
    if out.is_empty() {
        out.push(rank_step(&cur, answer));
    }
    Ok(out)
}

fn substitute_matrix(
    matrix: &Matrix,
    bindings: &BTreeMap<SymbolId, Expr>,
) -> Result<Matrix, Unsupported> {
    matrix
        .iter()
        .map(|row| {
            row.iter()
                .map(|cell| canon(&super::parametric_helpers::substitute_into(cell, bindings)))
                .collect::<Result<Vec<_>, _>>()
        })
        .collect()
}
