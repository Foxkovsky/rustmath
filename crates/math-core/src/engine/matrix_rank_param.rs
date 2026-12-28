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
use super::matrix_ops::{self, Matrix};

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
    let (generic_rank, divisor) = crate::poly::algebra_bridge::rank_profile(&rows)?;
    let roots = super::systems_param_helpers::split_rational_roots(&divisor)?;
    if roots.is_empty() {
        return uniform(matrix, generic_rank);
    }
    if roots.len() + 1 > crate::ast::MAX_CONDITIONAL_BRANCHES {
        return Err(Unsupported::OutOfScope("conditional_branch_budget"));
    }
    let crit_values = roots
        .iter()
        .map(super::poly_extract::rat_expr)
        .collect::<Vec<_>>();
    let branches = build_rank_branches(problem, matrix, &param, &crit_values, generic_rank)?;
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

fn uniform(matrix: &Matrix, generic_rank: usize) -> Result<Option<KernelOutcome>, Unsupported> {
    let rank = Expr::int(
        i64::try_from(generic_rank)
            .map_err(|_| Unsupported::OutOfScope("matrix_rank_out_of_range"))?,
    );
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

fn build_rank_branches(
    problem: &Expr,
    matrix: &Matrix,
    param: &SymbolId,
    crit_values: &[Expr],
    generic_rank: usize,
) -> Result<Vec<ConditionalBranch>, Unsupported> {
    let mut branches = Vec::with_capacity(crit_values.len() + 1);
    let mut generic_guards = Vec::with_capacity(crit_values.len());
    let mut generic_domain = Domain::real();
    for val in crit_values {
        let factor = canon(&Expr::add(vec![
            Expr::Symbol(param.clone()),
            Expr::mul(vec![Expr::int(-1), val.clone()]),
        ]))?;
        generic_guards.push(Guard::non_zero(factor.clone()));
        generic_domain.insert(crate::ast::Constraint::non_zero(factor.clone()));
        let mut bindings = BTreeMap::new();
        bindings.insert(param.clone(), val.clone());
        let sub_matrix = substitute_matrix(matrix, &bindings)?;
        let sub_expr = Expr::matrix(sub_matrix.clone());
        let sub_rank = matrix_ops::rank(&sub_matrix)?;
        let sub_rank_i64 = i64::try_from(sub_rank)
            .map_err(|_| Unsupported::OutOfScope("matrix_rank_out_of_range"))?;
        let mut eq_domain = Domain::real();
        eq_domain.insert(crate::ast::Constraint::zero(factor.clone()));
        let branch_steps = concrete_branch_steps(&sub_expr, &sub_matrix, sub_rank, sub_rank_i64)?;
        branches.push(ConditionalBranch::new(
            Condition::from_guards(vec![Guard::zero(factor)]),
            branch_steps,
            Answer::Expr(Expr::int(sub_rank_i64)),
            eq_domain,
            Confidence::Proved,
        ));
    }
    let generic_rank_i64 = i64::try_from(generic_rank)
        .map_err(|_| Unsupported::OutOfScope("matrix_rank_out_of_range"))?;
    let generic_step = Step::conclusion(
        RuleId::new("matrix_rank_eval"),
        problem.clone(),
        Expr::int(generic_rank_i64),
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::Rank,
        },
        Confidence::Proved,
        Vec::new(),
    );
    branches.push(ConditionalBranch::new(
        Condition::from_guards(generic_guards),
        vec![generic_step],
        Answer::Expr(Expr::int(generic_rank_i64)),
        generic_domain,
        Confidence::Proved,
    ));
    Ok(branches)
}

fn concrete_branch_steps(
    sub_expr: &Expr,
    sub_matrix: &Matrix,
    rank: usize,
    rank_i64: i64,
) -> Result<Vec<Step>, Unsupported> {
    let ksteps = super::m4_matrix_steps::rank_steps(sub_matrix, rank)?;
    let mut cur = sub_expr.clone();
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
        out.push(Step::conclusion(
            RuleId::new("matrix_rank_eval"),
            sub_expr.clone(),
            Expr::int(rank_i64),
            Obligation::MatrixCheck {
                kind: MatrixCheckKind::Rank,
            },
            Confidence::Proved,
            Vec::new(),
        ));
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
