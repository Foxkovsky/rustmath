//! Attach the determinant calculations to the supplied system. Evaluating
//! three arbitrary determinants would not identify the replaced columns.
use super::obligations::VerificationContext;
use super::{matrix_step, system_recip, system_verify};
use crate::ast::{
    CalcKind, Confidence, Expr, MatrixStepKind, Obligation, Step, StepDetail, StepKind,
};
use crate::poly::MultiPoly as P;

pub(super) fn is_preparation(step: &Step) -> bool {
    matches!(
        step.rule.as_str(),
        "system_parameter_minors" | "system_reciprocal_minors"
    )
}

pub(super) fn connects(before: &Expr, step: &Step) -> bool {
    is_preparation(step)
        && step.kind == StepKind::Transform
        && step.confidence == Confidence::Proved
        && matches!(
            step.obligation,
            Obligation::MatrixStep {
                kind: MatrixStepKind::AugmentSystem
            }
        )
        && step.substeps.is_empty()
        && *before == step.before
}

pub(super) fn check(ctx: &VerificationContext<'_>, step: &Step) -> Option<()> {
    let vars = ctx.target_vars;
    let [_, _] = vars else { return None };
    let inverse = step.rule.as_str() == "system_reciprocal_minors";
    let rows = if inverse {
        system_recip::rows(&step.before, vars, ctx.active_domain)?
    } else {
        matrix_step::system_rows(&step.before, vars)?
    };
    let [_, _] = rows.as_slice() else { return None };
    let columns = vars.iter().map(|v| {
        let symbol = Expr::Symbol(v.clone());
        if inverse {
            Expr::pow(symbol, Expr::int(-1))
        } else {
            symbol
        }
    });
    let augmented = rows
        .iter()
        .map(|(r, b)| r.iter().chain([b]).map(P::to_expr).collect())
        .collect();
    if !columns.eq(step.args.iter().cloned()) || step.after != Expr::Matrix(augmented) {
        return None;
    }
    let Some(StepDetail::Calculations(lines)) = &step.detail else {
        return None;
    };
    if lines.len() != 3 {
        return None;
    }
    let labels = ["Delta", "Delta_1", "Delta_2"];
    for (i, line) in lines.iter().enumerate() {
        let mut matrix = Vec::new();
        for (coeffs, rhs) in &rows {
            let mut row = coeffs.clone();
            if i > 0 {
                *row.get_mut(i - 1)? = rhs.clone();
            }
            matrix.push(row);
        }
        let value = system_verify::determinant(&matrix)?;
        let expected = matrix
            .iter()
            .map(|row| row.iter().map(P::to_expr).collect())
            .collect();
        if line.kind != CalcKind::Det
            || line.confidence != Confidence::Proved
            || line.var.is_some()
            || line.lhs != Some(Expr::sym(labels[i]))
            || line.chain != [value.to_expr()]
            || line.formula != Some(Expr::det(Expr::Matrix(expected)))
        {
            return None;
        }
    }
    Some(())
}
