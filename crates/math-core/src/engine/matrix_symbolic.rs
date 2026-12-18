//! Guarded determinant cancellation, adjugates and binary powers.
use std::collections::BTreeSet;

use super::kernels::{KernelOutcome, KernelStep};
use super::m4_matrix_steps::{assemble, matrix_expr, step};
use super::matrix_ops::{self, Matrix};
use crate::ast::{
    Answer, Constraint, Expr, FuncKind, MatrixCheckKind, Obligation, StepKind, Unsupported,
};
use crate::canon::canon;
use crate::poly::multivar::MultiPoly;

pub(super) fn determinant(
    matrix: &Matrix,
    complex: bool,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let mut guards = BTreeSet::new();
    for cell in matrix.iter().flatten() {
        super::functions_domain::collect_domain(cell, &mut guards);
    }
    if complex && !guards.is_empty() {
        return Err(Unsupported::OutOfScope("complex_matrix_guards"));
    }
    let after = if let Some(value) = log_det(matrix)? {
        value
    } else if !guards.is_empty()
        && let Some((simple, _)) =
            super::multivar_rat::simplify(&canon(&matrix_ops::determinant(matrix)?)?)?
    {
        simple
    } else {
        super::steps_m4_alg::determinant_value(matrix)?
    };
    let steps = super::m4_matrix_steps::det_steps(matrix, &after)?;
    let mut outcome = assemble(steps, Some(Answer::Expr(after)));
    if let Some(result) = &mut outcome {
        result.guards = guards.into_iter().collect();
    }
    Ok(outcome)
}

fn log_det(m: &Matrix) -> Result<Option<Expr>, Unsupported> {
    let paired = |x: &Expr, y: &Expr| {
        let (Expr::Func(FuncKind::Log, a), Expr::Func(FuncKind::Log, b)) = (x, y) else {
            return false;
        };
        a.len() == 2
            && b.len() == 2
            && a[0] == b[1]
            && a[1] == b[0]
            && a.iter().all(|arg| matches!(arg, Expr::Symbol(_)))
    };
    if m.len() != 2
        || m.iter().any(|r| r.len() != 2)
        || !(paired(&m[0][0], &m[1][1]) || paired(&m[1][0], &m[0][1]))
    {
        return Ok(None);
    }
    let product = |x: &Expr, y: &Expr| {
        if paired(x, y) {
            Expr::int(1)
        } else {
            Expr::mul(vec![x.clone(), y.clone()])
        }
    };
    canon(&Expr::add(vec![
        product(&m[0][0], &m[1][1]),
        neg(product(&m[0][1], &m[1][0])),
    ]))
    .map(Some)
}
fn neg(x: Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), x])
}

pub(super) fn inverse(m: &Matrix) -> Result<Option<KernelOutcome>, Unsupported> {
    if m.len() != 2
        || m.iter().any(|r| r.len() != 2)
        || m.iter()
            .flatten()
            .all(|cell| cell.free_symbols().is_empty())
    {
        return Ok(None);
    }
    if !m
        .iter()
        .flatten()
        .all(|cell| matches!(MultiPoly::from_expr(cell), Ok(Some(_))))
    {
        return Ok(None);
    }
    let det = canon(&matrix_ops::determinant(m)?)?;
    if matrix_ops::is_zero(&det)? {
        return Err(Unsupported::OutOfScope("singular_matrix"));
    }
    let adj = vec![
        vec![m[1][1].clone(), neg(m[0][1].clone())],
        vec![neg(m[1][0].clone()), m[0][0].clone()],
    ];
    let scale = Expr::pow(det.clone(), Expr::int(-1));
    let after = matrix_expr(&matrix_ops::scale(&scale, &adj))?;
    let factored = Expr::mul(vec![scale, matrix_expr(&adj)?]);
    let mut first = step(
        factored,
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::Inverse,
        },
        StepKind::Transform,
        "matrix_inverse_eval",
    );
    first.detail = Some(crate::ast::StepDetail::Calculations(vec![
        super::systems_param_cramer::det_line(m, &det),
    ]));
    let last = arith(after.clone(), false, true);
    let mut outcome = assemble(vec![first, last], Some(Answer::Expr(after)));
    if !det.free_symbols().is_empty()
        && let Some(result) = &mut outcome
    {
        result.guards.push(Constraint::non_zero(det));
    }
    Ok(outcome)
}

fn arith(value: Expr, expand: bool, last: bool) -> KernelStep {
    step(
        value,
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::Arithmetic,
        },
        if last {
            StepKind::Conclusion
        } else {
            StepKind::Transform
        },
        if expand {
            "matrix_arith_expand"
        } else {
            "matrix_arith_eval"
        },
    )
}

pub(super) fn power(base: &Expr, mut k: i64) -> Result<Option<KernelOutcome>, Unsupported> {
    let Expr::Matrix(rows) = base else {
        return Ok(None);
    };
    let mut square = matrix_ops::validate(rows)?;
    matrix_ops::square(&square)?;
    let mut tail = Vec::new();
    let mut steps = Vec::new();
    while k > 1 {
        let factor = Expr::Matrix(square.clone());
        if k % 2 == 1 {
            tail.push(factor.clone());
        }
        k /= 2;
        let product = Expr::mul(vec![factor.clone(), factor]);
        steps.push(arith(with_tail(product, k, &tail), true, false));
        square = matrix_ops::folded_product(&square, &square)?;
        steps.push(arith(
            with_tail(Expr::Matrix(square.clone()), k, &tail),
            false,
            k == 1 && tail.is_empty(),
        ));
    }
    if !tail.is_empty() {
        let count = tail.len();
        for (index, factor) in tail.iter().rev().enumerate() {
            let Expr::Matrix(right) = factor else {
                return Ok(None);
            };
            let remaining = &tail[..count - index - 1];
            let cells = matrix_ops::multiply(&square, right)?;
            steps.push(arith(
                with_tail(Expr::Matrix(cells), 1, remaining),
                true,
                false,
            ));
            square = matrix_ops::folded_product(&square, right)?;
            steps.push(arith(
                with_tail(Expr::Matrix(square.clone()), 1, remaining),
                false,
                remaining.is_empty(),
            ));
        }
    }
    let answer = steps.last().map(|s| Answer::Expr(s.after.clone()));
    Ok(assemble(steps, answer))
}

fn with_tail(head: Expr, k: i64, tail: &[Expr]) -> Expr {
    let power = if k == 1 {
        head
    } else {
        Expr::pow(head, Expr::int(k))
    };
    if tail.is_empty() {
        return power;
    }
    let mut factors = vec![power];
    factors.extend(tail.iter().rev().cloned());
    Expr::mul(factors)
}
