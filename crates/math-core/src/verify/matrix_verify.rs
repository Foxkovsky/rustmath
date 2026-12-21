//! Independent matrix and vector verifier dispatch.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Confidence, Expr, MatrixCheckKind, Obligation, Step, VerifyFailure,
};

use super::eval;
use super::matrix_verify_core::{
    CheckResult, Matrix, eval_matrix_expr, identity, int_u32, matrix_equal_in, matrix_expr,
    multiply, validate,
};
use super::matrix_verify_eigen;
use super::matrix_verify_vector;
use super::obligations::VerificationContext;

/// Checks that the final answer matches an M4 certificate step.
pub(super) fn check_m4_answer(
    obligation: &Obligation,
    answer: &Answer,
    after: &Expr,
    base_set: BaseSet,
) -> Option<VerifyFailure> {
    match obligation {
        Obligation::ComplexIdentity { check_polar } => match answer {
            Answer::Expr(value) if !check_polar && expr_matches_in(value, after, base_set) => None,
            Answer::Complex(_) if *check_polar => None,
            Answer::RootSet { .. } if !check_polar && base_set == BaseSet::Complex => None,
            _ => Some(VerifyFailure::ComplexMismatch),
        },
        Obligation::CombinatoricsCheck => match answer {
            Answer::Expr(value) if expr_matches_in(value, after, base_set) => None,
            Answer::RootSet { .. } | Answer::NoSolution { .. }
                if matches!(after, Expr::Rel(crate::ast::RelOp::Eq, ..)) =>
            {
                None
            }
            _ => Some(VerifyFailure::CombinatoricsMismatch),
        },
        Obligation::MatrixCheck { kind } => check_matrix_answer(*kind, answer, after, base_set),
        _ => Some(VerifyFailure::NonZeroResidual),
    }
}

/// Checks that the final answer matches a matrix certificate step.
pub(super) fn check_matrix_answer(
    kind: MatrixCheckKind,
    answer: &Answer,
    after: &Expr,
    base_set: BaseSet,
) -> Option<VerifyFailure> {
    if kind == MatrixCheckKind::Equation {
        return (!super::matrix_verify_eq::answer(answer, after, base_set))
            .then_some(VerifyFailure::MatrixMismatch);
    }
    match (kind, answer) {
        (MatrixCheckKind::Eigen, Answer::Eigen(_)) => None,
        (MatrixCheckKind::Eigen, _) => Some(VerifyFailure::MatrixMismatch),
        (_, Answer::Expr(value))
            if !matches!(after, Expr::Rel(..) | Expr::System(..))
                && !matches!(value, Expr::Rel(..) | Expr::System(..))
                && expr_matches_in(value, after, base_set) =>
        {
            None
        }
        _ => Some(VerifyFailure::MatrixMismatch),
    }
}

fn expr_matches_in(left: &Expr, right: &Expr, base_set: BaseSet) -> bool {
    if let (Ok(lm), Ok(rm)) = (matrix_expr(left), matrix_expr(right)) {
        return matrix_equal_in(&lm, &rm, base_set);
    }
    if base_set == BaseSet::Complex {
        eval::eval_diff_is_zero_in(left, right, base_set)
    } else {
        eval::equivalent(left, right)
    }
}

pub(super) fn check_matrix(
    ctx: &VerificationContext<'_>,
    step: &Step,
    kind: MatrixCheckKind,
) -> Result<Confidence, VerifyFailure> {
    let ok = match kind {
        MatrixCheckKind::Equation => super::matrix_verify_eq::check(ctx, step).unwrap_or(false),
        MatrixCheckKind::Arithmetic => check_arithmetic(ctx, step)?,
        MatrixCheckKind::Determinant => check_determinant(ctx, step)?,
        MatrixCheckKind::Inverse => check_inverse(ctx, step)?,
        MatrixCheckKind::Rank => check_rank(ctx, step)?,
        MatrixCheckKind::Eigen => return matrix_verify_eigen::check_eigen(ctx, step),
        MatrixCheckKind::VectorDot => matrix_verify_vector::check_dot(ctx, step)?,
        MatrixCheckKind::VectorCross => matrix_verify_vector::check_cross(ctx, step)?,
        MatrixCheckKind::VectorNorm => matrix_verify_vector::check_norm(ctx, step)?,
    };
    if ok {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::MatrixMismatch)
    }
}

fn check_arithmetic(ctx: &VerificationContext<'_>, step: &Step) -> CheckResult<bool> {
    let Some(left) = arithmetic_operand(ctx, &step.before)? else {
        return Ok(false);
    };
    let Some(right) = eval_matrix_expr(&step.after)? else {
        return Ok(false);
    };
    Ok(matrix_equal_in(&left, &right, ctx.active_domain.base_set))
}

/// Reads the step operand, falling back to the original matrix expression when
/// canonicalization collapsed an all-zero matrix sum into a scalar `0`.
fn arithmetic_operand(ctx: &VerificationContext<'_>, before: &Expr) -> CheckResult<Option<Matrix>> {
    if let Some(matrix) = eval_matrix_expr(before)? {
        return Ok(Some(matrix));
    }
    eval_matrix_expr(ctx.original_problem)
}

fn check_determinant(ctx: &VerificationContext<'_>, step: &Step) -> CheckResult<bool> {
    if let (Expr::Rel(op1, l1, r1), Expr::Rel(op2, l2, r2)) = (&step.before, &step.after) {
        if op1 != op2 {
            return Ok(false);
        }
        return check_det_relation(ctx, step, l1, r1, l2, r2);
    }
    let matrix = determinant_matrix(ctx, step)?;
    let Some(value) = determinant(&matrix) else {
        return Ok(false);
    };
    det_scalar_matches(ctx, &value, &step.after)
}

fn check_det_relation(
    ctx: &VerificationContext<'_>,
    step: &Step,
    l1: &Expr,
    r1: &Expr,
    l2: &Expr,
    r2: &Expr,
) -> CheckResult<bool> {
    let base_set = ctx.active_domain.base_set;
    let mut req_before = std::collections::BTreeSet::new();
    let mut req_after = std::collections::BTreeSet::new();
    super::domain_check::collect_required(&step.before, base_set, &mut req_before);
    super::domain_check::collect_required(&step.after, base_set, &mut req_after);
    let mut after_dom = crate::ast::Domain::real();
    after_dom.base_set = base_set;
    for c in req_after {
        after_dom.insert(c);
    }
    if super::domain_check_imply::covers_set(&after_dom, &req_before).is_err() {
        return Ok(false);
    }
    let mut count = 0usize;
    let Some(exp_l) = expand_det_expr(l1, base_set, &mut count, 0) else {
        return Ok(false);
    };
    let Some(exp_r) = expand_det_expr(r1, base_set, &mut count, 0) else {
        return Ok(false);
    };
    if count == 0 || count > 8 || exp_l.node_count() > 4096 || exp_r.node_count() > 4096 {
        return Ok(false);
    }
    Ok(det_scalar_matches(ctx, &exp_l, l2)? && det_scalar_matches(ctx, &exp_r, r2)?)
}

fn expand_det_expr(
    expr: &Expr,
    base_set: BaseSet,
    count: &mut usize,
    depth: usize,
) -> Option<Expr> {
    if depth > 48 || *count > 8 {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::Det(inner) => {
            let mat = matrix_expr(inner).ok()?;
            if mat
                .iter()
                .flatten()
                .any(|cell| !is_clean_det_scalar(cell, base_set, next))
            {
                return None;
            }
            *count += 1;
            determinant(&mat)
        }
        Expr::Add(items) => Some(Expr::add(
            items
                .iter()
                .map(|i| expand_det_expr(i, base_set, count, next))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(items) => Some(Expr::mul(
            items
                .iter()
                .map(|i| expand_det_expr(i, base_set, count, next))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, e) => Some(Expr::pow(
            expand_det_expr(b, base_set, count, next)?,
            expand_det_expr(e, base_set, count, next)?,
        )),
        Expr::Func(k, args) if is_scalar_det_func(*k) => Some(Expr::func(
            *k,
            args.iter()
                .map(|a| expand_det_expr(a, base_set, count, next))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Int(_)
        | Expr::Rat(_)
        | Expr::Symbol(_)
        | Expr::Const(crate::ast::MathConst::Pi | crate::ast::MathConst::E) => Some(expr.clone()),
        Expr::Const(crate::ast::MathConst::I) if base_set == BaseSet::Complex => Some(expr.clone()),
        _ => None,
    }
}

fn is_clean_det_scalar(expr: &Expr, base_set: BaseSet, depth: usize) -> bool {
    if depth > 48 {
        return false;
    }
    let next = depth + 1;
    match expr {
        Expr::Int(_)
        | Expr::Rat(_)
        | Expr::Symbol(_)
        | Expr::Const(crate::ast::MathConst::Pi | crate::ast::MathConst::E) => true,
        Expr::Const(crate::ast::MathConst::I) => base_set == BaseSet::Complex,
        Expr::Add(items) | Expr::Mul(items) => {
            items.iter().all(|i| is_clean_det_scalar(i, base_set, next))
        }
        Expr::Pow(b, e) => {
            is_clean_det_scalar(b, base_set, next) && is_clean_det_scalar(e, base_set, next)
        }
        Expr::Func(k, args) => {
            is_scalar_det_func(*k) && args.iter().all(|a| is_clean_det_scalar(a, base_set, next))
        }
        _ => false,
    }
}

fn is_scalar_det_func(kind: crate::ast::FuncKind) -> bool {
    use crate::ast::FuncKind as F;
    !matches!(
        kind,
        F::Dot
            | F::Cross
            | F::Lu
            | F::Qr
            | F::Nullspace
            | F::Colspace
            | F::Grad
            | F::Taylor
            | F::Laplace
            | F::InvLaplace
            | F::PrimeFactor
            | F::PolyDiv
    )
}

fn det_scalar_matches(
    ctx: &VerificationContext<'_>,
    value: &Expr,
    after: &Expr,
) -> CheckResult<bool> {
    let base_set = ctx.active_domain.base_set;
    if super::domain_check::check_domain(ctx.active_domain, value, after).is_err() {
        return Ok(false);
    }
    if eval::eval_diff_is_zero_in(value, after, base_set)
        || (base_set == BaseSet::Complex
            && super::complex_poly_equiv::complex_poly_trig_zero(value, after))
    {
        return Ok(true);
    }
    if base_set == BaseSet::Real
        && value.node_count() <= 512
        && let Some(ratio) = super::matrix_verify_core::change_base(value, after)
        && super::rational_eval::rational_diff_is_zero(&ratio, after)
    {
        return Ok(true);
    }
    let trig_ok = matches!(base_set, BaseSet::Real | BaseSet::Integer)
        && value.node_count() <= 1024
        && after.node_count() <= 1024
        && super::trig_equiv::equivalent(value, after);
    Ok(trig_ok)
}

fn determinant_matrix(ctx: &VerificationContext<'_>, step: &Step) -> CheckResult<Matrix> {
    if let Expr::Det(inner) = &step.before {
        return matrix_expr(inner);
    }
    if let Some(matrix) = eval_matrix_expr(&step.before)? {
        return Ok(matrix);
    }
    if let Expr::Det(inner) = ctx.original_problem {
        return matrix_expr(inner);
    }
    if let Expr::Matrix(rows) = ctx.original_problem {
        return validate(rows);
    }
    Err(VerifyFailure::MatrixMismatch)
}

/// Laplace expansion determinant.
pub(super) fn determinant(matrix: &Matrix) -> Option<Expr> {
    if matrix.is_empty() || matrix.len() != matrix[0].len() {
        return None;
    }
    determinant_recursive(matrix)
}

fn determinant_recursive(matrix: &Matrix) -> Option<Expr> {
    let size = matrix.len();
    if size == 1 {
        return Some(matrix[0][0].clone());
    }
    let mut terms = Vec::new();
    for column in 0..size {
        let minor = minor_matrix(matrix, column);
        let value = determinant_recursive(&minor)?;
        let mut factors = vec![matrix[0][column].clone(), value];
        if column % 2 == 1 {
            factors.insert(0, Expr::int(-1));
        }
        terms.push(Expr::mul(factors));
    }
    Some(Expr::add(terms))
}

fn minor_matrix(matrix: &Matrix, skip_column: usize) -> Matrix {
    matrix
        .iter()
        .skip(1)
        .map(|row| {
            row.iter()
                .enumerate()
                .filter(|(column, _)| *column != skip_column)
                .map(|(_, cell)| cell.clone())
                .collect()
        })
        .collect()
}

fn check_inverse(ctx: &VerificationContext<'_>, step: &Step) -> CheckResult<bool> {
    let base_set = ctx.active_domain.base_set;
    if let Some(result) = extraction_inverse(ctx, step, base_set)? {
        return Ok(result);
    }
    let (left, right) = inverse_operands(ctx, step)?;
    is_inverse_pair(&left, &right, base_set)
}

/// Verifies the final Gauss-Jordan extraction `[I | A^-1] -> A^-1`.
fn extraction_inverse(
    ctx: &VerificationContext<'_>,
    step: &Step,
    base_set: BaseSet,
) -> CheckResult<Option<bool>> {
    let Ok(before) = matrix_expr(&step.before) else {
        return Ok(None);
    };
    let size = before.len();
    if before.iter().any(|row| row.len() != 2 * size) {
        return Ok(None);
    }
    let left: Matrix = before.iter().map(|row| row[..size].to_vec()).collect();
    let right: Matrix = before.iter().map(|row| row[size..].to_vec()).collect();
    let identity = identity(size);
    if !matrix_equal_in(&left, &identity, base_set) {
        return Ok(None);
    }
    let Ok(after) = matrix_expr(&step.after) else {
        return Ok(Some(false));
    };
    if !matrix_equal_in(&right, &after, base_set) {
        return Ok(Some(false));
    }
    let Some(original) = original_inverse_matrix(ctx) else {
        return Ok(Some(false));
    };
    is_inverse_pair(&original, &right, base_set).map(Some)
}

fn unwrap_matrix_operand(expr: &Expr) -> Option<Matrix> {
    let mat = match expr {
        Expr::Matrix(rows) => validate(rows).ok()?,
        Expr::Pow(base, exp) if eval::eval_diff_is_zero(exp, &Expr::int(-1)) => {
            let Expr::Matrix(rows) = base.as_ref() else {
                return None;
            };
            validate(rows).ok()?
        }
        _ => return None,
    };
    (!mat.is_empty() && mat.iter().all(|row| row.len() == mat.len())).then_some(mat)
}

fn original_inverse_matrix(ctx: &VerificationContext<'_>) -> Option<Matrix> {
    unwrap_matrix_operand(ctx.original_problem)
}

fn is_inverse_pair(left: &Matrix, right: &Matrix, base_set: BaseSet) -> CheckResult<bool> {
    if left.is_empty()
        || right.is_empty()
        || left.len() != left[0].len()
        || right.len() != left.len()
    {
        return Ok(false);
    }
    let (Some(forward), Some(backward)) = (multiply(left, right), multiply(right, left)) else {
        return Ok(false);
    };
    let identity = identity(left.len());
    Ok(matrix_equal_in(&forward, &identity, base_set)
        && matrix_equal_in(&backward, &identity, base_set))
}

fn inverse_operands(ctx: &VerificationContext<'_>, step: &Step) -> CheckResult<(Matrix, Matrix)> {
    let left = unwrap_matrix_operand(&step.before)
        .or_else(|| original_inverse_matrix(ctx))
        .ok_or(VerifyFailure::MatrixMismatch)?;
    let candidate = match &step.after {
        Expr::Mul(items)
            if matches!(items.as_slice(), [Expr::Pow(det,exponent), Expr::Matrix(_)]
                if **exponent==Expr::int(-1) && matches!(crate::poly::multivar::MultiPoly::from_expr(det),Ok(Some(p)) if !p.is_zero())) =>
        {
            eval_matrix_expr(&step.after)?.ok_or(VerifyFailure::MatrixMismatch)?
        }
        other => matrix_expr(other)?,
    };
    Ok((left, candidate))
}

fn check_rank(ctx: &VerificationContext<'_>, step: &Step) -> CheckResult<bool> {
    let Some(matrix) = rank_matrix(ctx, step)? else {
        return Ok(false);
    };
    let Some(expected) = int_u32(&step.after) else {
        return Ok(false);
    };
    let Some(expected) = usize::try_from(expected).ok() else {
        return Ok(false);
    };
    Ok(super::matrix_verify_rank::check_rank(
        &matrix,
        expected,
        ctx.active_domain,
    ))
}

fn rank_matrix(ctx: &VerificationContext<'_>, step: &Step) -> CheckResult<Option<Matrix>> {
    if let Some(m) = eval_matrix_expr(&step.before)?.or(assigned_matrix(&step.before)?) {
        return Ok(Some(m));
    }
    if let Expr::Matrix(rows) = ctx.original_problem {
        return validate(rows).map(Some);
    }
    assigned_matrix(ctx.original_problem)
}

/// Extracts the operand matrix for rank/eigen steps.
pub(super) fn matrix_from_step(ctx: &VerificationContext<'_>, step: &Step) -> CheckResult<Matrix> {
    if let Some(m) = eval_matrix_expr(&step.before)?.or(assigned_matrix(&step.before)?) {
        return Ok(m);
    }
    if let Expr::Matrix(rows) = ctx.original_problem {
        return validate(rows);
    }
    assigned_matrix(ctx.original_problem)?.ok_or(VerifyFailure::MatrixMismatch)
}

fn assigned_matrix(expr: &Expr) -> CheckResult<Option<Matrix>> {
    match expr {
        Expr::Rel(crate::ast::RelOp::Eq, lhs, rhs) if matches!(lhs.as_ref(), Expr::Symbol(_)) => {
            match rhs.as_ref() {
                Expr::Matrix(rows) => validate(rows).map(Some),
                _ => Ok(None),
            }
        }
        _ => Ok(None),
    }
}
