#![forbid(unsafe_code)]
//! Solver wrapper for equations and inequalities containing symbolic determinants.
//!
//! Expands every `Expr::Det(M)` in a relational problem into its exact scalar
//! determinant (plus optional real compound-angle contraction like
//! `cos(A)cos(B) + sin(A)sin(B) -> cos(A - B)`), delegates to the standard
//! verified solver, prepends the verified determinant-expansion step, and
//! re-verifies the combined proof.

use crate::ast::{
    Confidence, Expr, FuncKind, MatrixCheckKind, Obligation, Opts, Report, RuleId, Solution, Step,
    StepKind, Unsupported,
};
use crate::canon::canon;
use crate::verify::verify;

use super::matrix_ops;

const MAX_DEPTH: usize = 48;

/// True when `input` is a relation (`=`, `<`, `<=`, `>`, `>=`) containing a determinant
/// and no unsupported calculus/ODE/sum nodes.
pub(crate) fn is_det_relation(input: &Expr) -> bool {
    let Expr::Rel(_, left, right) = input else {
        return false;
    };
    (contains_det(left, 0) || contains_det(right, 0))
        && !contains_forbidden(left, 0)
        && !contains_forbidden(right, 0)
}

/// Solves a determinant equation or inequality by expanding all determinants in Step 1
/// and delegating the resulting scalar relation to the verified solver pipeline.
pub(crate) fn solve_det_relation(
    input: &Expr,
    opts: &Opts,
) -> Result<(Solution, Report), Unsupported> {
    let Expr::Rel(op, left, right) = input else {
        return Err(Unsupported::OutOfScope("m4_pending: matrices"));
    };
    let allow_real_trig = !opts.allow_complex();
    let mut det_pair: Option<(Expr, Expr)> = None;
    let exp_left = expand_dets(left, allow_real_trig, &mut det_pair, 0)?;
    let exp_right = expand_dets(right, allow_real_trig, &mut det_pair, 0)?;
    if contains_det(&exp_left, 0) || contains_det(&exp_right, 0) {
        return Err(Unsupported::OutOfScope("m4_pending: matrices"));
    }
    let expanded = Expr::rel(*op, exp_left, exp_right);
    if expanded == *input || crate::verify::is_no_op(input, &expanded) {
        return Err(Unsupported::OutOfScope("m4_pending: matrices"));
    }
    let (mut inner, _inner_report) = super::api::solve_inner(&expanded, opts)?;
    let args = match det_pair {
        Some((det_node, scalar)) => vec![det_node, scalar],
        None => Vec::new(),
    };
    let expand_step = Step {
        rule: RuleId::new("matrix_det_eval"),
        before: input.clone(),
        after: expanded,
        obligation: Obligation::MatrixCheck {
            kind: MatrixCheckKind::Determinant,
        },
        confidence: Confidence::Proved,
        args,
        kind: StepKind::Transform,
        detail: None,
        substeps: Vec::new(),
    };
    inner.steps.insert(0, expand_step);
    inner.alternatives.clear();
    inner.alternative_eligible_count = 0;
    inner.problem = input.clone();
    let report = verify(&inner);
    if !report.passed() {
        return Err(Unsupported::OutOfScope("verification_failed"));
    }
    Ok((inner, report))
}

fn expand_dets(
    expr: &Expr,
    allow_real_trig: bool,
    det_pair: &mut Option<(Expr, Expr)>,
    depth: usize,
) -> Result<Expr, Unsupported> {
    if depth > MAX_DEPTH {
        return Err(Unsupported::OutOfScope("expr_depth_budget_exceeded"));
    }
    let next = depth + 1;
    match expr {
        Expr::Det(inner) => {
            let Expr::Matrix(rows) = inner.as_ref() else {
                return Err(Unsupported::OutOfScope("m4_pending: matrices"));
            };
            let matrix = matrix_ops::validate(rows)?;
            let raw = matrix_ops::determinant(&matrix)?;
            let scalar = simplify_det_scalar(&raw, allow_real_trig)?;
            if det_pair.is_none() {
                *det_pair = Some((expr.clone(), scalar.clone()));
            }
            Ok(scalar)
        }
        Expr::Add(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(expand_dets(item, allow_real_trig, det_pair, next)?);
            }
            Ok(Expr::add(out))
        }
        Expr::Mul(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(expand_dets(item, allow_real_trig, det_pair, next)?);
            }
            Ok(Expr::mul(out))
        }
        Expr::Pow(base, exp) => Ok(Expr::pow(
            expand_dets(base, allow_real_trig, det_pair, next)?,
            expand_dets(exp, allow_real_trig, det_pair, next)?,
        )),
        Expr::Func(kind, args) => {
            let mut out = Vec::with_capacity(args.len());
            for arg in args {
                out.push(expand_dets(arg, allow_real_trig, det_pair, next)?);
            }
            Ok(Expr::func(*kind, out))
        }
        other => Ok(other.clone()),
    }
}

fn simplify_det_scalar(raw: &Expr, allow_real_trig: bool) -> Result<Expr, Unsupported> {
    let canonical = canon(raw)?;
    if !allow_real_trig {
        return Ok(canonical);
    }
    if let Some(contracted) = contract_compound_angle(&canonical)? {
        return Ok(contracted);
    }
    if let Some(rewritten) = super::m3_trig_identities::symbolic_rewrite(&canonical) {
        return canon(&rewritten);
    }
    Ok(canonical)
}

/// Contracts `cos(A)cos(B) ± sin(A)sin(B) -> cos(A ∓ B)` and
/// `sin(A)cos(B) ± cos(A)sin(B) -> sin(A ± B)` in real mode.
fn contract_compound_angle(expr: &Expr) -> Result<Option<Expr>, Unsupported> {
    let Expr::Add(terms) = expr else {
        return Ok(None);
    };
    let [t1, t2] = terms.as_slice() else {
        return Ok(None);
    };
    let (Some((s1, k1a, a1, k1b, b1)), Some((s2, k2a, a2, k2b, b2))) =
        (trig_pair(t1), trig_pair(t2))
    else {
        return Ok(None);
    };
    if k1a == FuncKind::Cos
        && k1b == FuncKind::Cos
        && k2a == FuncKind::Sin
        && k2b == FuncKind::Sin
        && same_unordered(&a1, &b1, &a2, &b2)
    {
        return Ok(Some(signed_trig(
            FuncKind::Cos,
            a1,
            b1,
            if s1 == s2 { -1 } else { 1 },
            s1,
        )?));
    }
    if k1a == FuncKind::Sin
        && k1b == FuncKind::Sin
        && k2a == FuncKind::Cos
        && k2b == FuncKind::Cos
        && same_unordered(&a1, &b1, &a2, &b2)
    {
        return Ok(Some(signed_trig(
            FuncKind::Cos,
            a2,
            b2,
            if s1 == s2 { -1 } else { 1 },
            s2,
        )?));
    }
    // Match `sin(A)cos(B) ± sin(B)cos(A)` (after canon orders Sin before Cos).
    if k1a == FuncKind::Sin
        && k1b == FuncKind::Cos
        && k2a == FuncKind::Sin
        && k2b == FuncKind::Cos
        && a1 == b2
        && b1 == a2
    {
        return Ok(Some(signed_trig(
            FuncKind::Sin,
            a1,
            b1,
            if s1 == s2 { 1 } else { -1 },
            s1,
        )?));
    }
    Ok(None)
}

fn signed_trig(
    kind: FuncKind,
    a: Expr,
    b: Expr,
    angle_sign: i64,
    outer_sign: i8,
) -> Result<Expr, Unsupported> {
    let angle = canon(&Expr::add(vec![
        a,
        Expr::mul(vec![Expr::int(angle_sign), b]),
    ]))?;
    let base = Expr::func(kind, vec![angle]);
    if outer_sign < 0 {
        canon(&Expr::mul(vec![Expr::int(-1), base]))
    } else {
        Ok(base)
    }
}

fn same_unordered(a1: &Expr, b1: &Expr, a2: &Expr, b2: &Expr) -> bool {
    (a1 == a2 && b1 == b2) || (a1 == b2 && b1 == a2)
}

fn trig_pair(term: &Expr) -> Option<(i8, FuncKind, Expr, FuncKind, Expr)> {
    let Expr::Mul(items) = term else {
        return None;
    };
    let mut sign: i8 = 1;
    let mut trig: Vec<(FuncKind, Expr)> = Vec::new();
    for item in items {
        if let Some(r) = crate::canon::eval::as_rat(item) {
            if r == crate::num::Rat::from_i64(-1) {
                sign = -sign;
            } else if r != crate::num::Rat::one() {
                return None;
            }
        } else if let Expr::Func(kind @ (FuncKind::Sin | FuncKind::Cos), args) = item
            && let [arg] = args.as_slice()
        {
            trig.push((*kind, arg.clone()));
        } else {
            return None;
        }
    }
    if trig.len() != 2 {
        return None;
    }
    Some((
        sign,
        trig[0].0,
        trig[0].1.clone(),
        trig[1].0,
        trig[1].1.clone(),
    ))
}

fn contains_det(expr: &Expr, depth: usize) -> bool {
    if depth > MAX_DEPTH {
        return false;
    }
    matches!(expr, Expr::Det(_)) || expr.any_child(|c| contains_det(c, depth + 1))
}

fn contains_forbidden(expr: &Expr, depth: usize) -> bool {
    if depth > MAX_DEPTH {
        return true;
    }
    matches!(
        expr,
        Expr::Deriv { .. }
            | Expr::Limit { .. }
            | Expr::Integral { .. }
            | Expr::EvalBar { .. }
            | Expr::Sum { .. }
            | Expr::FuncCall { .. }
    ) || expr.any_child(|c| contains_forbidden(c, depth + 1))
}
