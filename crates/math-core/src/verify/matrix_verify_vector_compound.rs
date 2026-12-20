#![forbid(unsafe_code)]
//! Independent TCB verification for compound vector expressions combining
//! linear combinations, `dot(u, v)`, `cross(u, v)`, and vector norms `|v|` / `|v|^(2k)`.

use crate::ast::{BaseSet, Expr, FuncKind, MAX_MATRIX_DIM, MathConst, Step};

use super::matrix_verify_core::{CheckResult, matrix_expr};
use super::obligations::VerificationContext;
use super::{eval, exact_eval};

const MAX_DEPTH: usize = 32;
const MAX_VEC_NODES: usize = 8192;

#[derive(Clone, Debug)]
enum VecVal {
    Scalar(Expr),
    Vec(Vec<Expr>),
}

/// True when `expr` contains explicit `dot`/`cross` or a vector-typed norm/power expression.
pub(super) fn is_compound_vector(expr: &Expr, depth: usize) -> bool {
    if depth > MAX_DEPTH {
        return false;
    }
    let next = depth + 1;
    match expr {
        Expr::Func(FuncKind::Dot | FuncKind::Cross, _) => true,
        Expr::Func(FuncKind::Abs, args) => {
            args.len() == 1
                && !matches!(args[0], Expr::Matrix(_))
                && contains_matrix(&args[0], next)
        }
        Expr::Pow(base, _) => {
            matches!(base.as_ref(), Expr::Func(FuncKind::Abs, args) if args.len() == 1 && contains_matrix(&args[0], next))
                || is_compound_vector(base, next)
        }
        Expr::Add(items) | Expr::Mul(items) => {
            items.iter().any(|item| is_compound_vector(item, next))
        }
        _ => false,
    }
}

/// Verifies `step.before == step.after` as exact compound vector/scalar expressions.
pub(super) fn check_compound(ctx: &VerificationContext<'_>, step: &Step) -> CheckResult<bool> {
    let base_set = ctx.active_domain.base_set;
    if super::domain_check::check_domain(ctx.active_domain, &step.before, &step.after).is_err() {
        return Ok(false);
    }
    let mut left_budget = MAX_VEC_NODES;
    let Some(left) = eval_val(&step.before, base_set, 0, &mut left_budget) else {
        return Ok(false);
    };
    let mut right_budget = MAX_VEC_NODES;
    let Some(right) = eval_val(&step.after, base_set, 0, &mut right_budget) else {
        return Ok(false);
    };
    Ok(vec_vals_equal(&left, &right, base_set))
}

pub(super) fn nonzero_norm_product(expr: &Expr) -> bool {
    let factors = match expr {
        Expr::Mul(items) => items.as_slice(),
        _ => std::slice::from_ref(expr),
    };
    let mut budget = MAX_VEC_NODES;
    !factors.is_empty()
        && factors.iter().all(|factor| {
            let Expr::Func(FuncKind::Abs, args) = factor else {
                return false;
            };
            let [v @ Expr::Matrix(_)] = args.as_slice() else {
                return false;
            };
            let Some(VecVal::Vec(entries)) = eval_matrix_vec(v, BaseSet::Real, &mut budget) else {
                return false;
            };
            exact_eval::constant_rational(&norm_sq_expr(&entries)).is_some_and(|s| s.is_positive())
        })
}

fn spend(budget: &mut usize, cost: usize) -> Option<()> {
    *budget = budget.checked_sub(cost)?;
    Some(())
}

fn vec_vals_equal(left: &VecVal, right: &VecVal, base_set: BaseSet) -> bool {
    match (left, right) {
        (VecVal::Scalar(a), VecVal::Scalar(b)) => eval::eval_diff_is_zero_in(a, b, base_set),
        (VecVal::Vec(a), VecVal::Vec(b)) => {
            a.len() == b.len()
                && a.iter()
                    .zip(b)
                    .all(|(x, y)| eval::eval_diff_is_zero_in(x, y, base_set))
        }
        _ => false,
    }
}

fn eval_val(expr: &Expr, base_set: BaseSet, depth: usize, budget: &mut usize) -> Option<VecVal> {
    if depth > MAX_DEPTH {
        return None;
    }
    spend(budget, 1)?;
    let next = depth + 1;
    match expr {
        Expr::Matrix(_) => eval_matrix_vec(expr, base_set, budget),
        Expr::Func(FuncKind::Dot, args) => eval_dot(args, base_set, next, budget),
        Expr::Func(FuncKind::Cross, args) => eval_cross(args, base_set, next, budget),
        Expr::Func(FuncKind::Abs, args) => eval_abs(args, base_set, next, budget),
        Expr::Pow(base, exp) => eval_pow(base, exp, base_set, next, budget),
        Expr::Add(items) => eval_add(items, base_set, next, budget),
        Expr::Mul(items) => eval_mul(items, base_set, next, budget),
        Expr::Int(_)
        | Expr::Rat(_)
        | Expr::Symbol(_)
        | Expr::Const(MathConst::Pi | MathConst::E) => Some(VecVal::Scalar(expr.clone())),
        Expr::Const(MathConst::I) if base_set == BaseSet::Complex => {
            Some(VecVal::Scalar(expr.clone()))
        }
        Expr::Func(kind, args) if is_pure_scalar_func(*kind) => {
            if !args.iter().all(|a| is_clean_scalar(a, base_set, next)) {
                return None;
            }
            spend(budget, expr.node_count())?;
            Some(VecVal::Scalar(Expr::func(*kind, args.clone())))
        }
        _ => None,
    }
}

fn eval_matrix_vec(expr: &Expr, base_set: BaseSet, budget: &mut usize) -> Option<VecVal> {
    let mat = matrix_expr(expr).ok()?;
    let elems: Vec<Expr> = if mat.len() == 1 {
        mat.into_iter().next()?
    } else if mat.iter().all(|row| row.len() == 1) {
        mat.into_iter()
            .filter_map(|row| row.into_iter().next())
            .collect()
    } else {
        return None;
    };
    if !(2..=MAX_MATRIX_DIM).contains(&elems.len()) {
        return None;
    }
    for e in &elems {
        if !is_clean_scalar(e, base_set, 0) {
            return None;
        }
        spend(budget, e.node_count())?;
    }
    Some(VecVal::Vec(elems))
}

fn eval_dot(args: &[Expr], base_set: BaseSet, depth: usize, budget: &mut usize) -> Option<VecVal> {
    let [u_expr, v_expr] = args else {
        return None;
    };
    let (VecVal::Vec(u), VecVal::Vec(v)) = (
        eval_val(u_expr, base_set, depth, budget)?,
        eval_val(v_expr, base_set, depth, budget)?,
    ) else {
        return None;
    };
    if u.len() != v.len() || u.is_empty() {
        return None;
    }
    spend(budget, u.len() * 3)?;
    let terms = u
        .into_iter()
        .zip(v)
        .map(|(a, b)| Expr::mul(vec![a, b]))
        .collect();
    Some(VecVal::Scalar(Expr::add(terms)))
}

fn eval_cross(
    args: &[Expr],
    base_set: BaseSet,
    depth: usize,
    budget: &mut usize,
) -> Option<VecVal> {
    let [u_expr, v_expr] = args else {
        return None;
    };
    let (VecVal::Vec(u), VecVal::Vec(v)) = (
        eval_val(u_expr, base_set, depth, budget)?,
        eval_val(v_expr, base_set, depth, budget)?,
    ) else {
        return None;
    };
    if u.len() != 3 || v.len() != 3 {
        return None;
    }
    let cost: usize = u.iter().chain(&v).map(Expr::node_count).sum();
    spend(budget, cost.saturating_mul(2).saturating_add(16))?;
    let diff = |a: &Expr, b: &Expr, c: &Expr, d: &Expr| {
        Expr::add(vec![
            Expr::mul(vec![a.clone(), b.clone()]),
            Expr::mul(vec![Expr::int(-1), Expr::mul(vec![c.clone(), d.clone()])]),
        ])
    };
    Some(VecVal::Vec(vec![
        diff(&u[1], &v[2], &u[2], &v[1]),
        diff(&u[2], &v[0], &u[0], &v[2]),
        diff(&u[0], &v[1], &u[1], &v[0]),
    ]))
}

fn eval_abs(args: &[Expr], base_set: BaseSet, depth: usize, budget: &mut usize) -> Option<VecVal> {
    let [inner] = args else {
        return None;
    };
    match eval_val(inner, base_set, depth, budget)? {
        VecVal::Vec(elems) => {
            if !matches!(base_set, BaseSet::Real | BaseSet::Integer) {
                return None;
            }
            spend(budget, elems.len() * 3)?;
            let sum_sq = norm_sq_expr(&elems);
            Some(VecVal::Scalar(Expr::func(FuncKind::Sqrt, vec![sum_sq])))
        }
        VecVal::Scalar(s) => Some(VecVal::Scalar(Expr::func(FuncKind::Abs, vec![s]))),
    }
}

fn eval_pow(
    base: &Expr,
    exp: &Expr,
    base_set: BaseSet,
    depth: usize,
    budget: &mut usize,
) -> Option<VecVal> {
    if let Expr::Func(FuncKind::Abs, args) = base
        && let [inner] = args.as_slice()
        && let Some(VecVal::Vec(elems)) = eval_val(inner, base_set, depth, budget)
    {
        if !matches!(base_set, BaseSet::Real | BaseSet::Integer) {
            return None;
        }
        let n = exact_eval::as_int(exp)?.to_i64()?;
        if (2..=8).contains(&n) && n % 2 == 0 {
            spend(budget, elems.len() * 3)?;
            let sum_sq = norm_sq_expr(&elems);
            let half = n / 2;
            let val = if half == 1 {
                sum_sq
            } else {
                Expr::pow(sum_sq, Expr::int(half))
            };
            return Some(VecVal::Scalar(val));
        }
        if !(-4..=-1).contains(&n) {
            return None;
        }
    }
    let VecVal::Scalar(b) = eval_val(base, base_set, depth, budget)? else {
        return None;
    };
    let VecVal::Scalar(e) = eval_val(exp, base_set, depth, budget)? else {
        return None;
    };
    Some(VecVal::Scalar(Expr::pow(b, e)))
}

fn eval_add(items: &[Expr], base_set: BaseSet, depth: usize, budget: &mut usize) -> Option<VecVal> {
    if items.is_empty() {
        return None;
    }
    let first = eval_val(&items[0], base_set, depth, budget)?;
    match first {
        VecVal::Scalar(s0) => {
            let mut scalars = vec![s0];
            for item in &items[1..] {
                let VecVal::Scalar(s) = eval_val(item, base_set, depth, budget)? else {
                    return None;
                };
                scalars.push(s);
            }
            Some(VecVal::Scalar(Expr::add(scalars)))
        }
        VecVal::Vec(mut acc) => {
            for item in &items[1..] {
                let VecVal::Vec(v) = eval_val(item, base_set, depth, budget)? else {
                    return None;
                };
                if v.len() != acc.len() {
                    return None;
                }
                spend(budget, acc.len())?;
                for (slot, elem) in acc.iter_mut().zip(v) {
                    *slot = Expr::add(vec![slot.clone(), elem]);
                }
            }
            Some(VecVal::Vec(acc))
        }
    }
}

fn eval_mul(items: &[Expr], base_set: BaseSet, depth: usize, budget: &mut usize) -> Option<VecVal> {
    if items.is_empty() {
        return None;
    }
    let mut scalars = Vec::new();
    let mut vec_val: Option<Vec<Expr>> = None;
    for item in items {
        match eval_val(item, base_set, depth, budget)? {
            VecVal::Scalar(s) => scalars.push(s),
            VecVal::Vec(v) => {
                if vec_val.is_some() {
                    return None;
                }
                vec_val = Some(v);
            }
        }
    }
    match vec_val {
        None => Some(VecVal::Scalar(Expr::mul(scalars))),
        Some(v) if scalars.is_empty() => Some(VecVal::Vec(v)),
        Some(v) => {
            let scale = if scalars.len() == 1 {
                scalars.remove(0)
            } else {
                Expr::mul(scalars)
            };
            spend(budget, scale.node_count().saturating_mul(v.len()))?;
            Some(VecVal::Vec(
                v.into_iter()
                    .map(|elem| Expr::mul(vec![scale.clone(), elem]))
                    .collect(),
            ))
        }
    }
}

fn norm_sq_expr(elems: &[Expr]) -> Expr {
    Expr::add(
        elems
            .iter()
            .map(|e| Expr::pow(e.clone(), Expr::int(2)))
            .collect(),
    )
}

fn is_clean_scalar(expr: &Expr, base_set: BaseSet, depth: usize) -> bool {
    if depth > MAX_DEPTH {
        return false;
    }
    let next = depth + 1;
    match expr {
        Expr::Int(_)
        | Expr::Rat(_)
        | Expr::Symbol(_)
        | Expr::Const(MathConst::Pi | MathConst::E) => true,
        Expr::Const(MathConst::I) => base_set == BaseSet::Complex,
        Expr::Add(items) | Expr::Mul(items) => {
            items.iter().all(|i| is_clean_scalar(i, base_set, next))
        }
        Expr::Pow(b, e) => is_clean_scalar(b, base_set, next) && is_clean_scalar(e, base_set, next),
        Expr::Func(k, args) => {
            is_pure_scalar_func(*k) && args.iter().all(|a| is_clean_scalar(a, base_set, next))
        }
        _ => false,
    }
}

fn is_pure_scalar_func(kind: FuncKind) -> bool {
    !matches!(
        kind,
        FuncKind::Dot
            | FuncKind::Cross
            | FuncKind::Lu
            | FuncKind::Qr
            | FuncKind::Nullspace
            | FuncKind::Colspace
            | FuncKind::Grad
            | FuncKind::Taylor
            | FuncKind::Laplace
            | FuncKind::InvLaplace
            | FuncKind::PrimeFactor
            | FuncKind::PolyDiv
    )
}

fn contains_matrix(expr: &Expr, depth: usize) -> bool {
    if depth > MAX_DEPTH {
        return false;
    }
    matches!(expr, Expr::Matrix(_)) || expr.any_child(|c| contains_matrix(c, depth + 1))
}
