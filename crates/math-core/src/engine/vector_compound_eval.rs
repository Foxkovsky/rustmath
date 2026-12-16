#![forbid(unsafe_code)]
//! Budgeted exact evaluator for compound 3D vector algebra expressions.

use crate::ast::{Expr, FuncKind, MAX_MATRIX_DIM, Unsupported};
use crate::canon::canon;
use crate::canon::eval::as_rat;

use super::matrix_ops;

const DIM: &str = "matrix_dim_or_nesting";
const MAX_DEPTH: usize = 32;
const MAX_VEC_NODES: usize = 8192;

#[derive(Clone, Debug)]
pub(super) enum VecVal {
    Scalar(Expr),
    Vec { elems: Vec<Expr>, is_col: bool },
}

pub(super) fn eval_val(expr: &Expr, depth: usize) -> Result<VecVal, Unsupported> {
    let mut budget = MAX_VEC_NODES;
    eval_val_budget(expr, depth, &mut budget)
}

pub(super) fn vec_val_to_expr(val: &VecVal) -> Result<Expr, Unsupported> {
    match val {
        VecVal::Scalar(s) => canon(s),
        VecVal::Vec { elems, is_col } => {
            let clean: Vec<Expr> = elems.iter().map(canon).collect::<Result<_, _>>()?;
            let rows = if *is_col {
                clean.into_iter().map(|e| vec![e]).collect()
            } else {
                vec![clean]
            };
            Ok(Expr::matrix(rows))
        }
    }
}

fn spend_vec(budget: &mut usize, cost: usize) -> Result<(), Unsupported> {
    *budget = budget
        .checked_sub(cost)
        .ok_or(Unsupported::OutOfScope("expr_node_budget_exceeded"))?;
    Ok(())
}

fn eval_val_budget(expr: &Expr, depth: usize, budget: &mut usize) -> Result<VecVal, Unsupported> {
    if depth > MAX_DEPTH {
        return Err(Unsupported::OutOfScope("expr_depth_budget_exceeded"));
    }
    spend_vec(budget, 1)?;
    let next = depth + 1;
    match expr {
        Expr::Matrix(rows) => {
            matrix_ops::validate(rows)?;
            let (elems, is_col) = if rows.len() == 1 {
                (rows[0].clone(), false)
            } else if rows.iter().all(|r| r.len() == 1) {
                (rows.iter().map(|r| r[0].clone()).collect(), true)
            } else {
                return Err(Unsupported::OutOfScope(DIM));
            };
            if !(2..=MAX_MATRIX_DIM).contains(&elems.len()) {
                return Err(Unsupported::OutOfScope(DIM));
            }
            for e in &elems {
                spend_vec(budget, e.node_count())?;
            }
            Ok(VecVal::Vec { elems, is_col })
        }
        Expr::Func(FuncKind::Dot, args) => eval_dot(args, next, budget),
        Expr::Func(FuncKind::Cross, args) => eval_cross(args, next, budget),
        Expr::Func(FuncKind::Abs, args) => eval_abs(args, next, budget),
        Expr::Pow(base, exp) => eval_pow(base, exp, next, budget),
        Expr::Add(items) => eval_add(items, next, budget),
        Expr::Mul(items) => eval_mul(items, next, budget),
        other => Ok(VecVal::Scalar(canon(other)?)),
    }
}

fn eval_dot(args: &[Expr], depth: usize, budget: &mut usize) -> Result<VecVal, Unsupported> {
    let [u_expr, v_expr] = args else {
        return Err(Unsupported::OutOfScope(DIM));
    };
    let (VecVal::Vec { elems: u, .. }, VecVal::Vec { elems: v, .. }) = (
        eval_val_budget(u_expr, depth, budget)?,
        eval_val_budget(v_expr, depth, budget)?,
    ) else {
        return Err(Unsupported::OutOfScope(DIM));
    };
    if u.len() != v.len() || u.is_empty() {
        return Err(Unsupported::OutOfScope(DIM));
    }
    spend_vec(budget, u.len() * 3)?;
    let sum = Expr::add(
        u.into_iter()
            .zip(v)
            .map(|(a, b)| Expr::mul(vec![a, b]))
            .collect(),
    );
    Ok(VecVal::Scalar(canon(&sum)?))
}

fn eval_cross(args: &[Expr], depth: usize, budget: &mut usize) -> Result<VecVal, Unsupported> {
    let [u_expr, v_expr] = args else {
        return Err(Unsupported::OutOfScope(DIM));
    };
    let (VecVal::Vec { elems: u, is_col }, VecVal::Vec { elems: v, .. }) = (
        eval_val_budget(u_expr, depth, budget)?,
        eval_val_budget(v_expr, depth, budget)?,
    ) else {
        return Err(Unsupported::OutOfScope(DIM));
    };
    if u.len() != 3 || v.len() != 3 {
        return Err(Unsupported::OutOfScope(DIM));
    }
    let cost: usize = u.iter().chain(&v).map(Expr::node_count).sum();
    spend_vec(budget, cost.saturating_mul(2).saturating_add(16))?;
    let diff = |a: &Expr, b: &Expr, c: &Expr, d: &Expr| {
        canon(&Expr::add(vec![
            Expr::mul(vec![a.clone(), b.clone()]),
            Expr::mul(vec![Expr::int(-1), Expr::mul(vec![c.clone(), d.clone()])]),
        ]))
    };
    Ok(VecVal::Vec {
        elems: vec![
            diff(&u[1], &v[2], &u[2], &v[1])?,
            diff(&u[2], &v[0], &u[0], &v[2])?,
            diff(&u[0], &v[1], &u[1], &v[0])?,
        ],
        is_col,
    })
}

fn eval_abs(args: &[Expr], depth: usize, budget: &mut usize) -> Result<VecVal, Unsupported> {
    let [inner] = args else {
        return Err(Unsupported::OutOfScope(DIM));
    };
    match eval_val_budget(inner, depth, budget)? {
        VecVal::Vec { elems, .. } => {
            spend_vec(budget, elems.len() * 3)?;
            let sum_sq = canon(&Expr::add(
                elems
                    .into_iter()
                    .map(|e| Expr::pow(e, Expr::int(2)))
                    .collect(),
            ))?;
            Ok(VecVal::Scalar(canon(&Expr::func(
                FuncKind::Sqrt,
                vec![sum_sq],
            ))?))
        }
        VecVal::Scalar(s) => Ok(VecVal::Scalar(canon(&Expr::func(FuncKind::Abs, vec![s]))?)),
    }
}

fn eval_pow(
    base: &Expr,
    exp: &Expr,
    depth: usize,
    budget: &mut usize,
) -> Result<VecVal, Unsupported> {
    if let Expr::Func(FuncKind::Abs, args) = base
        && let [inner] = args.as_slice()
        && let Ok(VecVal::Vec { elems, .. }) = eval_val_budget(inner, depth, budget)
    {
        let Some(n) = as_rat(exp)
            .filter(crate::num::Rat::is_integer)
            .and_then(|r| r.numer().to_i64())
        else {
            return Err(Unsupported::OutOfScope(DIM));
        };
        if (2..=8).contains(&n) && n % 2 == 0 {
            spend_vec(budget, elems.len() * 3)?;
            let sum_sq = canon(&Expr::add(
                elems
                    .into_iter()
                    .map(|e| Expr::pow(e, Expr::int(2)))
                    .collect(),
            ))?;
            let val = if n == 2 {
                sum_sq
            } else {
                canon(&Expr::pow(sum_sq, Expr::int(n / 2)))?
            };
            return Ok(VecVal::Scalar(val));
        }
        return Err(Unsupported::OutOfScope(DIM));
    }
    let VecVal::Scalar(b) = eval_val_budget(base, depth, budget)? else {
        return Err(Unsupported::OutOfScope(DIM));
    };
    let VecVal::Scalar(e) = eval_val_budget(exp, depth, budget)? else {
        return Err(Unsupported::OutOfScope(DIM));
    };
    Ok(VecVal::Scalar(canon(&Expr::pow(b, e))?))
}

fn eval_add(items: &[Expr], depth: usize, budget: &mut usize) -> Result<VecVal, Unsupported> {
    if items.is_empty() {
        return Err(Unsupported::OutOfScope(DIM));
    }
    match eval_val_budget(&items[0], depth, budget)? {
        VecVal::Scalar(s0) => {
            let mut terms = vec![s0];
            for item in &items[1..] {
                let VecVal::Scalar(s) = eval_val_budget(item, depth, budget)? else {
                    return Err(Unsupported::OutOfScope(DIM));
                };
                terms.push(s);
            }
            Ok(VecVal::Scalar(canon(&Expr::add(terms))?))
        }
        VecVal::Vec { mut elems, is_col } => {
            for item in &items[1..] {
                let VecVal::Vec { elems: v, .. } = eval_val_budget(item, depth, budget)? else {
                    return Err(Unsupported::OutOfScope(DIM));
                };
                if v.len() != elems.len() {
                    return Err(Unsupported::OutOfScope(DIM));
                }
                spend_vec(budget, elems.len())?;
                for (slot, e) in elems.iter_mut().zip(v) {
                    *slot = canon(&Expr::add(vec![slot.clone(), e]))?;
                }
            }
            Ok(VecVal::Vec { elems, is_col })
        }
    }
}

fn eval_mul(items: &[Expr], depth: usize, budget: &mut usize) -> Result<VecVal, Unsupported> {
    if items.is_empty() {
        return Err(Unsupported::OutOfScope(DIM));
    }
    let mut scalars = Vec::new();
    let mut vec_val: Option<(Vec<Expr>, bool)> = None;
    for item in items {
        match eval_val_budget(item, depth, budget)? {
            VecVal::Scalar(s) => scalars.push(s),
            VecVal::Vec { elems, is_col } => {
                if vec_val.is_some() {
                    return Err(Unsupported::OutOfScope(DIM));
                }
                vec_val = Some((elems, is_col));
            }
        }
    }
    match vec_val {
        None => Ok(VecVal::Scalar(canon(&Expr::mul(scalars))?)),
        Some((elems, is_col)) if scalars.is_empty() => Ok(VecVal::Vec { elems, is_col }),
        Some((elems, is_col)) => {
            let scale = canon(&Expr::mul(scalars))?;
            spend_vec(budget, scale.node_count().saturating_mul(elems.len()))?;
            let scaled = elems
                .into_iter()
                .map(|e| canon(&Expr::mul(vec![scale.clone(), e])))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(VecVal::Vec {
                elems: scaled,
                is_col,
            })
        }
    }
}
