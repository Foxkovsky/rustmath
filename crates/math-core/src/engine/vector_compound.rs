#![forbid(unsafe_code)]
//! Compound 3D vector algebra engine: evaluates arbitrary nested expressions of
//! vector linear combinations, `dot(u, v)`, `cross(u, v)`, and norms `|v|` / `|v|^(2k)`
//! with bottom-up multi-step traces.

use crate::ast::{Answer, Expr, FuncKind, MatrixCheckKind, Obligation, StepKind, Unsupported};
use crate::canon::eval::as_rat;

use super::eval_chain;
use super::kernels::KernelOutcome;
use super::m4_matrix_steps::{assemble, calculation, distinct, step};
use super::vector_compound_eval::{VecVal, eval_val, vec_val_to_expr, vector_matrix};

const DIM: &str = "matrix_dim_or_nesting";
const MAX_DEPTH: usize = 32;

/// True when `expr` uses explicit `dot`/`cross` or norm/power of a vector expression.
pub(crate) fn is_compound_vector_expr(expr: &Expr) -> bool {
    is_compound_depth(expr, 0)
}

fn is_compound_depth(expr: &Expr, depth: usize) -> bool {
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
                || is_compound_depth(base, next)
        }
        Expr::Add(items) | Expr::Mul(items) => {
            items.iter().any(|item| is_compound_depth(item, next))
        }
        _ => false,
    }
}

/// Evaluates a compound vector/scalar expression with bottom-up verified steps.
pub(crate) fn solve_compound(
    problem: &Expr,
    current: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let check_kind = primary_check_kind(problem, 0);
    let mut steps = Vec::new();
    let mut state = current.clone();
    for _ in 0..8 {
        let Some((next_expr, rule)) = reduce_one_layer(&state, 0)? else {
            break;
        };
        if !distinct(&next_expr, &state) {
            break;
        }
        steps.push(step(
            next_expr.clone(),
            Obligation::MatrixCheck { kind: check_kind },
            StepKind::Transform,
            rule,
        ));
        state = next_expr;
    }
    let val = eval_val(&state, 0)?;
    let final_expr = vec_val_to_expr(&val)?;
    let detail = final_calc_detail(&state, &final_expr);
    if steps.is_empty()
        && let Some(expanded) = expand_top_once(&state)?
        && distinct(&expanded, &state)
        && distinct(&expanded, &final_expr)
    {
        steps.push(step(
            expanded,
            Obligation::MatrixCheck { kind: check_kind },
            StepKind::Transform,
            expand_rule_for(check_kind),
        ));
    }
    let mut last = step(
        final_expr.clone(),
        Obligation::MatrixCheck { kind: check_kind },
        StepKind::Conclusion,
        "vector_ops_eval",
    );
    last.detail = detail;
    steps.push(last);
    Ok(assemble(steps, Some(Answer::Expr(final_expr))))
}

/// Reduces the deepest non-leaf vector/scalar sub-operations by one layer.
fn reduce_one_layer(
    expr: &Expr,
    depth: usize,
) -> Result<Option<(Expr, &'static str)>, Unsupported> {
    if depth > MAX_DEPTH {
        return Err(Unsupported::OutOfScope("expr_depth_budget_exceeded"));
    }
    let next = depth + 1;
    match expr {
        Expr::Func(FuncKind::Dot, args) if args.len() == 2 => {
            let (u, v) = (&args[0], &args[1]);
            if !is_leaf_vector(u) || !is_leaf_vector(v) {
                let ru = reduce_vec_operand(u, next)?;
                let rv = reduce_vec_operand(v, next)?;
                return Ok(Some((
                    Expr::func(FuncKind::Dot, vec![ru, rv]),
                    "vector_dot_expand",
                )));
            }
            Ok(None)
        }
        Expr::Func(FuncKind::Cross, args) if args.len() == 2 => {
            let (u, v) = (&args[0], &args[1]);
            if !is_leaf_vector(u) || !is_leaf_vector(v) {
                let ru = reduce_vec_operand(u, next)?;
                let rv = reduce_vec_operand(v, next)?;
                return Ok(Some((
                    Expr::func(FuncKind::Cross, vec![ru, rv]),
                    "vector_cross_expand",
                )));
            }
            Ok(None)
        }
        Expr::Func(FuncKind::Abs, args)
            if args.len() == 1 && !is_leaf_vector(&args[0]) && contains_matrix(&args[0], 0) =>
        {
            let inner = reduce_vec_operand(&args[0], next)?;
            Ok(Some((
                Expr::func(FuncKind::Abs, vec![inner]),
                "vector_norm_expand",
            )))
        }
        Expr::Pow(base, exp) => {
            if let Some((new_base, rule)) = reduce_one_layer(base, next)? {
                return Ok(Some((Expr::pow(new_base, exp.as_ref().clone()), rule)));
            }
            Ok(None)
        }
        Expr::Add(items) => reduce_list_layer(items, next, Expr::add),
        Expr::Mul(items) => reduce_list_layer(items, next, Expr::mul),
        _ => Ok(None),
    }
}

fn reduce_list_layer(
    items: &[Expr],
    depth: usize,
    build: fn(Vec<Expr>) -> Expr,
) -> Result<Option<(Expr, &'static str)>, Unsupported> {
    let mut changed: Option<&'static str> = None;
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        if let Some((reduced, rule)) = reduce_one_layer(item, depth)? {
            out.push(reduced);
            if changed.is_none() {
                changed = Some(rule);
            }
        } else if !is_leaf_vector(item) && is_compound_depth(item, 0) {
            let val = eval_val(item, depth)?;
            out.push(vec_val_to_expr(&val)?);
            if changed.is_none() {
                changed = Some(expand_rule_for(primary_check_kind(item, 0)));
            }
        } else {
            out.push(item.clone());
        }
    }
    Ok(changed.map(|rule| (build(out), rule)))
}

fn reduce_vec_operand(expr: &Expr, depth: usize) -> Result<Expr, Unsupported> {
    if is_leaf_vector(expr) {
        return Ok(expr.clone());
    }
    if let Some((reduced, _)) = reduce_one_layer(expr, depth)? {
        return Ok(reduced);
    }
    let val = eval_val(expr, depth)?;
    vec_val_to_expr(&val)
}

fn expand_top_once(expr: &Expr) -> Result<Option<Expr>, Unsupported> {
    match expr {
        Expr::Func(kind @ (FuncKind::Dot | FuncKind::Cross), args) if args.len() == 2 => {
            let (VecVal::Vec { elems: u, is_col }, VecVal::Vec { elems: v, .. }) =
                (eval_val(&args[0], 0)?, eval_val(&args[1], 0)?)
            else {
                return Ok(None);
            };
            if *kind == FuncKind::Cross {
                return Ok(Some(vector_matrix(super::vector::cross(&u, &v)?, is_col)));
            }
            if u.len() != v.len() {
                return Err(Unsupported::OutOfScope(DIM));
            }
            Ok(Some(Expr::add(
                u.into_iter()
                    .zip(v)
                    .map(|(a, b)| Expr::mul(vec![a, b]))
                    .collect(),
            )))
        }
        Expr::Pow(base, exp)
            if matches!(base.as_ref(), Expr::Func(FuncKind::Abs, a) if a.len() == 1)
                && as_rat(exp).is_some_and(|r| r == crate::num::Rat::from_i64(2)) =>
        {
            let Expr::Func(FuncKind::Abs, args) = base.as_ref() else {
                return Ok(None);
            };
            let VecVal::Vec { elems, .. } = eval_val(&args[0], 0)? else {
                return Ok(None);
            };
            Ok(Some(Expr::add(
                elems
                    .into_iter()
                    .map(|e| Expr::pow(e, Expr::int(2)))
                    .collect(),
            )))
        }
        _ => Ok(None),
    }
}

fn final_calc_detail(state: &Expr, final_expr: &Expr) -> Option<crate::ast::StepDetail> {
    if matches!(final_expr, Expr::Matrix(_)) {
        return None;
    }
    let expanded = expand_top_once(state).ok()??;
    if !expanded.free_symbols().is_empty() {
        return None;
    }
    let chain = compact_term_sum_chain(&expanded, final_expr)
        .unwrap_or_else(|| eval_chain::arith_eval_chain(&expanded, final_expr));
    (chain.len() >= 2).then(|| calculation(chain))
}

/// Evaluates all terms in an expanded sum simultaneously so dot-product arithmetic
/// renders as `a1*b1 + a2*b2 + ... = p1 + p2 + ... = total` without repeating products.
fn compact_term_sum_chain(expanded: &Expr, final_expr: &Expr) -> Option<Vec<Expr>> {
    let Expr::Add(terms) = expanded else {
        return None;
    };
    if terms.len() < 2 {
        return None;
    }
    let evaluated = terms
        .iter()
        .map(|term| crate::canon::canon(term).ok())
        .collect::<Option<Vec<_>>>()?;
    let summed = Expr::add(evaluated);
    let mut chain = vec![expanded.clone()];
    if chain.last() != Some(&summed) {
        chain.push(summed);
    }
    if chain.last() != Some(final_expr) {
        chain.push(final_expr.clone());
    }
    Some(chain)
}

fn is_leaf_vector(expr: &Expr) -> bool {
    matches!(expr, Expr::Matrix(_))
}

fn contains_matrix(expr: &Expr, depth: usize) -> bool {
    if depth > MAX_DEPTH {
        return false;
    }
    matches!(expr, Expr::Matrix(_)) || expr.any_child(|c| contains_matrix(c, depth + 1))
}

fn primary_check_kind(expr: &Expr, depth: usize) -> MatrixCheckKind {
    if depth > MAX_DEPTH {
        return MatrixCheckKind::VectorDot;
    }
    match expr {
        Expr::Func(FuncKind::Dot, _) => MatrixCheckKind::VectorDot,
        Expr::Func(FuncKind::Cross, _) => MatrixCheckKind::VectorCross,
        Expr::Func(FuncKind::Abs, _) => MatrixCheckKind::VectorNorm,
        Expr::Pow(b, _) => primary_check_kind(b, depth + 1),
        Expr::Add(items) | Expr::Mul(items) => {
            for item in items {
                let k = primary_check_kind(item, depth + 1);
                if matches!(
                    k,
                    MatrixCheckKind::VectorCross | MatrixCheckKind::VectorNorm
                ) {
                    return k;
                }
            }
            MatrixCheckKind::VectorDot
        }
        _ => MatrixCheckKind::VectorDot,
    }
}

fn expand_rule_for(kind: MatrixCheckKind) -> &'static str {
    match kind {
        MatrixCheckKind::VectorCross => "vector_cross_expand",
        MatrixCheckKind::VectorNorm => "vector_norm_expand",
        _ => "vector_dot_expand",
    }
}
