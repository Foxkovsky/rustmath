//! Optimization under an explicit function definition.
#![forbid(unsafe_code)]

use crate::ast::{Expr, RelOp, SymbolId};

use super::super::domain_check;
use super::parse::parse_univar_opt;

pub(super) fn verify_eval_where_opt(
    target: &Expr,
    cond: &Expr,
    claimed: &Expr,
    step_args: &[Expr],
) -> bool {
    let Expr::Rel(RelOp::Eq, lhs, rhs) = cond else {
        return false;
    };
    let (fname, param) = match lhs.as_ref() {
        Expr::Mul(xs) if xs.len() == 2 => match (&xs[0], &xs[1]) {
            (Expr::Symbol(f), Expr::Symbol(p)) => (f, p),
            _ => return false,
        },
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if args.len() == 1 => match &args[0] {
            Expr::Symbol(p) => (name, p),
            _ => return false,
        },
        _ => return false,
    };
    let Some(mut opt) = parse_univar_opt(target) else {
        return false;
    };
    let Some(expanded) = expand_mul_func(&opt.obj, fname, param, rhs) else {
        return false;
    };
    if expanded.free_symbols().contains(fname) {
        return false;
    }
    opt.obj = expanded;
    let Some(w) = step_args.first() else {
        return false;
    };
    if opt.kind.is_arg() {
        super::verify_univar_any(&opt, w, claimed, Some(core::slice::from_ref(claimed)))
    } else {
        super::verify_univar_any(&opt, claimed, w, None)
    }
}

fn expand_mul_func(expr: &Expr, fname: &SymbolId, param: &SymbolId, body: &Expr) -> Option<Expr> {
    match expr {
        Expr::Mul(xs) if xs.len() == 2 && xs[0] == Expr::Symbol(fname.clone()) => {
            Some(domain_check::substitute_expr(body, param, &xs[1]))
        }
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if name == fname && args.len() == 1 => {
            Some(domain_check::substitute_expr(body, param, &args[0]))
        }
        Expr::Add(xs) => xs
            .iter()
            .map(|x| expand_mul_func(x, fname, param, body))
            .collect::<Option<Vec<_>>>()
            .map(Expr::add),
        Expr::Mul(xs) => xs
            .iter()
            .map(|x| expand_mul_func(x, fname, param, body))
            .collect::<Option<Vec<_>>>()
            .map(Expr::mul),
        Expr::Pow(b, e) => Some(Expr::pow(
            expand_mul_func(b, fname, param, body)?,
            expand_mul_func(e, fname, param, body)?,
        )),
        other => Some(other.clone()),
    }
}
