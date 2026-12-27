//! Optimization under an explicit function definition.
#![forbid(unsafe_code)]

use crate::ast::{Expr, RelOp, SymbolId};
use crate::verify::domain_check_substitute;

use super::parse::parse_univar_opt;
use super::univar::solve_univar;

pub(super) fn solve_eval_where_opt(target: &Expr, cond: &Expr) -> Option<(Expr, Vec<Expr>)> {
    let Expr::Rel(RelOp::Eq, lhs, rhs) = cond else {
        return None;
    };
    let (fname, param) = match lhs.as_ref() {
        Expr::Mul(xs) if xs.len() == 2 => match (&xs[0], &xs[1]) {
            (Expr::Symbol(f), Expr::Symbol(p)) => (f, p),
            _ => return None,
        },
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if args.len() == 1 => match &args[0] {
            Expr::Symbol(p) => (name, p),
            _ => return None,
        },
        _ => return None,
    };
    let mut opt = parse_univar_opt(target)?;
    opt.obj = expand_mul_func(&opt.obj, fname, param, rhs)?;
    if opt.obj.free_symbols().contains(fname) {
        return None;
    }
    let solved = solve_univar(&opt)?;
    if opt.kind.is_arg() {
        (solved.pts.len() == 1).then(|| (solved.pts[0].clone(), vec![solved.val]))
    } else {
        Some((solved.val, vec![solved.pts.first()?.clone()]))
    }
}

fn expand_mul_func(expr: &Expr, fname: &SymbolId, param: &SymbolId, body: &Expr) -> Option<Expr> {
    match expr {
        Expr::Mul(xs) if xs.len() == 2 && xs[0] == Expr::Symbol(fname.clone()) => {
            Some(domain_check_substitute(body, param, &xs[1]))
        }
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if name == fname && args.len() == 1 => {
            Some(domain_check_substitute(body, param, &args[0]))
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
