//! Linear 2x2 first-order ODE system parsing helpers for the independent verifier.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Expr, SymbolId, VerifyFailure};

use super::super::complex_verify_core as exact;
use super::super::domain_check::substitute_expr;
use super::super::eval;
use super::super::ode_step_support::{add, mul, neg};
use super::polynomial;

pub(super) fn collect_sys_derivs(
    expr: &Expr,
    deps: &mut BTreeSet<SymbolId>,
    indep: &mut Option<SymbolId>,
) -> Result<(), VerifyFailure> {
    match expr {
        Expr::Deriv { body, var, order } => {
            let Expr::Symbol(dep) = body.as_ref() else {
                return Err(VerifyFailure::OdeMismatch);
            };
            let v = var.clone().unwrap_or_else(|| SymbolId::new("t"));
            if *order != 1 || indep.as_ref().is_some_and(|cur| cur != &v) {
                return Err(VerifyFailure::OdeMismatch);
            }
            *indep = Some(v);
            deps.insert(dep.clone());
            Ok(())
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) | Expr::FuncCall { args: xs, .. } => xs
            .iter()
            .try_for_each(|x| collect_sys_derivs(x, deps, indep)),
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_sys_derivs(a, deps, indep)?;
            collect_sys_derivs(b, deps, indep)
        }
        _ => Ok(()),
    }
}

pub(super) fn extract_linear_matrix(
    eqs: &[(&Expr, &Expr)],
    dep: &[SymbolId; 2],
    indep: &SymbolId,
) -> Result<[(Expr, Expr); 2], VerifyFailure> {
    let r0 = eval_linear_row(eqs[0].0, eqs[0].1, dep, indep)?;
    let r1 = eval_linear_row(eqs[1].0, eqs[1].1, dep, indep)?;
    let d = [
        [r0[0].clone(), r0[1].clone()],
        [r1[0].clone(), r1[1].clone()],
    ];
    let s = [
        [neg(r0[2].clone()), neg(r0[3].clone())],
        [neg(r1[2].clone()), neg(r1[3].clone())],
    ];
    let det = add(vec![
        mul(vec![d[0][0].clone(), d[1][1].clone()]),
        neg(mul(vec![d[0][1].clone(), d[1][0].clone()])),
    ]);
    if eval::equivalent(&det, &Expr::int(0)) {
        return Err(VerifyFailure::OdeMismatch);
    }
    let inv_det = Expr::pow(det, Expr::int(-1));
    let mk = |r: usize, c: usize| {
        let num = if r == 0 {
            add(vec![
                mul(vec![d[1][1].clone(), s[0][c].clone()]),
                neg(mul(vec![d[0][1].clone(), s[1][c].clone()])),
            ])
        } else {
            add(vec![
                mul(vec![d[0][0].clone(), s[1][c].clone()]),
                neg(mul(vec![d[1][0].clone(), s[0][c].clone()])),
            ])
        };
        mul(vec![num, inv_det.clone()])
    };
    Ok([(mk(0, 0), mk(0, 1)), (mk(1, 0), mk(1, 1))])
}

fn eval_linear_row(
    left: &Expr,
    right: &Expr,
    dep: &[SymbolId; 2],
    indep: &SymbolId,
) -> Result<[Expr; 4], VerifyFailure> {
    let m0 = SymbolId::new("#sys_d0");
    let m1 = SymbolId::new("#sys_d1");
    let vars = [&m0, &m1, &dep[0], &dep[1]];
    let res = add(vec![left.clone(), neg(right.clone())]);
    let flat = replace_sys_derivs(&res, dep, indep, &m0, &m1);
    if !polynomial(&flat) {
        return Err(VerifyFailure::OdeMismatch);
    }
    let mut c = [Expr::int(0), Expr::int(0), Expr::int(0), Expr::int(0)];
    for (i, slot) in c.iter_mut().enumerate() {
        let mut v = flat.clone();
        for (j, sym) in vars.iter().enumerate() {
            v = substitute_expr(&v, sym, &Expr::int(i64::from(i == j)));
        }
        if exact::real_value(&v).is_none() {
            return Err(VerifyFailure::OdeMismatch);
        }
        *slot = v;
    }
    let rebuilt = add(vec![
        mul(vec![c[0].clone(), Expr::Symbol(m0)]),
        mul(vec![c[1].clone(), Expr::Symbol(m1)]),
        mul(vec![c[2].clone(), Expr::Symbol(dep[0].clone())]),
        mul(vec![c[3].clone(), Expr::Symbol(dep[1].clone())]),
    ]);
    if !eval::equivalent(&flat, &rebuilt) {
        return Err(VerifyFailure::OdeMismatch);
    }
    Ok(c)
}

fn replace_sys_derivs(
    expr: &Expr,
    dep: &[SymbolId; 2],
    indep: &SymbolId,
    m0: &SymbolId,
    m1: &SymbolId,
) -> Expr {
    match expr {
        Expr::Deriv {
            body,
            var,
            order: 1,
        } if var.as_ref().is_none_or(|v| v == indep) => {
            if matches!(body.as_ref(), Expr::Symbol(n) if n == &dep[0]) {
                return Expr::Symbol(m0.clone());
            }
            if matches!(body.as_ref(), Expr::Symbol(n) if n == &dep[1]) {
                return Expr::Symbol(m1.clone());
            }
            expr.clone()
        }
        Expr::Add(xs) => add(xs
            .iter()
            .map(|e| replace_sys_derivs(e, dep, indep, m0, m1))
            .collect()),
        Expr::Mul(xs) => mul(xs
            .iter()
            .map(|e| replace_sys_derivs(e, dep, indep, m0, m1))
            .collect()),
        Expr::Pow(b, e) => Expr::pow(
            replace_sys_derivs(b, dep, indep, m0, m1),
            replace_sys_derivs(e, dep, indep, m0, m1),
        ),
        other => other.clone(),
    }
}
