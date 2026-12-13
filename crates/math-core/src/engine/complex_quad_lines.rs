//! Verified calculation lines for complex pure and general quadratic equations.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{
    CalcKind, CalcLine, Confidence, Expr, FuncKind, MathConst, SymbolId, Unsupported,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::complex_quad_steps::distinct;
use super::complex_roots::complex_pair;
use super::eval_chain;
use super::m1_quad_steps;
use super::plan;
use super::poly_extract::{num_error, rat_expr};

pub(super) fn pure_sqrt_lines(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
    rhs: &Rat,
) -> Result<Vec<CalcLine>, Unsupported> {
    let x_syms = m1_quad_steps::root_meta_symbols(current, problem, var);
    let sqrt_rhs = Expr::func(FuncKind::Sqrt, vec![rat_expr(rhs)]);
    let mut lines = Vec::new();
    let (pos_root, neg_root) = if rhs.is_negative() {
        let abs_rhs = rhs.neg_val();
        let imag_surd = QuadSurd::from_sqrt_rat(&abs_rhs)?;
        let zero = QuadSurd::from_rat(&Rat::zero());
        let imag_expr = super::complex::complex_expr(&zero, &imag_surd);
        let neg_expr = super::complex::complex_expr(&zero, &super::complex::neg_surd(&imag_surd)?);
        let mut sqrt_chain = vec![sqrt_rhs.clone()];
        if !abs_rhs.is_one() {
            sqrt_chain.push(Expr::mul(vec![
                Expr::func(FuncKind::Sqrt, vec![rat_expr(&abs_rhs)]),
                Expr::constant(MathConst::I),
            ]));
        }
        sqrt_chain.push(imag_expr.clone());
        lines.push(calc_line(None, dedup_chain(sqrt_chain)));
        (imag_expr, neg_expr)
    } else {
        let real_surd = QuadSurd::from_sqrt_rat(rhs)?;
        (
            real_surd.to_expr(),
            super::complex::neg_surd(&real_surd)?.to_expr(),
        )
    };
    let neg_sqrt = Expr::mul(vec![Expr::int(-1), sqrt_rhs.clone()]);
    lines.push(calc_line(
        x_syms.first().cloned().map(Expr::Symbol),
        dedup_chain(vec![sqrt_rhs, pos_root]),
    ));
    lines.push(calc_line(
        x_syms.get(1).cloned().map(Expr::Symbol),
        dedup_chain(vec![neg_sqrt, neg_root]),
    ));
    Ok(lines)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn complex_formula_lines(
    state: &Expr,
    problem: &Expr,
    var: &SymbolId,
    a_sym: &SymbolId,
    b_sym: &SymbolId,
    d_sym: &SymbolId,
    a: &Rat,
    b: &Rat,
    disc: &Rat,
) -> Result<Vec<CalcLine>, Unsupported> {
    let x_syms = m1_quad_steps::root_meta_symbols(state, problem, var);
    let imag_root = QuadSurd::from_sqrt_rat(&disc.neg_val())?;
    let sqrt_d_val = super::complex::complex_expr(&QuadSurd::from_rat(&Rat::zero()), &imag_root);
    let sqrt_d_sym = Expr::func(FuncKind::Sqrt, vec![Expr::Symbol(d_sym.clone())]);
    let sqrt_d_num = Expr::func(FuncKind::Sqrt, vec![rat_expr(disc)]);
    let two_a = a.checked_mul(&Rat::from_i64(2)).map_err(num_error)?;
    let neg_b = b.neg_val();
    let roots = complex_pair(a, b, disc)?;
    let mut lines = vec![calc_line(
        None,
        dedup_chain(vec![sqrt_d_sym, sqrt_d_num.clone(), sqrt_d_val.clone()]),
    )];
    for (idx, (root_expr, _)) in roots.into_iter().enumerate() {
        let sign = if idx == 0 { 1 } else { -1 };
        let sym_formula = signed_formula(a_sym, b_sym, d_sym, sign);
        let subst = Expr::mul(vec![
            Expr::add(vec![
                rat_expr(&neg_b),
                signed_expr(sqrt_d_num.clone(), sign),
            ]),
            Expr::pow(rat_expr(&two_a), Expr::int(-1)),
        ]);
        let mid = Expr::mul(vec![
            Expr::add(vec![
                rat_expr(&neg_b),
                signed_expr(sqrt_d_val.clone(), sign),
            ]),
            Expr::pow(rat_expr(&two_a), Expr::int(-1)),
        ]);
        lines.push(calc_line(
            x_syms.get(idx).cloned().map(Expr::Symbol),
            dedup_chain(vec![sym_formula, subst, mid, root_expr]),
        ));
    }
    Ok(lines)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn real_formula_lines(
    state: &Expr,
    problem: &Expr,
    var: &SymbolId,
    a_sym: &SymbolId,
    b_sym: &SymbolId,
    d_sym: &SymbolId,
    a: &Rat,
    b: &Rat,
    disc: &Rat,
) -> Result<Vec<CalcLine>, Unsupported> {
    let roots = plan::quadratic_roots(a, b, disc)?;
    let x_syms = m1_quad_steps::root_meta_symbols(state, problem, var);
    let bindings = BTreeMap::from([
        (a_sym.clone(), rat_expr(a)),
        (b_sym.clone(), rat_expr(b)),
        (d_sym.clone(), rat_expr(disc)),
    ]);
    let mut lines = Vec::new();
    for (idx, (root, _)) in roots.iter().enumerate() {
        let formula = if roots.len() == 1 {
            Expr::mul(vec![
                Expr::mul(vec![Expr::int(-1), Expr::Symbol(b_sym.clone())]),
                Expr::pow(
                    Expr::mul(vec![Expr::int(2), Expr::Symbol(a_sym.clone())]),
                    Expr::int(-1),
                ),
            ])
        } else {
            signed_formula(a_sym, b_sym, d_sym, if idx == 0 { 1 } else { -1 })
        };
        let chain = eval_chain::subst_eval_chain(&formula, &bindings, &root.to_expr());
        lines.push(calc_line(x_syms.get(idx).cloned().map(Expr::Symbol), chain));
    }
    Ok(lines)
}

pub(super) fn calc_line(lhs: Option<Expr>, chain: Vec<Expr>) -> CalcLine {
    CalcLine {
        kind: CalcKind::ExprChain,
        lhs,
        var: None,
        formula: None,
        chain,
        confidence: Confidence::Proved,
    }
}

fn signed_formula(a_sym: &SymbolId, b_sym: &SymbolId, d_sym: &SymbolId, sign: i64) -> Expr {
    let sqrt = Expr::func(FuncKind::Sqrt, vec![Expr::Symbol(d_sym.clone())]);
    let numerator = Expr::add(vec![
        Expr::mul(vec![Expr::int(-1), Expr::Symbol(b_sym.clone())]),
        signed_expr(sqrt, sign),
    ]);
    Expr::mul(vec![
        numerator,
        Expr::pow(
            Expr::mul(vec![Expr::int(2), Expr::Symbol(a_sym.clone())]),
            Expr::int(-1),
        ),
    ])
}

fn signed_expr(expr: Expr, sign: i64) -> Expr {
    if sign >= 0 {
        expr
    } else {
        Expr::mul(vec![Expr::int(-1), expr])
    }
}

fn dedup_chain(items: Vec<Expr>) -> Vec<Expr> {
    let mut out: Vec<Expr> = Vec::new();
    for item in items {
        if !out.last().is_some_and(|prev| !distinct(prev, &item)) {
            out.push(item);
        }
    }
    out
}
