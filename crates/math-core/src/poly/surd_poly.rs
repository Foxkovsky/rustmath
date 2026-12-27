//! Dense polynomials over a quadratic field, in order of increasing degree.
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

fn poly_trim(mut p: Vec<QuadSurd>) -> Vec<QuadSurd> {
    while p.last().is_some_and(QuadSurd::is_zero) {
        p.pop();
    }
    p
}

pub(crate) fn poly_add(a: &[QuadSurd], b: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    let n = a.len().max(b.len());
    let z = QuadSurd::from_rat(&Rat::zero());
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        out.push(
            a.get(i)
                .unwrap_or(&z)
                .checked_add(b.get(i).unwrap_or(&z))
                .ok()?,
        );
    }
    Some(poly_trim(out))
}

pub(crate) fn poly_sub(a: &[QuadSurd], b: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    let n = a.len().max(b.len());
    let z = QuadSurd::from_rat(&Rat::zero());
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        out.push(
            a.get(i)
                .unwrap_or(&z)
                .checked_sub(b.get(i).unwrap_or(&z))
                .ok()?,
        );
    }
    Some(poly_trim(out))
}

pub(crate) fn poly_scale(a: &[QuadSurd], k: &Rat) -> Option<Vec<QuadSurd>> {
    let ks = QuadSurd::from_rat(k);
    let mut out = Vec::with_capacity(a.len());
    for c in a {
        out.push(c.checked_mul(&ks).ok()?);
    }
    Some(poly_trim(out))
}

pub(crate) fn poly_mul(a: &[QuadSurd], b: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    if a.is_empty() || b.is_empty() {
        return Some(Vec::new());
    }
    let deg = (a.len() - 1) + (b.len() - 1);
    if deg > 6 {
        return None;
    }
    let mut out = vec![QuadSurd::from_rat(&Rat::zero()); deg + 1];
    for (i, ca) in a.iter().enumerate() {
        for (j, cb) in b.iter().enumerate() {
            let prod = ca.checked_mul(cb).ok()?;
            out[i + j] = out[i + j].checked_add(&prod).ok()?;
        }
    }
    Some(poly_trim(out))
}

/// Coefficients in descending order for a polynomial of degree at most two.
/// Visit every factor before multiplication. A zero factor does not make
/// an undefined input (pole or indeterminate zeroth power) continuous.
pub(crate) fn quadratic(
    expr: &crate::ast::Expr,
    x: &crate::ast::SymbolId,
) -> Option<[QuadSurd; 3]> {
    use crate::ast::{Expr, SymbolId};
    fn expand(e: &Expr, x: &SymbolId) -> Option<Vec<QuadSurd>> {
        let one = || QuadSurd::from_rat(&Rat::one());
        if e.free_symbols().is_empty() {
            return Some(vec![QuadSurd::try_from_expr(e).ok()??]);
        }
        match e {
            Expr::Symbol(t) if t == x => Some(vec![QuadSurd::from_rat(&Rat::zero()), one()]),
            Expr::Add(v) => v
                .iter()
                .try_fold(vec![], |a, b| poly_add(&a, &expand(b, x)?)),
            Expr::Mul(v) => v
                .iter()
                .try_fold(vec![one()], |a, b| poly_mul(&a, &expand(b, x)?)),
            Expr::Pow(b, k) if **k == Expr::int(2) => {
                let p = expand(b, x)?;
                poly_mul(&p, &p)
            }
            Expr::Pow(b, k) if **k == Expr::int(1) => expand(b, x),
            _ => None,
        }
    }
    if expr.depth() > crate::ast::MAX_EXPR_DEPTH || expr.node_count() > crate::ast::MAX_EXPR_NODES {
        return None;
    }
    let mut p = poly_trim(expand(expr, x)?);
    if p.len() > 3 {
        return None;
    }
    p.resize(3, QuadSurd::from_rat(&Rat::zero()));
    p.reverse();
    p.try_into().ok()
}
