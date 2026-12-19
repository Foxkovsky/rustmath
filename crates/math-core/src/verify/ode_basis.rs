//! For a constant-coefficient equation Abel's identity propagates W(0) ≠ 0.
use super::super::{
    m4_support,
    ode_step_support::{add, is_constant_symbol, mul, neg},
};
use super::{Expr, OdeSolution, diff, substitute_expr};

pub(super) fn radical(e: &Expr) -> bool {
    matches!(e, Expr::Func(crate::ast::FuncKind::Sqrt, _)) || e.any_child(radical)
}
pub(super) fn independent(value: &Expr, s: &OdeSolution) -> Option<bool> {
    let [a, b] = s.constants.as_slice() else {
        return None;
    };
    if a == b || !is_constant_symbol(a) || !is_constant_symbol(b) {
        return None;
    }
    let x = &s.independent_var;
    let mode = |c| diff::differentiate(value, c).ok();
    let (u, v) = (mode(a)?, mode(b)?);
    if [&u, &v]
        .iter()
        .any(|e| e.free_symbols().iter().any(|z| z != x))
    {
        return None;
    }
    let d = |e: &Expr| diff::differentiate(e, x).ok();
    let w = add(vec![
        mul(vec![u.clone(), d(&v)?]),
        neg(mul(vec![v, d(&u)?])),
    ]);
    let at = substitute_expr(&w, x, &Expr::int(0));
    Some(!m4_support::sign_of(&at)?.is_eq())
}
