//! Value deduplication helpers for `eval_where_v43`.

#![forbid(unsafe_code)]

use crate::ast::Expr;
use crate::verify::trans_const_eq_holds;

/// True when `expr` contains unsupported optimization, set, or sequence operators.
pub(super) fn has_unsupported_inner(expr: &Expr) -> bool {
    if let Expr::FuncCall { name, .. } = expr
        && matches!(
            name.as_str(),
            "opt_min"
                | "opt_max"
                | "opt_argmin"
                | "opt_argmax"
                | "set_in"
                | "set_builder"
                | "seq_at"
                | "mod_equiv"
                | "exists"
                | "prod_def"
                | "floor"
        )
    {
        return true;
    }
    if let Expr::Symbol(s) = expr
        && matches!(s.as_str(), "max" | "min" | "exists" | "mid")
    {
        return true;
    }
    expr.any_child(has_unsupported_inner)
}

pub(crate) fn push_unique_val(vals: &mut Vec<Expr>, val: Expr) {
    if !vals.iter().any(|prev| vals_equal(prev, &val)) {
        vals.push(val);
    }
}

pub(super) fn vals_equal(a: &Expr, b: &Expr) -> bool {
    if a == b {
        return true;
    }
    if let (
        Expr::FuncCall {
            name: n1,
            order: 0,
            args: a1,
        },
        Expr::FuncCall {
            name: n2,
            order: 0,
            args: a2,
        },
    ) = (a, b)
        && n1 == n2
        && n1.as_str() == "tuple_expr"
        && a1.len() == a2.len()
    {
        return a1.iter().zip(a2).all(|(x, y)| vals_equal(x, y));
    }
    trans_const_eq_holds(a, b)
}
