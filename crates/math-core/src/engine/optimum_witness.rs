//! Encode the attaining coordinates with the requested component order.

use crate::ast::{Expr, RelOp, SymbolId, optimization::MultivarOpt};
use std::collections::BTreeMap;

/// Formats a multivariable witness assignment map into `System([v = val, ...])`.
pub(super) fn encode_witness_map(env: &BTreeMap<SymbolId, Expr>) -> Expr {
    let rows: Vec<Expr> = env
        .iter()
        .map(|(k, v)| Expr::rel(RelOp::Eq, Expr::Symbol(k.clone()), v.clone()))
        .collect();
    Expr::system(rows)
}

/// Formats a multivariable optimization output `(claimed, step_args)`.
pub(super) fn encode_mv_result(
    mv: &MultivarOpt,
    val: Expr,
    env: &BTreeMap<SymbolId, Expr>,
    extra: Vec<Expr>,
) -> Option<(Expr, Vec<Expr>)> {
    if mv.kind.is_arg() {
        let claimed = if mv.vars.len() == 1 {
            env.get(&mv.vars[0])?.clone()
        } else {
            let mut coords = Vec::with_capacity(mv.vars.len());
            for v in &mv.vars {
                coords.push(env.get(v)?.clone());
            }
            Expr::func_call(SymbolId::new("tuple_expr"), 0, coords)
        };
        let mut args = vec![val];
        args.extend(extra);
        Some((claimed, args))
    } else {
        let mut args = vec![encode_witness_map(env)];
        args.extend(extra);
        Some((val, args))
    }
}
