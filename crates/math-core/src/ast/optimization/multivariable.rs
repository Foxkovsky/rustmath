//! Structural views of simultaneous objectives, constraints and variables.

use super::{MultivarOpt, OptKind};
use crate::ast::{
    Expr, RelOp, SymbolId,
    binders::{call_args, real_tuple, tuple_vars},
};
use std::collections::BTreeSet;

/// Parses multivariable or constrained optimization from any supported protocol shape.
pub(crate) fn parse_multivar_opt(expr: &Expr) -> Option<MultivarOpt> {
    if let Expr::Rel(RelOp::Eq, lhs, rhs) = expr
        && let Some(lhs_vars) = tuple_vars(lhs)
        && let Some(mut mv) = parse_multivar_opt(rhs)
        && mv.kind.is_arg()
        && lhs_vars.len() == mv.vars.len()
    {
        mv.vars = lhs_vars;
        return Some(mv);
    }
    if let Expr::System(items) = expr
        && items.len() >= 2
        && let Some((kind, vars, obj)) = items.last().and_then(parse_bare_opt_call)
    {
        let mut mv = MultivarOpt {
            kind,
            vars,
            eqs: Vec::new(),
            ineqs: Vec::new(),
            neqs: Vec::new(),
            obj,
        };
        for item in &items[..items.len() - 1] {
            push_constraint(item, &mut mv)?;
        }
        return Some(mv);
    }
    parse_multivar_opt_call(expr)
}

fn parse_multivar_opt_call(expr: &Expr) -> Option<MultivarOpt> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    let kind = OptKind::from_name(name.as_str())?;
    match args.as_slice() {
        [
            Expr::FuncCall {
                name: sb,
                order: 0,
                args: sb_args,
            },
        ] if sb.as_str() == "set_builder" && sb_args.len() == 2 => {
            build_set_builder_mv(kind, None, &sb_args[0], &sb_args[1])
        }
        [
            dom,
            Expr::FuncCall {
                name: sb,
                order: 0,
                args: sb_args,
            },
        ] if sb.as_str() == "set_builder" && sb_args.len() == 2 => {
            build_set_builder_mv(kind, Some(tuple_vars(dom)?), &sb_args[0], &sb_args[1])
        }
        [dom, obj] => build_dom_mv(kind, dom, obj),
        _ => None,
    }
}

fn build_set_builder_mv(
    kind: OptKind,
    explicit_vars: Option<Vec<SymbolId>>,
    obj: &Expr,
    cond: &Expr,
) -> Option<MultivarOpt> {
    if matches!(obj, Expr::FuncCall { name, .. } if name.as_str() == "set_in") {
        return None;
    }
    let vars = explicit_vars.unwrap_or_else(|| {
        let mut s = obj.free_symbols();
        s.extend(cond.free_symbols());
        s.into_iter().collect()
    });
    let mut mv = MultivarOpt {
        kind,
        vars,
        eqs: Vec::new(),
        ineqs: Vec::new(),
        neqs: Vec::new(),
        obj: obj.clone(),
    };
    push_constraint(cond, &mut mv)?;
    Some(mv)
}

fn build_dom_mv(kind: OptKind, dom: &Expr, obj: &Expr) -> Option<MultivarOpt> {
    let mut vars = BTreeSet::new();
    let mut mv = MultivarOpt {
        kind,
        vars: Vec::new(),
        eqs: Vec::new(),
        ineqs: Vec::new(),
        neqs: Vec::new(),
        obj: obj.clone(),
    };
    if let Some(tuple_vars) = tuple_vars(dom) {
        mv.vars = tuple_vars;
        return Some(mv);
    }
    match dom {
        Expr::System(items) => {
            for item in items {
                if !collect_membership_vars(item, &mut vars) {
                    push_constraint(item, &mut mv)?;
                }
            }
        }
        Expr::Rel(RelOp::Eq, _, _) => push_constraint(dom, &mut mv)?,
        _ => return None,
    }
    if vars.is_empty() {
        vars.extend(obj.free_symbols());
        for c in mv.eqs.iter().chain(&mv.ineqs).chain(&mv.neqs) {
            vars.extend(c.free_symbols());
        }
    }
    mv.vars = vars.into_iter().collect();
    (!mv.vars.is_empty()).then_some(mv)
}

fn parse_bare_opt_call(expr: &Expr) -> Option<(OptKind, Vec<SymbolId>, Expr)> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    let kind = OptKind::from_name(name.as_str())?;
    let [dom, obj] = args.as_slice() else {
        return None;
    };
    let vars = match dom {
        Expr::Symbol(s) => vec![s.clone()],
        other => tuple_vars(other)?,
    };
    Some((kind, vars, obj.clone()))
}

fn collect_membership_vars(item: &Expr, vars: &mut BTreeSet<SymbolId>) -> bool {
    if let Some([Expr::Symbol(x), set]) = call_args(item, "set_in", 2)
        && call_args(set, "set_R", 1) == Some(&[Expr::int(0)][..])
    {
        vars.insert(x.clone());
        return true;
    }
    if call_args(item, "set_in", 2).is_some()
        && let Some(xs) = real_tuple(item)
    {
        vars.extend(xs);
        return true;
    }
    false
}

fn push_constraint(item: &Expr, mv: &mut MultivarOpt) -> Option<()> {
    match item {
        Expr::System(rows) => rows.iter().try_for_each(|r| push_constraint(r, mv)),
        Expr::Rel(RelOp::Eq, _, _) => {
            mv.eqs.push(item.clone());
            Some(())
        }
        Expr::Rel(RelOp::Neq, _, _) => {
            mv.neqs.push(item.clone());
            Some(())
        }
        Expr::Rel(RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge, _, _) => {
            mv.ineqs.push(item.clone());
            Some(())
        }
        _ => None,
    }
}
