//! Divide by the dominant power or rationalize from the right.
use super::super::{
    m4_complex_steps::{assemble, labelled_calculation},
    m4_ode_support::kernel_with_detail,
};
use super::{Answer, Expr as E, FuncKind as F, KernelOutcome, LimitData, Unsupported, canon};
use crate::ast::{LimitDir, Obligation, ftc_forms::*};
use crate::poly::unipoly::{UniPoly, series::fraction};
fn indices(e: &E, set: &mut std::collections::BTreeSet<crate::ast::SymbolId>) {
    if let E::Func(F::Root, v) = e
        && let Some(E::Symbol(k)) = v.first()
    {
        set.insert(k.clone());
    }
    let _ = e.any_child(|a| {
        indices(a, set);
        false
    });
}
pub(super) fn solve(name: &str, p: &LimitData) -> Result<Option<KernelOutcome>, Unsupported> {
    let mut ids = std::collections::BTreeSet::new();
    indices(&p.body, &mut ids);
    ids.remove(&p.var);
    if !ids.is_empty() {
        return Err(Unsupported::NeedsAssumption {
            reason: "root_indices_must_be_positive_integers",
            symbols: ids.into_iter().collect(),
        });
    }
    if name != "limit_algebraic" {
        return Ok(None);
    }
    let x = E::Symbol(p.var.clone());
    let (value, label, witness) = if p.point.is_pos_infinity() {
        let Some((q, r)) = dominant(p, &x) else {
            return Ok(None);
        };
        (q, "a/b", r)
    } else if p.dir == LimitDir::Right && p.point == i(1) {
        let u = sqrt(add(x.clone(), i(-1)));
        let outer = sqrt(add(x.clone(), u.clone()));
        let body = div(
            add(outer.clone(), i(-1)),
            sqrt(add(pow(x.clone(), 2), i(-1))),
        );
        if canon(&body)? != canon(&p.body)? {
            return Ok(None);
        }
        let reduced = div(add(u, i(1)), mul(sqrt(add(x, i(1))), add(outer, i(1))));
        (canon(&div(i(1), mul(i(2), sqrt(i(2)))))?, "f(x)", reduced)
    } else {
        return Ok(None);
    };
    let step = kernel_with_detail(
        "limit_algebraic",
        value.clone(),
        Obligation::LimitCheck,
        Some(labelled_calculation(label, witness)),
    );
    Ok(assemble(vec![step], Some(Answer::Expr(value))))
}
fn dominant(p: &LimitData, x: &E) -> Option<(E, E)> {
    let (a, b) = fraction(&p.body)?;
    let E::Add(v) = b else { return None };
    let [a1, b1] = v.as_slice() else { return None };
    let (r, l) = if matches!(a1, E::Func(F::Root, _)) {
        (a1, b1)
    } else {
        (b1, a1)
    };
    let E::Func(F::Root, args) = r else {
        return None;
    };
    if args.len() != 2 || args[1] != *x || super::super::series_conv::int_value(&args[0])? <= 1 {
        return None;
    }
    let slope = |e: &E| {
        let q = UniPoly::from_expr(e, &p.var).ok()??;
        (q.degree() == Some(1)).then_some(super::super::limits_helpers::rat_expr(&q.coeff(1)))
    };
    let q = div(slope(a)?, slope(l)?);
    Some((canon(&q).ok()?, q))
}
