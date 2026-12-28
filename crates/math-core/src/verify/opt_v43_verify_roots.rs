//! Independent TCB periodic family enumeration and
//! root-set optimization verification for `opt_v43_verify`.

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, Completeness, Expr, FuncKind, PeriodicFamily, RelOp, Root, SubProof, SymbolId,
};

use super::super::trig_v43_interval_verify;
use super::parse::{OptKind, parse_root_set_opt};

/// Verifies root-set extrema (`opt_min(set_builder(x in R, eq))` and `opt_argmin(eq, |x - c|)`).
pub(super) fn verify_root_set_opt(problem: &Expr, sub: &SubProof, claimed: &Expr) -> bool {
    let Some((kind, var, eq, center, filters)) = parse_root_set_opt(problem) else {
        return false;
    };
    if sub.problem != eq || sub.target_vars.as_slice() != core::slice::from_ref(&var) {
        return false;
    }
    let filter_refs: Vec<&Expr> = filters.iter().collect();
    match (&sub.answer, center) {
        (
            Answer::RootSet {
                roots,
                completeness: Completeness::Complete,
            },
            None,
        ) => verify_finite_root_extremum(kind, &var, roots, &filter_refs, claimed),
        (
            Answer::PeriodicSet {
                var: pv,
                families,
                completeness: Completeness::Complete,
            },
            None,
        ) if pv == &var => {
            verify_periodic_smallest_pos(kind, &var, families, &filter_refs, claimed)
        }
        (
            Answer::PeriodicSet {
                var: pv,
                families,
                completeness: Completeness::Complete,
            },
            Some(c),
        ) if pv == &var && kind == OptKind::ArgMin && filters.is_empty() => {
            verify_periodic_closest(families, &c, claimed)
        }
        _ => false,
    }
}

fn verify_finite_root_extremum(
    kind: OptKind,
    var: &SymbolId,
    roots: &[Root],
    filters: &[&Expr],
    claimed: &Expr,
) -> bool {
    let mut best: Option<&Expr> = None;
    for r in roots {
        match trig_v43_interval_verify::all_rels_hold(filters, var, &r.expr) {
            None => return false,
            Some(false) => continue,
            Some(true) => (),
        }
        best = Some(match best {
            None => &r.expr,
            Some(prev) => {
                let Some(ord) = trig_v43_interval_verify::cmp_const_real(&r.expr, prev) else {
                    return false;
                };
                if (kind.is_min() && ord == Ordering::Less)
                    || (!kind.is_min() && ord == Ordering::Greater)
                {
                    &r.expr
                } else {
                    prev
                }
            }
        });
    }
    best.is_some_and(|b| trig_v43_interval_verify::const_eq(b, claimed))
}

fn verify_periodic_smallest_pos(
    kind: OptKind,
    var: &SymbolId,
    families: &[PeriodicFamily],
    filters: &[&Expr],
    claimed: &Expr,
) -> bool {
    if !kind.is_min() || filters.len() != 1 {
        return false;
    }
    let Expr::Rel(RelOp::Gt, l, r) = filters[0] else {
        return false;
    };
    if **l != Expr::Symbol(var.clone()) || **r != Expr::int(0) {
        return false;
    }
    let mut best: Option<Expr> = None;
    for f in families {
        let Some(cand) = smallest_positive_in_family(&f.base, &f.period) else {
            return false;
        };
        best = Some(match best {
            None => cand,
            Some(prev) => {
                let Some(ord) = trig_v43_interval_verify::cmp_const_real(&cand, &prev) else {
                    return false;
                };
                if ord == Ordering::Less { cand } else { prev }
            }
        });
    }
    best.is_some_and(|b| trig_v43_interval_verify::const_eq(&b, claimed))
}

fn smallest_positive_in_family(base: &Expr, per: &Expr) -> Option<Expr> {
    let zero = Expr::int(0);
    let (k, _) = trig_v43_interval_verify::point_shifts(base, per, &zero, false, &zero)?;
    Some(trig_v43_interval_verify::shift_raw(base, per, k))
}

fn verify_periodic_closest(families: &[PeriodicFamily], center: &Expr, claimed: &Expr) -> bool {
    let distance = |p: &Expr| {
        Expr::func(
            FuncKind::Abs,
            vec![Expr::add(vec![
                p.clone(),
                Expr::mul(vec![Expr::int(-1), center.clone()]),
            ])],
        )
    };
    let bound = distance(claimed);
    let mut found = false;
    for f in families {
        let Some((right, left)) =
            trig_v43_interval_verify::point_shifts(&f.base, &f.period, center, true, center)
        else {
            return false;
        };
        for k in left..=right {
            let point = trig_v43_interval_verify::shift_raw(&f.base, &f.period, k);
            match trig_v43_interval_verify::cmp_const_real(&distance(&point), &bound) {
                Some(Ordering::Greater) => (),
                Some(Ordering::Equal) if trig_v43_interval_verify::const_eq(&point, claimed) => {
                    found = true
                }
                _ => return false,
            }
        }
    }
    found
}
