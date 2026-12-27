//! Intrinsic domain collection and branch substitution helpers for `param_v43_trans`.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{
    Answer, Bound, Completeness, Condition, Domain, Endpoint, Expr, Interval, PeriodicFamily,
    PeriodicInterval, Root, SymbolId,
};

use super::util::clean_expr;

pub(super) use super::super::parametric_helpers::substitute_into as apply_bindings;

/// Substitutes point-branch parameter bindings into an `Answer`.
pub(super) fn substitute_answer(
    ans: &Answer,
    bindings: &BTreeMap<SymbolId, Expr>,
) -> Option<Answer> {
    if bindings.is_empty() {
        return Some(ans.clone());
    }
    match ans {
        Answer::RootSet {
            roots,
            completeness,
        } => Some(sub_root_set(roots, *completeness, bindings)),
        Answer::IntervalSet { var, intervals } => sub_interval_set(var, intervals, bindings),
        Answer::PeriodicSet {
            var,
            families,
            completeness,
        } => Some(sub_periodic_set(var, families, *completeness, bindings)),
        Answer::PeriodicIntervalSet { var, intervals } => {
            Some(sub_periodic_ivs(var, intervals, bindings))
        }
        other => Some(other.clone()),
    }
}

fn sub_root_set(
    roots: &[Root],
    completeness: Completeness,
    bindings: &BTreeMap<SymbolId, Expr>,
) -> Answer {
    let mut out: Vec<Root> = roots
        .iter()
        .map(|r| Root {
            expr: clean_expr(apply_bindings(&r.expr, bindings)),
            multiplicity: r.multiplicity,
        })
        .collect();
    out.sort_by(|a, b| a.expr.cmp(&b.expr));
    Answer::RootSet {
        roots: out,
        completeness,
    }
}

fn sub_interval_set(
    var: &SymbolId,
    intervals: &[Interval],
    bindings: &BTreeMap<SymbolId, Expr>,
) -> Option<Answer> {
    let mut out = Vec::with_capacity(intervals.len());
    for iv in intervals {
        let lo = sub_bound(iv.lower(), bindings);
        let hi = sub_bound(iv.upper(), bindings);
        out.push(Interval::new(lo, hi).ok()?);
    }
    Some(Answer::IntervalSet {
        var: var.clone(),
        intervals: out,
    })
}

fn sub_periodic_set(
    var: &SymbolId,
    families: &[PeriodicFamily],
    completeness: Completeness,
    bindings: &BTreeMap<SymbolId, Expr>,
) -> Answer {
    Answer::PeriodicSet {
        var: var.clone(),
        families: families
            .iter()
            .map(|f| PeriodicFamily {
                base: clean_expr(apply_bindings(&f.base, bindings)),
                period: clean_expr(apply_bindings(&f.period, bindings)),
                param: f.param.clone(),
            })
            .collect(),
        completeness,
    }
}

fn sub_periodic_ivs(
    var: &SymbolId,
    intervals: &[PeriodicInterval],
    bindings: &BTreeMap<SymbolId, Expr>,
) -> Answer {
    Answer::PeriodicIntervalSet {
        var: var.clone(),
        intervals: intervals
            .iter()
            .map(|iv| PeriodicInterval {
                lower: clean_expr(apply_bindings(&iv.lower, bindings)),
                upper: clean_expr(apply_bindings(&iv.upper, bindings)),
                lower_closed: iv.lower_closed,
                upper_closed: iv.upper_closed,
                period: clean_expr(apply_bindings(&iv.period, bindings)),
                param: iv.param.clone(),
            })
            .collect(),
    }
}

fn sub_bound(b: &Bound, bindings: &BTreeMap<SymbolId, Expr>) -> Bound {
    match b.endpoint() {
        Endpoint::NegInf => Bound::neg_inf(),
        Endpoint::PosInf => Bound::pos_inf(),
        Endpoint::Finite(e) => {
            let sub = clean_expr(apply_bindings(e, bindings));
            if b.is_inclusive() {
                Bound::closed(sub)
            } else {
                Bound::open(sub)
            }
        }
    }
}

/// Builds a branch domain from the problem's intrinsic domain and the branch's guard constraints.
pub(super) fn build_branch_domain(intrinsic: &Domain, cond: &Condition) -> Domain {
    let mut dom = intrinsic.clone();
    for g in cond.guards() {
        dom.insert(g.constraint());
    }
    dom
}

pub(super) use super::super::real_domain::intrinsic_domain;
