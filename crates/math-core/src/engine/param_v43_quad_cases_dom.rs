//! Branch domain specialization and answer substitution helpers for Part B
//! parametric `Answer::Conditional` solutions.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{
    Answer, Bound, Condition, Constraint, Domain, Endpoint, Expr, Interval, Root, SymbolId,
};
use crate::canon::canon;

use super::super::parametric_helpers::substitute_into;

pub(super) use super::super::real_domain::intrinsic_domain;

pub(super) fn build_branch_domain(
    intrinsic: &Domain,
    cond: &Condition,
    bindings: &BTreeMap<SymbolId, Expr>,
) -> Domain {
    let mut dom = intrinsic.clone();
    if !bindings.is_empty() {
        for c in &intrinsic.constraints {
            dom.insert(specialize_constraint(c, bindings));
        }
    }
    for g in cond.guards() {
        dom.insert(g.constraint());
    }
    dom
}

fn specialize_constraint(c: &Constraint, bindings: &BTreeMap<SymbolId, Expr>) -> Constraint {
    let sub = |e: &Expr| substitute_into(e, bindings);
    match c {
        Constraint::NonZero(e) => Constraint::NonZero(sub(e)),
        Constraint::NonNegative(e) => Constraint::NonNegative(sub(e)),
        Constraint::Positive(e) => Constraint::Positive(sub(e)),
        Constraint::Negative(e) => Constraint::Negative(sub(e)),
        Constraint::Zero(e) => Constraint::Zero(sub(e)),
    }
}

pub(super) fn substitute_branch_answer(
    answer: &Answer,
    bindings: &BTreeMap<SymbolId, Expr>,
) -> Option<Answer> {
    if bindings.is_empty() {
        return Some(answer.clone());
    }
    match answer {
        Answer::IntervalSet { var, intervals } => {
            let mut out = Vec::with_capacity(intervals.len());
            for iv in intervals {
                let lo = sub_bound(iv.lower(), bindings)?;
                let hi = sub_bound(iv.upper(), bindings)?;
                out.push(Interval::new(lo, hi).ok()?);
            }
            Some(Answer::IntervalSet {
                var: var.clone(),
                intervals: out,
            })
        }
        Answer::RootSet {
            roots,
            completeness,
        } => {
            let mut out = Vec::with_capacity(roots.len());
            for r in roots {
                let expr = canon(&substitute_into(&r.expr, bindings)).ok()?;
                out.push(Root {
                    expr,
                    multiplicity: r.multiplicity,
                });
            }
            out.sort_by(|a, b| a.expr.cmp(&b.expr));
            Some(Answer::RootSet {
                roots: out,
                completeness: *completeness,
            })
        }
        other => Some(other.clone()),
    }
}

fn sub_bound(b: &Bound, bindings: &BTreeMap<SymbolId, Expr>) -> Option<Bound> {
    match b.endpoint() {
        Endpoint::NegInf => Some(Bound::neg_inf()),
        Endpoint::PosInf => Some(Bound::pos_inf()),
        Endpoint::Finite(e) => {
            let sub = canon(&substitute_into(e, bindings)).ok()?;
            Some(if b.is_inclusive() {
                Bound::closed(sub)
            } else {
                Bound::open(sub)
            })
        }
    }
}
