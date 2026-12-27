//! Part A answer-specialization matching, intrinsic domain collection,
//! and branch obligation/constraint helpers.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Answer, BaseSet, Endpoint, Expr, Interval, Obligation, Root, SymbolId};
use crate::canon::surd::QuadSurd;

use crate::verify::{constant_expr_surd, domain_check_substitute};

use super::ir::{RBound, RadNum, RealIv, RealSet};
use super::num::cmp_rad;

/// True when specializing `open_ans` at `param = r` is well-defined and equals `exact_set`.
pub(super) fn answer_matches_at(
    open_ans: &Answer,
    param: &SymbolId,
    r: &QuadSurd,
    point: &super::split_build::CellOutcome,
) -> bool {
    let exact_set = &point.exact_set;
    if let (Answer::RootSet { roots, .. }, Answer::RootSet { roots: at, .. }) =
        (open_ans, &point.answer)
        && !roots
            .iter()
            .map(|r| r.multiplicity)
            .eq(at.iter().map(|r| r.multiplicity))
    {
        return false;
    }
    let r_expr = r.to_expr();
    match open_ans {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => exact_set.is_empty(),
        Answer::RootSet { roots, .. } => roots_match_at(roots, param, &r_expr, exact_set),
        Answer::IntervalSet { intervals, .. } => {
            intervals_match_at(intervals, param, &r_expr, exact_set)
        }
        _ => false,
    }
}

fn roots_match_at(roots: &[Root], param: &SymbolId, r_expr: &Expr, exact_set: &RealSet) -> bool {
    let mut vals: Vec<QuadSurd> = Vec::with_capacity(roots.len());
    for root in roots {
        let sub = domain_check_substitute(&root.expr, param, r_expr);
        let Some(v) = constant_expr_surd(&sub) else {
            return false;
        };
        if vals
            .iter()
            .any(|prev| prev.cmp_real(&v).ok() == Some(Ordering::Equal))
        {
            return false;
        }
        vals.push(v);
    }
    let raw: Vec<RealIv> = vals
        .into_iter()
        .map(|v| {
            let rn = RadNum::from_surd(v);
            RealIv {
                lo: RBound::Finite {
                    val: rn.clone(),
                    incl: true,
                },
                hi: RBound::Finite {
                    val: rn,
                    incl: true,
                },
            }
        })
        .collect();
    RealSet::from_raw(raw)
        .and_then(|s| s.equals(exact_set))
        .unwrap_or(false)
}

fn intervals_match_at(
    intervals: &[Interval],
    param: &SymbolId,
    r_expr: &Expr,
    exact_set: &RealSet,
) -> bool {
    let mut raw = Vec::with_capacity(intervals.len());
    for iv in intervals {
        let Some(lo) = eval_bound_at(
            iv.lower().endpoint(),
            iv.lower().is_inclusive(),
            param,
            r_expr,
        ) else {
            return false;
        };
        let Some(hi) = eval_bound_at(
            iv.upper().endpoint(),
            iv.upper().is_inclusive(),
            param,
            r_expr,
        ) else {
            return false;
        };
        if let (RBound::Finite { val: a, incl: ai }, RBound::Finite { val: b, incl: bi }) =
            (&lo, &hi)
        {
            match cmp_rad(a, b) {
                Some(Ordering::Less) => {}
                Some(Ordering::Equal) if *ai && *bi => {}
                _ => return false,
            }
        }
        raw.push(RealIv { lo, hi });
    }
    RealSet::from_raw(raw)
        .and_then(|s| s.equals(exact_set))
        .unwrap_or(false)
}

fn eval_bound_at(ep: &Endpoint, incl: bool, param: &SymbolId, r_expr: &Expr) -> Option<RBound> {
    match ep {
        Endpoint::NegInf => Some(RBound::NegInf),
        Endpoint::PosInf => Some(RBound::PosInf),
        Endpoint::Finite(e) => {
            let sub = domain_check_substitute(e, param, r_expr);
            let v = constant_expr_surd(&sub)?;
            Some(RBound::Finite {
                val: RadNum::from_surd(v),
                incl,
            })
        }
    }
}

pub(super) fn branch_obligation(answer: &Answer) -> Obligation {
    match answer {
        Answer::NoSolution { .. } => Obligation::NoSolutionProof,
        Answer::RootSet { .. } => Obligation::RootIsolation { degree: 2 },
        Answer::IntervalSet { .. } => Obligation::IntervalSignProof,
        Answer::Identity(_) => Obligation::IdentityProof,
        _ => Obligation::IntervalSignProof,
    }
}

pub(super) use super::super::real_domain::intrinsic_domain;
