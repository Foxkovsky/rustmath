//! Assemble a real parameter set from independently evaluated point and open cells.

use crate::ast::{
    Answer, BaseSet, Bound, Completeness, Condition, Confidence, Domain, Endpoint, Expr, Guard,
    Interval, MethodId, Obligation, RelOp, Report, Root, RuleId, Solution, Step, SymbolId,
};
use crate::canon::canon;
use crate::canon::interval::real_set::{self, RealSet};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::verify::verify;

pub(super) fn assemble_intervals(
    cuts: &[QuadSurd],
    open: &[bool],
    points: &[bool],
) -> Option<Vec<Interval>> {
    RealSet::from_cells(cuts, points, open)?
        .ivs
        .into_iter()
        .map(|iv| Interval::new(bound(iv.lo), bound(iv.hi)).ok())
        .collect()
}

fn bound(value: real_set::Bound<QuadSurd>) -> Bound {
    match value {
        real_set::Bound::NegInf => Bound::neg_inf(),
        real_set::Bound::PosInf => Bound::pos_inf(),
        real_set::Bound::Finite { val, incl } => {
            let expr = val.to_expr();
            let expr = canon(&expr).unwrap_or(expr);
            if incl {
                Bound::closed(expr)
            } else {
                Bound::open(expr)
            }
        }
    }
}

pub(super) fn finish(
    input: &Expr,
    param: &SymbolId,
    intervals: Vec<Interval>,
    rule: &'static str,
) -> Option<(Solution, Report)> {
    let (answer, obligation) = answer(param, intervals);
    let step = Step::conclusion(
        RuleId::new(rule),
        input.clone(),
        input.clone(),
        obligation,
        Confidence::Proved,
        Vec::new(),
    );
    let solution = Solution {
        problem: input.clone(),
        method: MethodId::InequalityParametric,
        target_vars: input
            .free_symbols()
            .get(param)
            .cloned()
            .into_iter()
            .collect(),
        steps: vec![step],
        answer,
        alternatives: Vec::new(),
        domain: Domain::real(),
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&solution);
    report.passed().then_some((solution, report))
}

fn answer(param: &SymbolId, intervals: Vec<Interval>) -> (Answer, Obligation) {
    if intervals.is_empty() {
        return (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
        );
    }
    if let Some(roots) = intervals.iter().map(point_root).collect::<Option<Vec<_>>>() {
        return (
            Answer::RootSet {
                roots,
                completeness: Completeness::Complete,
            },
            Obligation::DomainFilter {
                discarded: Vec::new(),
            },
        );
    }
    (
        Answer::IntervalSet {
            var: param.clone(),
            intervals,
        },
        Obligation::IntervalSignProof,
    )
}

fn point_root(iv: &Interval) -> Option<Root> {
    let Endpoint::Finite(expr) = iv.lower().endpoint() else {
        return None;
    };
    (iv.lower().is_inclusive() && iv.lower() == iv.upper()).then(|| Root {
        expr: expr.clone(),
        multiplicity: 1,
    })
}

/// Count real roots independently of the extractor and check each value
/// before treating it as an exact cut of the parameter axis.
pub(super) fn certified_roots(poly: &crate::poly::unipoly::UniPoly) -> Option<Vec<QuadSurd>> {
    if poly.degree().is_none_or(|d| d == 0) {
        return Some(vec![]);
    }
    let expected = crate::poly::sturm::real_root_count(poly).ok()?;
    if expected == 0 {
        return Some(vec![]);
    }
    let roots = super::ineq_extra::roots_of(poly).ok()?;
    let sorted = super::ineq_extra::sorted_roots(roots).ok()?;
    (sorted.len() == expected
        && sorted
            .iter()
            .all(|v| poly.eval_surd(v).is_ok_and(|q| q.is_zero())))
    .then_some(sorted)
}

/// A monic guard keeps the variable separate from the endpoint. In
/// particular a rational equality can be substituted into the branch.
pub(super) fn linear_guard(param: &SymbolId, op: RelOp, r: &Rat) -> Guard {
    let v = Expr::Symbol(param.clone());
    Guard::new(
        op,
        if r.is_zero() {
            v
        } else {
            Expr::add(vec![v, super::poly_extract::rat_expr(&r.neg_val())])
        },
    )
}

fn guard_at(param: &SymbolId, op: RelOp, r: &QuadSurd) -> Option<Guard> {
    if r.b().is_zero() {
        return Some(linear_guard(param, op, r.a()));
    }
    let minus = QuadSurd::from_rat(&Rat::zero()).checked_sub(r).ok()?;
    Some(Guard::new(
        op,
        Expr::add(vec![Expr::Symbol(param.clone()), minus.to_expr()]),
    ))
}

/// Even cells are open intervals, odd cells are their separating points.
/// A run touching a cut includes it exactly when the point belongs to the run.
fn range_condition(
    param: &SymbolId,
    cuts: &[QuadSurd],
    start: usize,
    end: usize,
) -> Option<Condition> {
    let closed = |k: usize| !k.is_multiple_of(2);
    if start == end && closed(start) {
        return Some(Condition::from_guards([guard_at(
            param,
            RelOp::Eq,
            cuts.get(start / 2)?,
        )?]));
    }
    let mut guards = vec![];
    if let Some(i) = start.checked_sub(1) {
        guards.push(guard_at(
            param,
            if closed(start) { RelOp::Ge } else { RelOp::Gt },
            cuts.get(i / 2)?,
        )?);
    }
    if let Some(r) = cuts.get(end / 2) {
        guards.push(guard_at(
            param,
            if closed(end) { RelOp::Le } else { RelOp::Lt },
            r,
        )?);
    }
    Some(Condition::from_guards(guards))
}

/// Merge equal adjacent answers only through a point with the same answer.
/// The caller evaluates all cuts independently before asking for a merge.
pub(super) fn coalesce<T: Eq>(
    param: &SymbolId,
    cuts: &[QuadSurd],
    cells: Vec<T>,
) -> Option<Vec<(Condition, T)>> {
    if cells.len() != cuts.len() * 2 + 1 {
        return None;
    }
    let mut branches = vec![];
    let mut iter = cells.into_iter().enumerate().peekable();
    while let Some((start, item)) = iter.next() {
        let mut end = start;
        while let Some((i, _)) = iter.next_if(|(_, it)| *it == item) {
            end = i;
        }
        branches.push((range_condition(param, cuts, start, end)?, item));
    }
    Some(branches)
}

/// Test open cells and all their boundary points, even when two adjacent
/// open intervals have the same answer (there can be a hole at the cut).
pub(super) fn classify<T: Eq>(
    param: &SymbolId,
    cuts: &[QuadSurd],
    mut at: impl FnMut(&QuadSurd, bool) -> Option<T>,
) -> Option<Vec<(Condition, T)>> {
    let mut cells = Vec::with_capacity(cuts.len() * 2 + 1);
    let open = crate::canon::interval::samples::open_cells(cuts)?;
    for (i, sample) in open.iter().enumerate() {
        cells.push(at(sample, false)?);
        if let Some(point) = cuts.get(i) {
            cells.push(at(point, true)?);
        }
    }
    coalesce(param, cuts, cells)
}
