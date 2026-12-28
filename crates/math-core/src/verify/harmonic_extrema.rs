//! Exact extremum coverage for a linear term and a single harmonic.
//! Two distinct phases attaining a sine value inside (-1,1) exhaust one
//! turn. Boundary phases of successive turns have affine objective values.
use crate::{
    ast::{
        BaseSet, Expr,
        optimization::{OptDomain, UnivarOpt},
    },
    canon::surd::{QuadSurd as Q, angles::cos_pi},
    num::{Int, Rat},
    poly::elementary::{Harmonic, progression},
    verify::{
        domain_check_const, exact_eval_trig::pi_multiple, trig_v43_interval_verify::cmp_const_real,
    },
};
use core::cmp::Ordering::*;
use std::collections::BTreeSet;

fn critical_phases(h: &Harmonic) -> Option<Vec<Rat>> {
    if h.amplitude.is_zero() {
        return Some(Vec::new());
    }
    let gain = h.amplitude.checked_mul(&Q::from_rat(&h.rate)).ok()?;
    // A derivative of one weak sign vanishes only at isolated points.
    if h.drift
        .checked_pow(2)
        .ok()?
        .cmp_real(&gain.checked_pow(2).ok()?)
        .ok()?
        != Less
    {
        return Some(Vec::new());
    }
    let mut phases = Vec::new();
    for i in 0..24 {
        let angle = |k| Rat::new(Int::from_i64(k), Int::from_i64(12)).ok();
        if let Some(s) = cos_pi(&angle(6 - i)?)
            && gain.checked_mul(&s).ok()? == h.drift
        {
            phases.push(angle(i)?);
        }
    }
    (phases.len() == 2).then_some(phases)
}

/// Applicability is determined by the original objective and its interval.
/// Once selected, rejection is final even when another route accepts a value.
pub(super) fn check(
    opt: &UnivarOpt,
    val: &Expr,
    witness: &Expr,
    args: Option<&[Expr]>,
) -> Option<bool> {
    let OptDomain::Interval(bounds) = &opt.domain else {
        return None;
    };
    let (Some((lo, true)), Some((hi, true))) = (&bounds.lo, &bounds.hi) else {
        return None;
    };
    let h = Harmonic::read(&opt.obj, &opt.var)?;
    let (a, b) = (pi_multiple(lo)?, pi_multiple(hi)?);
    let mut critical = BTreeSet::from([a.clone(), b.clone()]);
    if a > b {
        return Some(false);
    }
    if a != b {
        if h.amplitude.is_zero() && h.drift.is_zero() && args.is_some() {
            return Some(false);
        }
        let all = h.drift.is_zero() && args.is_some();
        let period = Rat::from_i64(2).checked_div(&h.rate).ok()?;
        for phase in critical_phases(&h)? {
            let base = phase
                .checked_sub(&h.phase)
                .ok()?
                .checked_div(&h.rate)
                .ok()?;
            let Some(turns) = progression(&base, &period, &a, &b, all) else {
                return Some(false);
            };
            critical.extend(turns);
        }
    }
    // A phase outside the exact value table can still use a general proof.
    for t in &critical {
        h.at(t)?;
    }
    let Some(w) = pi_multiple(witness) else {
        return Some(false);
    };
    if w < a
        || w > b
        || !val.free_symbols().is_empty()
        || domain_check_const::reject_unsatisfiable_const(val, BaseSet::Real).is_err()
        || h.at(&w).and_then(|v| cmp_const_real(&v, val)) != Some(Equal)
    {
        return Some(false);
    }
    Some(matches_optima(&h, opt.kind.is_min(), critical, &w, args))
}

fn matches_optima(
    h: &Harmonic,
    minimum: bool,
    critical: BTreeSet<Rat>,
    w: &Rat,
    args: Option<&[Expr]>,
) -> bool {
    let mut optimal = BTreeSet::new();
    for t in critical {
        match h
            .difference(&t, w)
            .and_then(|v| cmp_const_real(&v, &Expr::int(0)))
        {
            Some(Equal) => {
                optimal.insert(t);
            }
            Some(Greater) if minimum => (),
            Some(Less) if !minimum => (),
            _ => return false,
        }
    }
    !optimal.is_empty()
        && args.is_none_or(|pts| {
            pts.len() == optimal.len()
                && pts.iter().map(pi_multiple).collect::<Option<BTreeSet<_>>>() == Some(optimal)
        })
}
