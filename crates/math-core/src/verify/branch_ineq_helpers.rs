//! Sign-chart cell and interval-structure helpers for symbolic inequalities.

use std::collections::BTreeMap;

use crate::ast::{Bound, Domain, Endpoint, Interval, RelOp};
use crate::poly::multivar::MultiPoly;

use super::sym_surd::{
    self, Sign, SymQuadSurd, coeff, discriminant, holds, negate, param_sign, residual_at,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Side {
    Below,
    Above,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Expected {
    Empty,
    All,
    Point,
    Ray { side: Side, inclusive: bool },
    TwoRays { inclusive: bool },
    ThreeOpen,
    Segment { inclusive: bool },
}

pub(super) fn expected_cells(
    op: RelOp,
    coeffs: &BTreeMap<u32, MultiPoly>,
    domain: &Domain,
) -> Option<Expected> {
    if op == RelOp::Eq {
        return None;
    }
    match *coeffs.keys().next_back().unwrap_or(&0) {
        0 => Some(if holds(op, param_sign(domain, &coeff(coeffs, 0))?) {
            Expected::All
        } else {
            Expected::Empty
        }),
        1 => linear_expected(op, param_sign(domain, &coeff(coeffs, 1))?),
        2 => quadratic_expected(op, coeffs, domain),
        _ => None,
    }
}

fn linear_expected(op: RelOp, sign: Sign) -> Option<Expected> {
    if !matches!(sign, Sign::Positive | Sign::Negative) {
        return None;
    }
    let below = holds(op, negate(sign));
    let above = holds(op, sign);
    let root = holds(op, Sign::Zero);
    Some(match (below, above, root) {
        (true, true, true) => Expected::All,
        (true, true, false) => two_rays(false),
        (true, false, true) => ray(Side::Below, true),
        (true, false, false) => ray(Side::Below, false),
        (false, true, true) => ray(Side::Above, true),
        (false, true, false) => ray(Side::Above, false),
        _ => Expected::Empty,
    })
}

fn ray(side: Side, inclusive: bool) -> Expected {
    Expected::Ray { side, inclusive }
}

fn two_rays(inclusive: bool) -> Expected {
    Expected::TwoRays { inclusive }
}

fn segment(inclusive: bool) -> Expected {
    Expected::Segment { inclusive }
}

pub(super) fn quadratic_expected(
    op: RelOp,
    coeffs: &BTreeMap<u32, MultiPoly>,
    domain: &Domain,
) -> Option<Expected> {
    let a = coeff(coeffs, 2);
    let sign = param_sign(domain, &a)?;
    if !matches!(sign, Sign::Positive | Sign::Negative) {
        return None;
    }
    let disc = discriminant(&a, &coeff(coeffs, 1), &coeff(coeffs, 0)).ok()?;
    Some(match param_sign(domain, &disc)? {
        Sign::Negative => {
            if holds(op, sign) {
                Expected::All
            } else {
                Expected::Empty
            }
        }
        Sign::Zero => match (holds(op, sign), holds(op, Sign::Zero)) {
            (true, true) => Expected::All,
            (true, false) => two_rays(false),
            (false, true) => Expected::Point,
            (false, false) => Expected::Empty,
        },
        Sign::Positive => {
            let outer = holds(op, sign);
            let inner = holds(op, negate(sign));
            let at_root = holds(op, Sign::Zero);
            match (outer, inner, at_root) {
                (true, true, true) => Expected::All,
                (true, true, false) => Expected::ThreeOpen,
                (true, false, true) => two_rays(true),
                (true, false, false) => two_rays(false),
                (false, true, true) => segment(true),
                (false, true, false) => segment(false),
                (false, false, _) => Expected::Empty,
            }
        }
        _ => return None,
    })
}

pub(super) fn real_roots(coeffs: &BTreeMap<u32, MultiPoly>, domain: &Domain) -> Option<usize> {
    match *coeffs.keys().next_back().unwrap_or(&0) {
        0 => Some(0),
        1 => Some(1),
        2 => match param_sign(
            domain,
            &discriminant(&coeff(coeffs, 2), &coeff(coeffs, 1), &coeff(coeffs, 0)).ok()?,
        )? {
            Sign::Negative => Some(0),
            Sign::Zero => Some(1),
            Sign::Positive => Some(2),
            _ => None,
        },
        _ => None,
    }
}

#[derive(Clone, Debug)]
pub(super) struct ParsedInterval {
    pub(super) lower: Option<SymQuadSurd>,
    pub(super) upper: Option<SymQuadSurd>,
    pub(super) lower_incl: bool,
    pub(super) upper_incl: bool,
}

pub(super) fn parse_intervals(intervals: &[Interval]) -> Option<Vec<ParsedInterval>> {
    intervals
        .iter()
        .map(|interval| {
            Some(ParsedInterval {
                lower: parse_bound(interval.lower())?,
                upper: parse_bound(interval.upper())?,
                lower_incl: interval.lower().is_inclusive(),
                upper_incl: interval.upper().is_inclusive(),
            })
        })
        .collect()
}

fn parse_bound(bound: &Bound) -> Option<Option<SymQuadSurd>> {
    match bound.endpoint() {
        Endpoint::NegInf | Endpoint::PosInf => Some(None),
        Endpoint::Finite(expr) => Some(Some(sym_surd::sym_expr(expr)?)),
    }
}

pub(super) fn check_endpoints(
    parsed: &[ParsedInterval],
    coeffs: &BTreeMap<u32, MultiPoly>,
    zeros: &[MultiPoly],
    roots: usize,
) -> Option<()> {
    let mut finite = Vec::new();
    for interval in parsed {
        for value in [&interval.lower, &interval.upper].into_iter().flatten() {
            let residual = residual_at(coeffs, value).ok()?;
            if !residual.is_zero_mod(zeros).unwrap_or(false) {
                return None;
            }
            finite.push(value.clone());
        }
    }
    if roots > 0 && distinct(&finite) != roots {
        return None;
    }
    Some(())
}

fn distinct(values: &[SymQuadSurd]) -> usize {
    let mut unique: Vec<&SymQuadSurd> = Vec::new();
    for value in values {
        if !unique.contains(&value) {
            unique.push(value);
        }
    }
    unique.len()
}

pub(super) fn structure_ok(
    parsed: &[ParsedInterval],
    expected: &Expected,
    roots: Option<usize>,
    domain: &Domain,
) -> bool {
    match expected {
        Expected::All => {
            parsed.len() == 1 && parsed[0].lower.is_none() && parsed[0].upper.is_none()
        }
        Expected::Point => parsed.len() == 1 && point_ok(&parsed[0]),
        Expected::Ray { side, inclusive } => {
            parsed.len() == 1 && ray_ok(&parsed[0], *side, *inclusive)
        }
        Expected::TwoRays { inclusive } => {
            parsed.len() == 2 && two_rays_ok(parsed, *inclusive, roots, domain)
        }
        Expected::ThreeOpen => parsed.len() == 3 && three_open_ok(parsed, domain),
        Expected::Segment { inclusive } => {
            parsed.len() == 1 && segment_ok(&parsed[0], *inclusive, domain)
        }
        Expected::Empty => false,
    }
}

fn point_ok(interval: &ParsedInterval) -> bool {
    interval.lower.is_some()
        && interval.upper.is_some()
        && interval.lower_incl
        && interval.upper_incl
        && interval.lower == interval.upper
}

fn segment_ok(interval: &ParsedInterval, inclusive: bool, domain: &Domain) -> bool {
    let (Some(lo), Some(hi)) = (&interval.lower, &interval.upper) else {
        return false;
    };
    interval.lower_incl == inclusive && interval.upper_incl == inclusive && sym_lt(lo, hi, domain)
}

fn two_rays_ok(
    parsed: &[ParsedInterval],
    inclusive: bool,
    roots: Option<usize>,
    domain: &Domain,
) -> bool {
    let (below, above) = if ray_ok(&parsed[0], Side::Below, inclusive)
        && ray_ok(&parsed[1], Side::Above, inclusive)
    {
        (&parsed[0], &parsed[1])
    } else if ray_ok(&parsed[0], Side::Above, inclusive)
        && ray_ok(&parsed[1], Side::Below, inclusive)
    {
        (&parsed[1], &parsed[0])
    } else {
        return false;
    };
    let (Some(lo), Some(hi)) = (&below.upper, &above.lower) else {
        return false;
    };
    match roots {
        Some(1) => {
            lo == hi
                || hi.checked_sub(lo).is_ok_and(|d| {
                    d.is_zero_mod(&sym_surd::zero_constraints(domain))
                        .unwrap_or(false)
                })
        }
        Some(2) => sym_lt(lo, hi, domain),
        _ => false,
    }
}

fn three_open_ok(parsed: &[ParsedInterval], domain: &Domain) -> bool {
    let (first, middle, last) = (&parsed[0], &parsed[1], &parsed[2]);
    let (Some(lo), Some(hi)) = (&middle.lower, &middle.upper) else {
        return false;
    };
    first.lower.is_none()
        && first.upper.is_some()
        && !first.upper_incl
        && !middle.lower_incl
        && !middle.upper_incl
        && last.lower.is_some()
        && last.upper.is_none()
        && !last.lower_incl
        && first.upper == middle.lower
        && middle.upper == last.lower
        && sym_lt(lo, hi, domain)
}

fn sym_lt(lo: &SymQuadSurd, hi: &SymQuadSurd, domain: &Domain) -> bool {
    let Ok(diff) = hi.checked_sub(lo) else {
        return false;
    };
    if diff.b().is_zero() {
        return poly_ratio_pos(diff.a(), diff.den(), domain);
    }
    let Some(rad) = diff.radicand() else {
        return false;
    };
    if param_sign(domain, rad) != Some(Sign::Positive) {
        return false;
    }
    if diff.a().is_zero() {
        return poly_ratio_pos(diff.b(), diff.den(), domain);
    }
    let Some(den_sign @ (Sign::Positive | Sign::Negative)) = param_sign(domain, diff.den()) else {
        return false;
    };
    let Some(num_sign) = surd_num_sign(diff.a(), diff.b(), rad, domain) else {
        return false;
    };
    num_sign == den_sign
}

fn poly_ratio_pos(num: &MultiPoly, den: &MultiPoly, domain: &Domain) -> bool {
    if let Ok(Some(q)) = num.exact_div_by(den)
        && sym_surd::nonzero(domain, den)
    {
        return param_sign(domain, &q) == Some(Sign::Positive);
    }
    if let Ok(Some(q)) = den.exact_div_by(num)
        && sym_surd::nonzero(domain, num)
    {
        return param_sign(domain, &q) == Some(Sign::Positive);
    }
    matches!(
        (param_sign(domain, num), param_sign(domain, den)),
        (Some(Sign::Positive), Some(Sign::Positive)) | (Some(Sign::Negative), Some(Sign::Negative))
    )
}

fn surd_num_sign(a: &MultiPoly, b: &MultiPoly, rad: &MultiPoly, domain: &Domain) -> Option<Sign> {
    let (sa, sb) = (param_sign(domain, a)?, param_sign(domain, b)?);
    match (sa, sb) {
        (Sign::Positive, Sign::Positive) => Some(Sign::Positive),
        (Sign::Negative, Sign::Negative) => Some(Sign::Negative),
        (Sign::Positive, Sign::Negative) | (Sign::Negative, Sign::Positive) => {
            let delta = a
                .checked_mul(a)
                .ok()?
                .checked_sub(&b.checked_mul(b).ok()?.checked_mul(rad).ok()?)
                .ok()?;
            match param_sign(domain, &delta)? {
                Sign::Positive => Some(sa),
                Sign::Negative => Some(sb),
                _ => None,
            }
        }
        _ => None,
    }
}

fn ray_ok(interval: &ParsedInterval, side: Side, inclusive: bool) -> bool {
    match side {
        Side::Below => {
            interval.lower.is_none() && interval.upper.is_some() && interval.upper_incl == inclusive
        }
        Side::Above => {
            interval.lower.is_some() && interval.upper.is_none() && interval.lower_incl == inclusive
        }
    }
}
