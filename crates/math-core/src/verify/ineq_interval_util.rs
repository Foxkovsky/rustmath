//! Shared interval-assembly, interval-matching, and polynomial-power helpers
//! for legacy inequality verifiers.

#![forbid(unsafe_code)]

use crate::ast::{Bound, Endpoint, Interval};
use crate::canon::surd::QuadSurd;
use crate::poly::unipoly::UniPoly;

use super::eval;

pub(super) fn assemble_intervals(
    critical: &[QuadSurd],
    cell_ok: &[bool],
    root_ok: &[bool],
) -> Option<Vec<Interval>> {
    let mut out = Vec::new();
    let mut open_start: Option<Bound> = None;
    for idx in 0..cell_ok.len() {
        if cell_ok[idx] && open_start.is_none() {
            open_start = Some(if idx == 0 {
                Bound::neg_inf()
            } else {
                let expr = critical[idx - 1].to_expr();
                if root_ok[idx - 1] {
                    Bound::closed(expr)
                } else {
                    Bound::open(expr)
                }
            });
        }
        if idx < critical.len() {
            let expr = critical[idx].to_expr();
            match (open_start.take(), cell_ok[idx + 1], root_ok[idx]) {
                (Some(start), true, true) => open_start = Some(start),
                (Some(start), true, false) => {
                    out.push(Interval::new(start, Bound::open(expr.clone())).ok()?);
                    open_start = Some(Bound::open(expr));
                }
                (Some(start), false, true) => {
                    out.push(Interval::new(start, Bound::closed(expr)).ok()?);
                }
                (Some(start), false, false) => {
                    out.push(Interval::new(start, Bound::open(expr)).ok()?);
                }
                (None, false, true) => {
                    out.push(Interval::new(Bound::closed(expr.clone()), Bound::closed(expr)).ok()?);
                }
                (None, true, true) => open_start = Some(Bound::closed(expr)),
                (None, true, false) => open_start = Some(Bound::open(expr)),
                (None, false, false) => {}
            }
        } else if let Some(start) = open_start.take() {
            out.push(Interval::new(start, Bound::pos_inf()).ok()?);
        }
    }
    Some(out)
}

pub(super) fn intervals_match(expected: &Interval, got: &Interval) -> bool {
    bound_match(expected.lower(), got.lower()) && bound_match(expected.upper(), got.upper())
}

fn bound_match(expected: &Bound, got: &Bound) -> bool {
    if expected.is_inclusive() != got.is_inclusive() {
        return false;
    }
    match (expected.endpoint(), got.endpoint()) {
        (Endpoint::NegInf, Endpoint::NegInf) | (Endpoint::PosInf, Endpoint::PosInf) => true,
        (Endpoint::Finite(a), Endpoint::Finite(b)) => eval::eval_diff_is_zero(a, b),
        _ => false,
    }
}

pub(super) fn poly_pow(base: &UniPoly, exp: u32) -> Option<UniPoly> {
    let mut acc = UniPoly::one();
    for _ in 0..exp {
        acc = acc.checked_mul(base).ok()?;
    }
    Some(acc)
}
