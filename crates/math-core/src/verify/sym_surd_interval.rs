//! Univariate linear/quadratic interval sign certification over `Q[params]`.
#![forbid(unsafe_code)]

use crate::ast::{BaseSet, Constraint, Domain, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::sym_surd::{Sign, poly_of};

/// Certifies the sign of a 1-parameter linear or quadratic polynomial on the
/// interval implied by `domain` constraints.
pub(super) fn sign_under_domain_ineqs(domain: &Domain, poly: &MultiPoly) -> Option<Sign> {
    if domain.base_set != BaseSet::Real {
        return None;
    }
    let syms = poly.to_expr().free_symbols();
    if syms.len() != 1 {
        return None;
    }
    let sym = syms.into_iter().next()?;
    let (lo, hi) = domain_param_bounds(domain, &sym)?;
    let coeffs = poly.coeffs_in(&sym);
    let deg = *coeffs.keys().next_back()?;
    match deg {
        1 => {
            let a = coeffs.get(&1)?.as_constant()?;
            let b = coeffs
                .get(&0)
                .and_then(MultiPoly::as_constant)
                .cloned()
                .unwrap_or_else(Rat::zero);
            let root = b.neg_val().checked_div(a).ok()?;
            if strictly_above(&lo, &root) {
                return Some(if a.is_positive() {
                    Sign::Positive
                } else {
                    Sign::Negative
                });
            }
            if strictly_below(&hi, &root) {
                return Some(if a.is_positive() {
                    Sign::Negative
                } else {
                    Sign::Positive
                });
            }
            None
        }
        2 => {
            let a = coeffs.get(&2)?.as_constant()?;
            let b = coeffs
                .get(&1)
                .and_then(MultiPoly::as_constant)
                .cloned()
                .unwrap_or_else(Rat::zero);
            let c = coeffs
                .get(&0)
                .and_then(MultiPoly::as_constant)
                .cloned()
                .unwrap_or_else(Rat::zero);
            quad_sign_on_bounds(a, &b, &c, &lo, &hi)
        }
        _ => None,
    }
}

#[derive(Clone)]
enum Bound {
    Unbounded,
    Open(Rat),
    Closed(Rat),
}

fn domain_param_bounds(domain: &Domain, sym: &SymbolId) -> Option<(Bound, Bound)> {
    let (mut lo, mut hi) = (Bound::Unbounded, Bound::Unbounded);
    let mut found = false;
    for c in &domain.constraints {
        if let Some((next_lo, next_hi)) = constraint_bound(c, sym) {
            found = true;
            lo = max_lo(lo, next_lo);
            hi = min_hi(hi, next_hi);
        }
    }
    found.then_some((lo, hi))
}

fn constraint_bound(c: &Constraint, sym: &SymbolId) -> Option<(Bound, Bound)> {
    let (expr, kind) = match c {
        Constraint::Positive(e) => (e, 0_u8),
        Constraint::NonNegative(e) => (e, 1),
        Constraint::Negative(e) => (e, 2),
        Constraint::Zero(e) => (e, 3),
        Constraint::NonZero(_) => return None,
    };
    let p = poly_of(expr)?;
    let syms = p.to_expr().free_symbols();
    if syms.len() != 1 || !syms.contains(sym) {
        return None;
    }
    let map = p.coeffs_in(sym);
    if map.keys().next_back().copied() != Some(1) {
        return None;
    }
    let a = map.get(&1)?.as_constant()?;
    let b = map
        .get(&0)
        .and_then(MultiPoly::as_constant)
        .cloned()
        .unwrap_or_else(Rat::zero);
    let root = b.neg_val().checked_div(a).ok()?;
    let pos = a.is_positive();
    let bounds = match (kind, pos) {
        (3, _) => (Bound::Closed(root.clone()), Bound::Closed(root)),
        (0, true) | (2, false) => (Bound::Open(root), Bound::Unbounded),
        (1, true) => (Bound::Closed(root), Bound::Unbounded),
        (2, true) | (0, false) => (Bound::Unbounded, Bound::Open(root)),
        (1, false) => (Bound::Unbounded, Bound::Closed(root)),
        _ => return None,
    };
    Some(bounds)
}

fn quad_sign_on_bounds(a: &Rat, b: &Rat, c: &Rat, lo: &Bound, hi: &Bound) -> Option<Sign> {
    let eval = |x: &Rat| -> Option<Rat> {
        let ax2 = a.checked_mul(x).ok()?.checked_mul(x).ok()?;
        let bx = b.checked_mul(x).ok()?;
        ax2.checked_add(&bx).ok()?.checked_add(c).ok()
    };
    let vertex = b
        .neg_val()
        .checked_div(&Rat::from_i64(2).checked_mul(a).ok()?)
        .ok()?;
    let at_v = eval(&vertex)?;
    if a.is_positive() {
        if at_v.is_positive() {
            return Some(Sign::Positive);
        }
        if strictly_below(hi, &vertex)
            && let Bound::Open(r) | Bound::Closed(r) = hi
            && !eval(r)?.is_negative()
            && (matches!(hi, Bound::Open(_)) || eval(r)?.is_positive())
        {
            return Some(Sign::Positive);
        }
        if strictly_above(lo, &vertex)
            && let Bound::Open(l) | Bound::Closed(l) = lo
            && !eval(l)?.is_negative()
            && (matches!(lo, Bound::Open(_)) || eval(l)?.is_positive())
        {
            return Some(Sign::Positive);
        }
    } else if a.is_negative() {
        if at_v.is_negative() {
            return Some(Sign::Negative);
        }
        if let (Bound::Open(l), Bound::Open(r)) = (lo, hi)
            && l < r
            && !eval(l)?.is_negative()
            && !eval(r)?.is_negative()
        {
            return Some(Sign::Positive);
        }
    }
    None
}

fn strictly_above(lo: &Bound, root: &Rat) -> bool {
    match lo {
        Bound::Open(l) => l >= root,
        Bound::Closed(l) => l > root,
        Bound::Unbounded => false,
    }
}

fn strictly_below(hi: &Bound, root: &Rat) -> bool {
    match hi {
        Bound::Open(r) => r <= root,
        Bound::Closed(r) => r < root,
        Bound::Unbounded => false,
    }
}

fn max_lo(cur: Bound, next: Bound) -> Bound {
    match (cur, next) {
        (Bound::Unbounded, b) | (b, Bound::Unbounded) => b,
        (Bound::Open(a), Bound::Open(b)) => Bound::Open(a.max(b)),
        (Bound::Closed(a), Bound::Closed(b)) => Bound::Closed(a.max(b)),
        (Bound::Open(a), Bound::Closed(b)) | (Bound::Closed(b), Bound::Open(a)) => {
            if b > a {
                Bound::Closed(b)
            } else {
                Bound::Open(a)
            }
        }
    }
}

fn min_hi(cur: Bound, next: Bound) -> Bound {
    match (cur, next) {
        (Bound::Unbounded, b) | (b, Bound::Unbounded) => b,
        (Bound::Open(a), Bound::Open(b)) => Bound::Open(a.min(b)),
        (Bound::Closed(a), Bound::Closed(b)) => Bound::Closed(a.min(b)),
        (Bound::Open(a), Bound::Closed(b)) | (Bound::Closed(b), Bound::Open(a)) => {
            if b < a {
                Bound::Closed(b)
            } else {
                Bound::Open(a)
            }
        }
    }
}
