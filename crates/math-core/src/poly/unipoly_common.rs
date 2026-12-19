//! Rational polynomials in a common real root t, retaining the original denominator.
use super::{P, rational, root};
use crate::ast::{Expr, SymbolId};
use crate::num::Rat;

pub(crate) struct Coordinate {
    pub n: u32,
    pub stride: usize,
    pub numerator: P,
    pub denominator: P,
    pub reduced: P,
}

impl Coordinate {
    pub fn atom(&self, x: &SymbolId) -> Expr {
        let t = Expr::root(Expr::int(i64::from(self.n)), Expr::Symbol(x.clone()));
        if self.stride == 1 {
            t
        } else {
            Expr::pow(t, Expr::int(self.stride as i64))
        }
    }
}

fn degrees(e: &Expr, list: &mut Vec<u32>) {
    if let Some((n, _)) = root(e) {
        list.push(n);
    } else {
        let _ = e.any_child(|child| {
            degrees(child, list);
            false
        });
    }
}

fn monomial(k: u32) -> Option<P> {
    if k > 8 {
        return None;
    }
    let mut coeff = vec![Rat::zero(); k as usize];
    coeff.push(Rat::one());
    P::from_coeffs(coeff).ok()
}

fn form(e: &Expr, x: &SymbolId, n: u32) -> Option<(P, P)> {
    if let Some(value) = rational(e) {
        return Some((P::constant(value), P::one()));
    }
    if *e == Expr::Symbol(x.clone()) {
        return Some((monomial(n)?, P::one()));
    }
    if let Some((d, rad)) = root(e) {
        let k = match rad {
            Expr::Symbol(v) if v == x => 1,
            Expr::Pow(base, exp) if **base == Expr::Symbol(x.clone()) => {
                let Expr::Int(k) = exp.as_ref() else {
                    return None;
                };
                u32::try_from(k.to_i64()?)
                    .ok()
                    .filter(|v| (1..=8).contains(v))?
            }
            _ => return None,
        };
        // An even index only forces x >= 0 for an odd power under the radical.
        if d % 2 == 0 && k % 2 == 0 {
            return None;
        }
        return Some((monomial(k * (n / d))?, P::one()));
    }
    if let Expr::Pow(base, exp) = e
        && **exp == Expr::int(-1)
    {
        let (p, q) = form(base, x, n)?;
        return (q == P::one() && !p.is_zero()).then(|| (P::one(), p));
    }
    let (items, sum) = match e {
        Expr::Add(v) => (v, true),
        Expr::Mul(v) => (v, false),
        _ => return None,
    };
    let (mut a, mut b) = (if sum { P::zero() } else { P::one() }, P::one());
    for item in items {
        let (p, q) = form(item, x, n)?;
        a = if sum {
            a.checked_mul(&q)
                .ok()?
                .checked_add(&p.checked_mul(&b).ok()?)
                .ok()?
        } else {
            a.checked_mul(&p).ok()?
        };
        b = b.checked_mul(&q).ok()?;
    }
    Some((a, b))
}

pub(super) fn parse(l: &Expr, r: &Expr, x: &SymbolId) -> Option<Coordinate> {
    let mut indices = vec![];
    degrees(l, &mut indices);
    degrees(r, &mut indices);
    if indices.len() < 2 {
        return None;
    }
    let n = (2..=12).find(|n| indices.iter().all(|d| n % d == 0))?;
    let (a, b) = form(l, x, n)?;
    let (c, d) = form(r, x, n)?;
    let numerator = a
        .checked_mul(&d)
        .ok()?
        .checked_sub(&b.checked_mul(&c).ok()?)
        .ok()?;
    let denominator = b.checked_mul(&d).ok()?;
    let (p, rem) = numerator.checked_div_rem(&denominator).ok()?;
    if !rem.is_zero() {
        return None;
    }
    let degree = p.degree()?;
    let stride = match degree {
        2 | 3 => 1,
        4 | 6 | 8 if n % 2 == 0 && denominator == P::one() => degree / 2,
        _ => return None,
    };
    if (0..degree).any(|i| i % stride != 0 && !p.coeff(i).is_zero()) {
        return None;
    }
    let reduced = P::from_coeffs(p.coeffs().iter().step_by(stride).cloned().collect()).ok()?;
    Some(Coordinate {
        n,
        stride,
        numerator,
        denominator,
        reduced,
    })
}
