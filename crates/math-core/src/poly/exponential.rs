//! Exponential sums with rational bases in one geometric progression.
//! A common scale B^x is strictly positive. Its cancellation leaves every
//! zero of the reduced denominator in the original domain calculation.
use super::{
    MAX_POLY_DEGREE, UniPoly as P,
    sym_exp::{BaseAtom, MAX_SMALL_POW, SymExpPoly},
};
use crate::{
    ast::{Expr, SymbolId},
    canon::{eval::exact_nth_root_rat, surd::QuadSurd},
    num::Rat,
};

type Terms = Vec<(Rat, Rat)>;

pub(crate) struct Axis {
    pub base: Rat,
    pub numerator: P,
    pub denominator: P,
}

/// The fraction builder retains every denominator under addition and
/// multiplication. A negative power can turn a pole into a zero, so its
/// argument must itself be a total exponential polynomial.
fn supported(e: &Expr, x: &SymbolId, total: bool) -> bool {
    match e {
        Expr::Int(_) | Expr::Rat(_) => true,
        Expr::Add(xs) | Expr::Mul(xs) => xs.iter().all(|t| supported(t, x, total)),
        Expr::Pow(base, exp) => match exp.as_ref() {
            Expr::Symbol(s) if s == x => QuadSurd::try_from_expr(base)
                .ok()
                .flatten()
                .is_some_and(|q| q.b().is_zero() && q.a().is_positive()),
            Expr::Int(n)
                if !n.is_zero()
                    && n.to_i64()
                        .is_some_and(|v| v.unsigned_abs() <= u64::from(MAX_SMALL_POW)) =>
            {
                (!total || n.is_positive()) && supported(base, x, total || n.is_negative())
            }
            _ => false,
        },
        _ => false,
    }
}

fn weights(p: &SymExpPoly, x: &SymbolId) -> Option<Terms> {
    p.terms
        .iter()
        .map(|(m, c)| {
            let mut r = Rat::one();
            for (atom, exponent) in &m.0 {
                let BaseAtom::Prime(prime) = atom else {
                    return None;
                };
                let degree = P::from_sparse(exponent, x).ok()?;
                if degree.degree() != Some(1)
                    || !degree.coeff(0).is_zero()
                    || !degree.coeff(1).is_integer()
                {
                    return None;
                }
                let power = i32::try_from(degree.coeff(1).numer().to_i64()?).ok()?;
                let a = Rat::from_i64(i64::try_from(*prime).ok()?);
                r = r.checked_mul(&a.checked_pow(power).ok()?).ok()?;
            }
            Some((r, c.clone()))
        })
        .collect()
}

fn parse(e: &Expr, x: &SymbolId) -> Option<(Terms, Terms)> {
    if !supported(e, x, false) {
        return None;
    }
    let (a, b) = SymExpPoly::from_expr_fraction_radicals(e, 0).ok()??;
    if b.is_zero() {
        return None;
    }
    Some((weights(&a, x)?, weights(&b, x)?))
}

fn project(terms: &Terms, powers: &[Rat]) -> Option<P> {
    let mut coeff = vec![Rat::zero(); powers.len()];
    for (r, c) in terms {
        let i = powers.iter().position(|u| u == r)?;
        coeff[i] = coeff[i].checked_add(c).ok()?;
    }
    P::from_coeffs(coeff).ok()
}

fn basis(first: &Rat, r: &Rat, degree: usize) -> Option<Vec<Rat>> {
    let mut powers = vec![first.clone()];
    for _ in 0..degree {
        powers.push(powers.last()?.checked_mul(r).ok()?);
    }
    Some(powers)
}

impl Axis {
    /// For each permitted degree d try r^d=min(B_i)/max(B_i). Check
    /// membership for every term, including common factors with zeros.
    pub fn read(e: &Expr, x: &SymbolId) -> Option<Self> {
        let (a, b) = parse(e, x)?;
        let bases = a.iter().chain(&b).map(|(r, _)| r);
        let (lo, hi) = (bases.clone().min()?, bases.max()?);
        if lo == hi {
            return None;
        }
        let ratio = lo.checked_div(hi).ok()?;
        for degree in 1..=MAX_POLY_DEGREE {
            let Some(r) = exact_nth_root_rat(&ratio, degree as u32).ok()? else {
                continue;
            };
            let powers = basis(hi, &r, degree)?;
            if let (Some(numerator), Some(denominator)) =
                (project(&a, &powers), project(&b, &powers))
            {
                return Some(Self {
                    base: r,
                    numerator,
                    denominator,
                });
            }
        }
        None
    }
}

/// At x=log_r(t), compute the sign of a guard independently of the
/// objective. Its positive scale and its degree may both be different.
pub(crate) fn guard_sign(
    e: &Expr,
    x: &SymbolId,
    r: &Rat,
    t: &QuadSurd,
) -> Option<core::cmp::Ordering> {
    if !r.is_positive() || r.is_one() || !t.sign_real().ok()?.is_gt() {
        return None;
    }
    let (a, b) = parse(e, x)?;
    let value = |terms: &Terms| {
        if terms.is_empty() {
            return Some(QuadSurd::from_rat(&Rat::zero()));
        }
        let bases = terms.iter().map(|(q, _)| q);
        let first = if r > &Rat::one() {
            bases.min()?
        } else {
            bases.max()?
        };
        let powers = basis(first, r, MAX_POLY_DEGREE)?;
        project(terms, &powers)?.eval_surd(t).ok()
    };
    value(&a)?.checked_div(&value(&b)?).ok()?.sign_real().ok()
}
