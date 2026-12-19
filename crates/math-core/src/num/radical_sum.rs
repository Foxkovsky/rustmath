//! Sparse products of positive real twelfth roots. Reduce prime exponents modulo 12.
use super::Rat;
use crate::ast::{Expr, FuncKind};
use std::collections::BTreeMap;

pub(crate) const PRIMES: [i64; 6] = [2, 3, 5, 7, 11, 13];
pub(crate) type Key = [u8; PRIMES.len()];
pub(crate) const UNIT: Key = [0; PRIMES.len()];

#[derive(Clone, PartialEq)]
pub(crate) struct Sum(pub BTreeMap<Key, Rat>);

impl Sum {
    pub fn scalar(value: Rat) -> Self {
        if value.is_zero() {
            Self(BTreeMap::new())
        } else {
            Self(BTreeMap::from([(UNIT, value)]))
        }
    }

    pub fn add(mut self, other: Self) -> Option<Self> {
        for (key, value) in other.0 {
            let slot = self.0.entry(key).or_insert_with(Rat::zero);
            *slot = slot.checked_add(&value).ok()?;
            if slot.is_zero() {
                self.0.remove(&key);
            }
        }
        (self.0.len() <= 16).then_some(self)
    }

    pub fn mul(&self, other: &Self) -> Option<Self> {
        let mut out = Self::scalar(Rat::zero());
        for (a, x) in &self.0 {
            for (b, y) in &other.0 {
                let mut key = UNIT;
                let mut value = x.checked_mul(y).ok()?;
                for (i, p) in PRIMES.iter().enumerate() {
                    let exp = a[i] + b[i];
                    key[i] = exp % 12;
                    if exp >= 12 {
                        value = value.checked_mul(&Rat::from_i64(*p)).ok()?;
                    }
                }
                out = out.add(Self(BTreeMap::from([(key, value)])))?;
            }
        }
        Some(out)
    }

    fn root(base: &Expr, degree: i64) -> Option<Self> {
        let Expr::Int(n) = base else { return None };
        let mut value = n.to_i64()?;
        if value <= 0 || !matches!(degree, 2 | 3 | 4 | 6 | 12) {
            return None;
        }
        let mut key = UNIT;
        let mut coeff = Rat::one();
        for (i, p) in PRIMES.iter().enumerate() {
            while value % p == 0 {
                value /= p;
                key[i] += u8::try_from(12 / degree).ok()?;
                if key[i] == 12 {
                    key[i] = 0;
                    coeff = coeff.checked_mul(&Rat::from_i64(*p)).ok()?;
                }
            }
        }
        (value == 1).then(|| Self(BTreeMap::from([(key, coeff)])))
    }

    // A nonconstant basis monomial t is strictly greater than one.
    fn binomial_root(&self) -> Option<Self> {
        if self.0.len() != 3 {
            return None;
        }
        for &key in self.0.keys().filter(|&&k| k != UNIT) {
            for sign in [-1, 1] {
                let candidate = Self(BTreeMap::from([
                    (key, Rat::one()),
                    (UNIT, Rat::from_i64(sign)),
                ]));
                if candidate.mul(&candidate)? == *self {
                    return Some(candidate);
                }
            }
        }
        None
    }
}

fn exponent(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(n) => Some(Rat::from_int(n.clone())),
        Expr::Rat(r) => Some(r.clone()),
        Expr::Mul(items) => items
            .iter()
            .try_fold(Rat::one(), |a, b| a.checked_mul(&exponent(b)?).ok()),
        Expr::Pow(base, exp) if **exp == Expr::int(-1) => exponent(base)?.checked_recip().ok(),
        _ => None,
    }
}

/// Keep all division explicit. Each reciprocal requires a separate nonzero proof.
pub(crate) fn fraction(e: &Expr, nonzero: fn(&Expr) -> bool) -> Option<(Sum, Sum)> {
    if e.node_count() > 96 {
        return None;
    }
    parse(e, nonzero, 0)
}

fn parse(e: &Expr, nonzero: fn(&Expr) -> bool, depth: usize) -> Option<(Sum, Sum)> {
    if depth > 16 {
        return None;
    }
    let child = |x: &Expr| parse(x, nonzero, depth + 1);
    let one = || Sum::scalar(Rat::one());
    let root = |base: &Expr, degree| {
        Sum::root(base, degree).or_else(|| {
            if degree != 2 {
                return None;
            }
            let (n, d) = child(base)?;
            if d != one() {
                return None;
            }
            n.binomial_root()
        })
    };
    let value = match e {
        Expr::Int(_) | Expr::Rat(_) => Sum::scalar(exponent(e)?),
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => root(&args[0], 2)?,
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let Expr::Int(n) = &args[0] else { return None };
            root(&args[1], n.to_i64()?)?
        }
        Expr::Add(items) | Expr::Mul(items) => {
            let sum = matches!(e, Expr::Add(_));
            let mut num = if sum { Sum::scalar(Rat::zero()) } else { one() };
            let mut den = one();
            for item in items {
                let (u, v) = child(item)?;
                num = if sum {
                    num.mul(&v)?.add(den.mul(&u)?)?
                } else {
                    num.mul(&u)?
                };
                den = den.mul(&v)?;
            }
            return Some((num, den));
        }
        Expr::Pow(base, exp) => {
            let k = exponent(exp)?;
            let degree = k.denom().to_i64()?;
            let n = k.numer().to_i64()?;
            if !matches!(n, -1 | 1) {
                return None;
            }
            let (u, v) = if degree == 1 {
                child(base)?
            } else {
                (root(base, degree)?, one())
            };
            if n == 1 {
                return Some((u, v));
            }
            return (!u.0.is_empty() && nonzero(base)).then_some((v, u));
        }
        _ => return None,
    };
    Some((value, one()))
}
