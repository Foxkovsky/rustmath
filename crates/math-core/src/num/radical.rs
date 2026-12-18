//! Exact arithmetic in Q[t]/(t^12-p), evaluated at the positive real root.
//! Restricting to one small prime keeps reductions and coefficient growth bounded.

use super::Rat;
use crate::ast::{Expr, FuncKind};

pub(crate) const ORDER: usize = 12;
#[derive(Clone)]
pub(crate) struct Element(pub [Rat; ORDER]);

impl Element {
    pub fn scalar(r: Rat) -> Self {
        let mut a = Self(std::array::from_fn(|_| Rat::zero()));
        a.0[0] = r;
        a
    }
    pub fn power(i: usize) -> Self {
        let mut a = Self::scalar(Rat::zero());
        a.0[i] = Rat::one();
        a
    }
    fn add(&self, b: &Self) -> Option<Self> {
        let mut result = self.clone();
        for (c, v) in result.0.iter_mut().zip(&b.0) {
            *c = c.checked_add(v).ok()?;
        }
        Some(result)
    }
    pub fn mul(&self, b: &Self, p: i64) -> Option<Self> {
        let mut result = Self::scalar(Rat::zero());
        for (i, u) in self.0.iter().enumerate().filter(|(_, r)| !r.is_zero()) {
            for (j, v) in b.0.iter().enumerate().filter(|(_, r)| !r.is_zero()) {
                let mut term = u.checked_mul(v).ok()?;
                if i + j >= ORDER {
                    term = term.checked_mul(&Rat::from_i64(p)).ok()?;
                }
                let c = &mut result.0[(i + j) % ORDER];
                *c = c.checked_add(&term).ok()?;
            }
        }
        Some(result)
    }
}

pub(crate) fn generator(e: &Expr) -> Option<i64> {
    match e {
        Expr::Func(FuncKind::Root, args) => {
            let Expr::Int(n) = args.get(1)? else {
                return None;
            };
            let v = n.to_i64()?;
            [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
                .into_iter()
                .find(|p| v > 1 && v % p == 0)
        }
        Expr::Add(items) | Expr::Mul(items) => items.iter().find_map(generator),
        Expr::Pow(base, _) => generator(base),
        _ => None,
    }
}

fn radical(p: i64, d: i64, x: &Expr) -> Option<Element> {
    let Expr::Int(n) = x else {
        return None;
    };
    let mut v = n.to_i64()?;
    if v < 1 || !(2..=12).contains(&d) || 12 % d != 0 {
        return None;
    }
    let mut k = 0;
    while v % p == 0 {
        v /= p;
        k += 1;
    }
    if v != 1 {
        return None;
    }
    let r = Rat::from_i64(p)
        .checked_pow(i32::try_from(k / d).ok()?)
        .ok()?;
    let i = usize::try_from((k % d) * (12 / d)).ok()?;
    let mut a = Element::scalar(Rat::zero());
    a.0[i] = r;
    Some(a)
}

/// Keep numerator and denominator separate, without trusting a computed inverse.
pub(crate) fn fraction(e: &Expr, p: i64, depth: usize) -> Option<(Element, Element)> {
    if depth > 20 {
        return None;
    }
    let one = || Element::scalar(Rat::one());
    let child = |x: &Expr| fraction(x, p, depth + 1);
    let scalar = match e {
        Expr::Int(n) => Element::scalar(Rat::from_int(n.clone())),
        Expr::Rat(v) => Element::scalar(v.clone()),
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => radical(p, 2, &args[0])?,
        Expr::Func(FuncKind::Root, args) => {
            let [Expr::Int(d), x] = args.as_slice() else {
                return None;
            };
            radical(p, d.to_i64()?, x)?
        }
        Expr::Mul(items) | Expr::Add(items) => {
            let sum = matches!(e, Expr::Add(_));
            let mut num = if sum {
                Element::scalar(Rat::zero())
            } else {
                one()
            };
            let mut den = one();
            for item in items {
                let (u, v) = child(item)?;
                num = if sum {
                    num.mul(&v, p)?.add(&den.mul(&u, p)?)?
                } else {
                    num.mul(&u, p)?
                };
                den = den.mul(&v, p)?;
            }
            return Some((num, den));
        }
        Expr::Pow(base, exp) => {
            let Expr::Int(n) = exp.as_ref() else {
                return None;
            };
            let n = n.to_i64()?;
            if !(1..=12).contains(&n.unsigned_abs()) {
                return None;
            }
            let (mut a, mut b) = child(base)?;
            if n < 0 {
                std::mem::swap(&mut a, &mut b);
            }
            if b.0.iter().all(Rat::is_zero) {
                return None;
            }
            let (mut u, mut v) = (one(), one());
            for _ in 0..n.unsigned_abs() {
                u = u.mul(&a, p)?;
                v = v.mul(&b, p)?;
            }
            return Some((u, v));
        }
        _ => return None,
    };
    Some((scalar, one()))
}
