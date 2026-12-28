//! Structural decompositions of elementary functions with one real variable.
//! Coefficients and phases must be defined before any cancellation.

use super::{UniPoly as P, unipoly::total_polynomial};
use crate::{
    ast::{Expr, FuncKind, MathConst, SymbolId, literal},
    canon::surd::{QuadSurd as Q, angles::cos_pi},
    num::{Int, Rat},
};

fn items(e: &Expr) -> &[Expr] {
    match e {
        Expr::Mul(xs) => xs,
        _ => core::slice::from_ref(e),
    }
}

fn terms<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::Add(xs) = e {
        for x in xs {
            terms(x, out)
        }
    } else {
        out.push(e)
    }
}

fn scaled(e: &Expr) -> Option<(Q, Option<&Expr>)> {
    let mut coefficient = Q::from_rat(&Rat::one());
    let mut atom = None;
    for x in items(e) {
        if let Some(q) = Q::try_from_expr(x).ok()? {
            coefficient = coefficient.checked_mul(&q).ok()?;
        } else if atom.replace(x).is_some() {
            return None;
        }
    }
    Some((coefficient, atom))
}

pub(crate) fn extract_scaled_sqrt(e: &Expr, x: &SymbolId) -> Option<(Rat, P)> {
    let (a, Some(Expr::Func(FuncKind::Sqrt, args))) = scaled(e)? else {
        return None;
    };
    let [inner] = args.as_slice() else {
        return None;
    };
    if a.is_zero() || !a.b().is_zero() || !total_polynomial(inner) {
        return None;
    }
    Some((a.a().clone(), P::from_expr(inner, x).ok()??))
}

pub(crate) fn split_single_sqrt(e: &Expr, x: &SymbolId) -> Option<(Rat, P, P)> {
    let mut parts = Vec::new();
    terms(e, &mut parts);
    let mut radical = None;
    let mut rest = P::zero();
    for t in parts {
        if let Some(p) = extract_scaled_sqrt(t, x) {
            if radical.replace(p).is_some() {
                return None;
            }
        } else {
            if !total_polynomial(t) {
                return None;
            }
            rest = rest.checked_add(&P::from_expr(t, x).ok()??).ok()?;
        }
    }
    let (k, p) = radical?;
    Some((k, p, rest))
}

/// d x + c + a cos(k x + p π), k > 0, 0 ≤ p < 1.
pub(crate) struct Harmonic {
    pub drift: Q,
    offset: Q,
    pub amplitude: Q,
    pub rate: Rat,
    pub phase: Rat,
}

impl Harmonic {
    pub fn read(e: &Expr, var: &SymbolId) -> Option<Self> {
        let mut parts = Vec::new();
        terms(e, &mut parts);
        let zero = Q::from_rat(&Rat::zero());
        let mut h = Self {
            drift: zero.clone(),
            offset: zero.clone(),
            amplitude: zero,
            rate: Rat::zero(),
            phase: Rat::zero(),
        };
        for t in parts {
            let (c, atom) = scaled(t)?;
            match atom {
                None => h.offset = h.offset.checked_add(&c).ok()?,
                Some(Expr::Symbol(x)) if x == var => h.drift = h.drift.checked_add(&c).ok()?,
                Some(atom) => h.include(atom, c, var)?,
            }
        }
        h.rate.is_positive().then_some(h)
    }

    fn include(&mut self, atom: &Expr, mut a: Q, x: &SymbolId) -> Option<()> {
        let (base, squared) = match atom {
            Expr::Pow(base, exp) if **exp == Expr::int(2) => (base.as_ref(), true),
            _ => (atom, false),
        };
        let Expr::Func(kind @ (FuncKind::Sin | FuncKind::Cos), args) = base else {
            return None;
        };
        let [arg] = args.as_slice() else { return None };
        let (mut k, mut p) = angle(arg, x)?;
        let two = Rat::from_i64(2);
        // sin(u)=cos(u−π/2). Squaring uses cos²(u)=(1+cos(2u))/2.
        if *kind == FuncKind::Sin {
            p = p.checked_sub(&two.checked_recip().ok()?).ok()?;
        }
        if squared {
            a = a.checked_div(&Q::from_rat(&two)).ok()?;
            self.offset = self.offset.checked_add(&a).ok()?;
            k = k.checked_mul(&two).ok()?;
            p = p.checked_mul(&two).ok()?;
        }
        if k.is_negative() {
            k = k.neg_val();
            p = p.neg_val()
        }
        if k.is_zero() {
            return None;
        }
        let whole = p.numer().checked_div_euclid(&p.denom()).ok()?;
        if !whole.checked_rem_euclid(&Int::from_i64(2)).ok()?.is_zero() {
            a = Q::from_rat(&Rat::zero()).checked_sub(&a).ok()?;
        }
        p = p.checked_sub(&Rat::from_int(whole)).ok()?;
        if !self.rate.is_zero() && (self.rate != k || self.phase != p) {
            return None;
        }
        self.rate = k;
        self.phase = p;
        self.amplitude = self.amplitude.checked_add(&a).ok()?;
        Some(())
    }

    fn wave(&self, t: &Rat) -> Option<Q> {
        if self.amplitude.is_zero() {
            return Some(self.amplitude.clone());
        }
        let u = self
            .rate
            .checked_mul(t)
            .ok()?
            .checked_add(&self.phase)
            .ok()?;
        self.amplitude.checked_mul(&cos_pi(&u)?).ok()
    }

    /// The argument t is in units of π.
    pub fn at(&self, t: &Rat) -> Option<Expr> {
        self.value(t, &self.wave(t)?, &self.offset, false)
    }

    /// Cancel the offset and the shared drift before interval evaluation.
    pub fn difference(&self, t: &Rat, base: &Rat) -> Option<Expr> {
        self.value(
            &t.checked_sub(base).ok()?,
            &self.wave(t)?,
            &self.wave(base)?,
            true,
        )
    }

    fn value(&self, t: &Rat, a: &Q, b: &Q, subtract: bool) -> Option<Expr> {
        let b = if subtract {
            Q::from_rat(&Rat::zero()).checked_sub(b).ok()?
        } else {
            b.clone()
        };
        let value = match a.checked_add(&b) {
            Ok(q) => q.to_expr(),
            Err(_) if a.d() != b.d() => Expr::add(vec![a.to_expr(), b.to_expr()]),
            Err(_) => return None,
        };
        let d = self.drift.checked_mul(&Q::from_rat(t)).ok()?;
        if d.is_zero() {
            return Some(value);
        }
        let linear = if d.b().is_zero() {
            literal::pi(d.a())
        } else {
            Expr::mul(vec![d.to_expr(), Expr::Const(MathConst::Pi)])
        };
        if value == Expr::int(0) {
            Some(linear)
        } else {
            Some(Expr::add(vec![linear, value]))
        }
    }
}

fn angle(e: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    if let Expr::Add(xs) = e {
        return xs.iter().try_fold((Rat::zero(), Rat::zero()), |(k, p), t| {
            let (a, b) = angle(t, var)?;
            Some((k.checked_add(&a).ok()?, p.checked_add(&b).ok()?))
        });
    }
    let (s, atom) = scaled(e)?;
    if !s.b().is_zero() {
        return None;
    }
    match atom {
        Some(Expr::Symbol(x)) if x == var => Some((s.a().clone(), Rat::zero())),
        Some(Expr::Const(MathConst::Pi)) => Some((Rat::zero(), s.a().clone())),
        Some(a @ Expr::Add(_)) => {
            let (k, p) = angle(a, var)?;
            Some((s.a().checked_mul(&k).ok()?, s.a().checked_mul(&p).ok()?))
        }
        None if s.is_zero() => Some((Rat::zero(), Rat::zero())),
        _ => None,
    }
}

/// Intersect b + hℤ with [l,r] using Euclidean division even for negative l.
/// The extremal representatives suffice if values on each progression are
/// affine in the index. Explicit finite answers have a separate size bound.
pub(crate) fn progression(b: &Rat, h: &Rat, l: &Rat, r: &Rat, all: bool) -> Option<Vec<Rat>> {
    if !h.is_positive() || r < l {
        return None;
    }
    let back = |x: Rat| {
        let q = x.checked_div(h).ok()?;
        Some(Rat::from_int(
            q.numer().checked_div_euclid(&q.denom()).ok()?,
        ))
    };
    let i = back(b.checked_sub(l).ok()?)?.neg_val();
    let j = back(r.checked_sub(b).ok()?)?;
    let first = b.checked_add(&h.checked_mul(&i).ok()?).ok()?;
    let last = b.checked_add(&h.checked_mul(&j).ok()?).ok()?;
    if &first < l
        || &last > r
        || &first.checked_sub(h).ok()? >= l
        || &last.checked_add(h).ok()? <= r
    {
        return None;
    }
    if first > last {
        return Some(Vec::new());
    }
    if !all {
        return Some(if first == last {
            vec![first]
        } else {
            vec![first, last]
        });
    }
    let count = j.checked_sub(&i).ok()?.numer().to_i64()?;
    if !(0..128).contains(&count) {
        return None;
    }
    let mut xs = vec![first];
    for _ in 0..count {
        xs.push(xs.last()?.checked_add(h).ok()?);
    }
    (xs.last()? == &last).then_some(xs)
}
