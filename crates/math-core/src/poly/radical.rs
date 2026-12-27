//! Exact arithmetic for sums of at most two square roots over a polynomial ring.
//! This layer collects the domain of the original expression, before canceling
//! terms. It makes no sign, root-isolation, or sample-selection decisions.
use super::{bivariate::BiPoly, surd_poly};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

/// Polynomials in x, either symbolic in the parameter or specialized at a point.
pub(crate) trait Coefficients: Eq + Clone {
    fn zero() -> Self;
    fn one() -> Self;
    fn add(&self, rhs: &Self) -> Option<Self>;
    fn mul(&self, rhs: &Self) -> Option<Self>;
}

impl<const N: usize> Coefficients for BiPoly<N> {
    fn zero() -> Self {
        Self::zero()
    }
    fn one() -> Self {
        Self::one()
    }
    fn add(&self, rhs: &Self) -> Option<Self> {
        self.checked_add(rhs)
    }
    fn mul(&self, rhs: &Self) -> Option<Self> {
        self.checked_mul(rhs)
    }
}

impl Coefficients for Vec<QuadSurd> {
    fn zero() -> Self {
        Vec::new()
    }
    fn one() -> Self {
        vec![QuadSurd::from_rat(&Rat::one())]
    }
    fn add(&self, rhs: &Self) -> Option<Self> {
        surd_poly::poly_add(self, rhs)
    }
    fn mul(&self, rhs: &Self) -> Option<Self> {
        surd_poly::poly_mul(self, rhs)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum RadicalExpr<P> {
    Poly(P),
    Abs(Box<Self>),
    Sqrt(Box<Self>),
    Add(Vec<Self>),
    Mul(Vec<Self>),
    Div(Box<Self>, Box<Self>),
}

/// The pair (c,r) stands for c sqrt(r). The second slot requires a first slot.
pub(crate) struct Form<P> {
    pub(crate) p0: P,
    pub(crate) r1: Option<(P, P)>,
    pub(crate) r2: Option<(P, P)>,
    pub(crate) den: P,
}

pub(crate) struct Restrictions<P> {
    pub(crate) radicands: Vec<P>,
    pub(crate) nonzero: Vec<P>,
}

impl<P> Restrictions<P> {
    pub(crate) fn boundaries(&self) -> impl Iterator<Item = &P> {
        self.radicands.iter().chain(&self.nonzero)
    }
}

impl<P: Coefficients> RadicalExpr<P> {
    /// Called only after absolute values have been split into signed branches.
    pub(crate) fn normalize(&self) -> Option<(Form<P>, Restrictions<P>)> {
        let mut guards = Restrictions {
            radicands: Vec::new(),
            nonzero: Vec::new(),
        };
        let value = self.collect(&mut guards)?;
        Some((value, guards))
    }

    fn collect(&self, guards: &mut Restrictions<P>) -> Option<Form<P>> {
        match self {
            Self::Poly(p) => Some(Form::poly(p.clone())),
            Self::Abs(_) => None,
            Self::Sqrt(inner) => {
                let rad = inner.collect(guards)?;
                if rad.r1.is_some() || rad.den != P::one() {
                    return None;
                }
                if !guards.radicands.contains(&rad.p0) {
                    guards.radicands.push(rad.p0.clone());
                }
                Some(Form {
                    r1: Some((P::one(), rad.p0)),
                    ..Form::poly(P::zero())
                })
            }
            Self::Add(xs) => xs
                .iter()
                .try_fold(Form::poly(P::zero()), |a, b| a.plus(&b.collect(guards)?)),
            Self::Mul(xs) => xs
                .iter()
                .try_fold(Form::poly(P::one()), |a, b| a.times(&b.collect(guards)?)),
            Self::Div(n, d) => {
                let num = n.collect(guards)?;
                let den = d.collect(guards)?;
                // d's own denominator was recorded by the recursive call. Inverting
                // d must never make that forbidden set admissible again.
                let inv = den.reciprocal()?;
                if !guards.nonzero.contains(&inv.den) {
                    guards.nonzero.push(inv.den.clone());
                }
                num.times(&inv)
            }
        }
    }
}

impl<P: Coefficients> Form<P> {
    fn poly(p0: P) -> Self {
        Self {
            p0,
            r1: None,
            r2: None,
            den: P::one(),
        }
    }

    fn reciprocal(self) -> Option<Self> {
        match (self.r1, self.r2) {
            (None, None) => Some(Self {
                den: self.p0,
                ..Self::poly(self.den)
            }),
            (Some((c, r)), None) if self.p0 == P::zero() => {
                // d/(c sqrt(r)) = d sqrt(r)/(cr), including the exclusion r=0.
                Some(Self {
                    den: c.mul(&r)?,
                    r1: Some((self.den, r)),
                    ..Self::poly(P::zero())
                })
            }
            _ => None,
        }
    }

    fn add_term(&mut self, c: P, r: &P) -> Option<()> {
        if c == P::zero() {
            return Some(());
        }
        if let Some((old, rad)) = &mut self.r1
            && rad == r
        {
            *old = old.add(&c)?;
            if *old == P::zero() {
                self.r1 = self.r2.take();
            }
        } else if let Some((old, rad)) = &mut self.r2
            && rad == r
        {
            *old = old.add(&c)?;
            if *old == P::zero() {
                self.r2 = None;
            }
        } else if self.r1.is_none() {
            self.r1 = Some((c, r.clone()));
        } else if self.r2.is_none() {
            self.r2 = Some((c, r.clone()));
        } else {
            return None;
        }
        Some(())
    }

    fn add_scaled(&mut self, rhs: &Self, k: &P) -> Option<()> {
        for (c, r) in rhs.r1.iter().chain(&rhs.r2) {
            self.add_term(c.mul(k)?, r)?;
        }
        Some(())
    }

    fn plus(&self, rhs: &Self) -> Option<Self> {
        let p0 = self.p0.mul(&rhs.den)?.add(&rhs.p0.mul(&self.den)?)?;
        let mut out = Self {
            den: self.den.mul(&rhs.den)?,
            ..Self::poly(p0)
        };
        out.add_scaled(self, &rhs.den)?;
        out.add_scaled(rhs, &self.den)?;
        Some(out)
    }

    fn times(&self, rhs: &Self) -> Option<Self> {
        let mut out = Self {
            den: self.den.mul(&rhs.den)?,
            ..Self::poly(self.p0.mul(&rhs.p0)?)
        };
        out.add_scaled(self, &rhs.p0)?;
        out.add_scaled(rhs, &self.p0)?;
        for (c, r) in self.r1.iter().chain(&self.r2) {
            for (d, s) in rhs.r1.iter().chain(&rhs.r2) {
                let coeff = c.mul(d)?;
                if r == s {
                    out.p0 = out.p0.add(&coeff.mul(r)?)?;
                } else {
                    // Both radicands are independently guarded, even if rs>=0.
                    out.add_term(coeff, &r.mul(s)?)?;
                }
            }
        }
        Some(out)
    }
}
