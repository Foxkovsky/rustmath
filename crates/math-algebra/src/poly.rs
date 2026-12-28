//! Dense univariate Q[X]. The zero polynomial has no leading coefficient.

use crate::{Error, Q, Result};
use math_kernel::{Budget, Resource};
use std::sync::Arc;

#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct Poly(Arc<[Q]>);

fn storage(n: usize, b: &mut Budget) -> Result<()> {
    b.work(n as u64)?;
    b.reserve(n.saturating_mul(2 * size_of::<Q>()))?;
    Ok(())
}

impl Poly {
    pub fn from_coefficients(mut ascending: Vec<Q>) -> Self {
        while ascending.last().is_some_and(Q::is_zero) {
            ascending.pop();
        }
        Self(ascending.into())
    }

    pub fn zero() -> Self {
        Self(Arc::from([]))
    }
    pub fn one() -> Self {
        Self::constant(Q::one())
    }
    pub fn variable() -> Self {
        Self(Arc::from([Q::zero(), Q::one()]))
    }
    pub fn constant(value: Q) -> Self {
        if value.is_zero() {
            Self::zero()
        } else {
            Self(Arc::from([value]))
        }
    }
    pub fn coefficients(&self) -> &[Q] {
        &self.0
    }
    pub fn coefficient(&self, k: usize) -> Q {
        self.0.get(k).cloned().unwrap_or_else(Q::zero)
    }
    pub fn leading(&self) -> Option<&Q> {
        self.0.last()
    }
    pub fn degree(&self) -> Option<usize> {
        self.0.len().checked_sub(1)
    }
    pub fn is_constant(&self) -> bool {
        self.0.len() <= 1
    }
    pub fn is_one(&self) -> bool {
        self.0.len() == 1 && self.0[0].is_one()
    }
    pub fn is_zero(&self) -> bool {
        self.0.is_empty()
    }

    pub fn eval(&self, x: &Q, b: &mut Budget) -> Result<Q> {
        self.0
            .iter()
            .rev()
            .try_fold(Q::zero(), |acc, c| acc.mul(x, b)?.add(c, b))
    }
    fn combine(&self, other: &Self, sub: bool, b: &mut Budget) -> Result<Self> {
        let n = self.0.len().max(other.0.len());
        storage(n, b)?;
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            let a = self.coefficient(i);
            let d = other.coefficient(i);
            out.push(if sub { a.sub(&d, b)? } else { a.add(&d, b)? });
        }
        Ok(Self::from_coefficients(out))
    }
    pub fn add(&self, other: &Self, b: &mut Budget) -> Result<Self> {
        self.combine(other, false, b)
    }
    pub fn sub(&self, other: &Self, b: &mut Budget) -> Result<Self> {
        self.combine(other, true, b)
    }
    pub fn neg(&self, b: &mut Budget) -> Result<Self> {
        self.scale(&Q::from(-1), b)
    }
    pub fn scale(&self, k: &Q, b: &mut Budget) -> Result<Self> {
        if k.is_zero() {
            return Ok(Self::zero());
        }
        if k.is_one() {
            return Ok(self.clone());
        }
        storage(self.0.len(), b)?;
        let v = self
            .0
            .iter()
            .map(|x| x.mul(k, b))
            .collect::<Result<Vec<_>>>()?;
        Ok(Self::from_coefficients(v))
    }
    pub fn mul(&self, rhs: &Self, b: &mut Budget) -> Result<Self> {
        if self.is_zero() || rhs.is_zero() {
            return Ok(Self::zero());
        }
        if self.0.len() == 1 {
            return rhs.scale(&self.0[0], b);
        }
        if rhs.0.len() == 1 {
            return self.scale(&rhs.0[0], b);
        }
        let n = self
            .0
            .len()
            .checked_add(rhs.0.len() - 1)
            .ok_or(Resource::Memory)?;
        storage(n, b)?;
        let mut out = vec![Q::zero(); n];
        for (i, a) in self.0.iter().enumerate().filter(|(_, v)| !v.is_zero()) {
            b.work(rhs.0.len() as u64)?;
            for (j, d) in rhs.0.iter().enumerate().filter(|(_, v)| !v.is_zero()) {
                out[i + j] = out[i + j].add(&a.mul(d, b)?, b)?;
            }
        }
        Ok(Self::from_coefficients(out))
    }
    /// Formal polynomial power. The expression layer records exclusions
    /// before lowering any power whose exponent is zero.
    pub fn pow(&self, mut n: u64, b: &mut Budget) -> Result<Self> {
        let mut factor = self.clone();
        let mut out = Self::one();
        while n > 0 {
            b.work(1)?;
            if n & 1 != 0 {
                out = out.mul(&factor, b)?;
            }
            n >>= 1;
            if n > 0 {
                factor = factor.mul(&factor, b)?;
            }
        }
        Ok(out)
    }
    /// Subtract a monomial multiple without materializing its zero prefix.
    pub(crate) fn sub_multiple(
        &self,
        rhs: &Self,
        factor: &Q,
        shift: usize,
        b: &mut Budget,
    ) -> Result<Self> {
        if rhs.is_zero() || factor.is_zero() {
            return Ok(self.clone());
        }
        let n = self
            .0
            .len()
            .max(shift.checked_add(rhs.0.len()).ok_or(Resource::Memory)?);
        storage(n, b)?;
        let mut v = Vec::with_capacity(n);
        v.extend_from_slice(&self.0);
        v.resize(n, Q::zero());
        for (z, r) in v[shift..].iter_mut().zip(rhs.0.iter()) {
            if !r.is_zero() {
                *z = z.sub(&factor.mul(r, b)?, b)?;
            }
        }
        Ok(Self::from_coefficients(v))
    }
    pub fn div_rem(&self, other: &Self, b: &mut Budget) -> Result<(Self, Self)> {
        let d = other.leading().ok_or(Error::DivisionByZero)?;
        if self.0.len() < other.0.len() {
            return Ok((Self::zero(), self.clone()));
        }
        let n = self.0.len() - other.0.len() + 1;
        storage(self.0.len() + n, b)?;
        let mut r = self.0.to_vec();
        let mut q = vec![Q::zero(); n];
        for i in (0..n).rev() {
            let at = i + other.0.len() - 1;
            if r[at].is_zero() {
                continue;
            }
            let scale = r[at].div(d, b)?;
            for (j, coefficient) in other.0.iter().enumerate() {
                r[i + j] = r[i + j].sub(&scale.mul(coefficient, b)?, b)?;
            }
            q[i] = scale;
        }
        Ok((Self::from_coefficients(q), Self::from_coefficients(r)))
    }
    pub fn exact_div(&self, other: &Self, b: &mut Budget) -> Result<Self> {
        if other.is_one() {
            return Ok(self.clone());
        }
        let (q, r) = self.div_rem(other, b)?;
        if !r.is_zero() {
            return Err(Error::Invariant("unexpected polynomial remainder"));
        }
        Ok(q)
    }
    pub fn monic(&self, b: &mut Budget) -> Result<Self> {
        let Some(d) = self.leading() else {
            return Ok(Self::zero());
        };
        self.scale(&Q::one().div(d, b)?, b)
    }
    /// Extended Euclidean algorithm for a known unit modulo f.
    /// Each coefficient satisfies c self ≡ r mod f.
    pub(crate) fn inverse_mod(&self, f: &Poly, b: &mut Budget) -> Result<Poly> {
        let (mut prev, mut r) = (f.clone(), self.div_rem(f, b)?.1);
        let (mut prev_c, mut c) = (Poly::zero(), Poly::one());
        // A monic remainder controls coefficient growth. Scale the
        // corresponding multiplier by the same unit to preserve the identity.
        while !r.is_constant() {
            let (q, next) = prev.div_rem(&r, b)?;
            let Some(lead) = next.leading() else {
                return Err(Error::Invariant("expected an invertible denominator"));
            };
            let k = Q::one().div(lead, b)?;
            let next_c = prev_c.sub(&q.mul(&c, b)?, b)?;
            (prev, r) = (r, next.scale(&k, b)?);
            (prev_c, c) = (c, next_c.scale(&k, b)?);
        }
        let d = r
            .leading()
            .ok_or(Error::Invariant("expected an invertible denominator"))?;
        c.scale(&Q::one().div(d, b)?, b)
    }
    pub fn gcd(&self, rhs: &Self, b: &mut Budget) -> Result<Self> {
        let (mut a, mut d) = (self.clone(), rhs.clone());
        while !d.is_constant() {
            let (_, r) = a.div_rem(&d, b)?;
            a = d;
            d = r.monic(b)?;
        }
        if d.is_zero() {
            a.monic(b)
        } else {
            Ok(Self::one())
        }
    }
    pub fn derivative(&self, b: &mut Budget) -> Result<Self> {
        storage(self.0.len(), b)?;
        let mut out = Vec::with_capacity(self.0.len().saturating_sub(1));
        for (i, c) in self.0.iter().enumerate().skip(1) {
            out.push(c.mul(&Q::from(i as i64), b)?);
        }
        Ok(Self::from_coefficients(out))
    }
    pub fn square_free(&self, b: &mut Budget) -> Result<Self> {
        if self.is_zero() {
            return Ok(Self::zero());
        }
        let common = self.gcd(&self.derivative(b)?, b)?;
        self.exact_div(&common, b)?.monic(b)
    }
}
