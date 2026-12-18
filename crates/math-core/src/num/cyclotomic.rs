//! Sparse Laurent polynomials in z = exp(ix) with coefficients in Z[exp(iπ/12)].
//! Checked operations bound both frequency support and coefficient size.

use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Default)]
pub(crate) struct Coeff([i128; 8]);

impl Coeff {
    fn insert(&mut self, phase: i64, value: i128) -> Option<()> {
        // Φ24(t) = t^8 - t^4 + 1 and t^12 = -1.
        let k = phase.rem_euclid(24);
        let v = if k >= 12 { value.checked_neg()? } else { value };
        let j = (k % 12) as usize;
        if j < 8 {
            self.0[j] = self.0[j].checked_add(v)?;
        } else {
            self.0[j - 4] = self.0[j - 4].checked_add(v)?;
            self.0[j - 8] = self.0[j - 8].checked_sub(v)?;
        }
        Some(())
    }
    fn terms(&self) -> impl Iterator<Item = (i64, i128)> + '_ {
        self.0
            .iter()
            .enumerate()
            .filter(|(_, v)| **v != 0)
            .map(|(i, v)| (i as i64, *v))
    }
    // A single basis term has exact modulus equal to its unsigned coefficient.
    pub fn monomial_norm(self) -> Option<u128> {
        let mut terms = self.terms();
        let size = terms.next()?.1.unsigned_abs();
        terms.next().is_none().then_some(size)
    }
    pub fn unit(phase: i64, scale: i128) -> Option<Self> {
        let mut c = Self::default();
        c.insert(phase, scale)?;
        Some(c)
    }
    pub fn plus(mut self, b: Self) -> Option<Self> {
        for (i, v) in b.terms() {
            self.insert(i, v)?
        }
        Some(self)
    }
    pub fn times(self, b: Self) -> Option<Self> {
        let mut out = Self::default();
        for (i, a) in self.terms() {
            for (j, v) in b.terms() {
                out.insert(i + j, a.checked_mul(v)?)?
            }
        }
        Some(out)
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Poly(pub BTreeMap<i64, Coeff>);
impl Poly {
    pub fn term(freq: i64, phase: i64, scale: i128) -> Option<Self> {
        let mut p = Self::default();
        p.insert(freq, Coeff::unit(phase, scale)?)?;
        Some(p)
    }
    pub fn scalar(n: i128) -> Option<Self> {
        Self::term(0, 0, n)
    }
    pub fn insert(&mut self, k: i64, c: Coeff) -> Option<()> {
        if !(-64..=64).contains(&k) {
            return None;
        }
        let value = self.0.get(&k).copied().unwrap_or_default().plus(c)?;
        if value == Coeff::default() {
            self.0.remove(&k);
        } else {
            self.0.insert(k, value);
        }
        Some(())
    }
    pub fn add(mut self, b: &Self) -> Option<Self> {
        for (&k, &c) in &b.0 {
            self.insert(k, c)?
        }
        Some(self)
    }
    pub fn mul(&self, b: &Self) -> Option<Self> {
        let mut out = Self::default();
        for (&k, &c) in &self.0 {
            for (&j, &d) in &b.0 {
                out.insert(k + j, c.times(d)?)?
            }
        }
        Some(out)
    }
    // A Laurent monomial is nonzero everywhere on the unit circle.
    pub fn shifted(&self) -> Option<Self> {
        let start = *self.0.keys().next()?;
        let mut out = Self::default();
        for (&k, &c) in &self.0 {
            out.insert(k - start, c)?
        }
        Some(out)
    }
}
