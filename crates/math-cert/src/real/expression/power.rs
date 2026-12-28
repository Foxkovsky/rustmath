//! Evaluate real powers on the original cell masks. A missing sign is
//! a branch forbidden by an earlier even root. All base zeros are
//! handled separately, including the domains of zero and negative powers.
use super::{CertError, Meter, OrderingCell, Q, Result, Scalar, SignDomain, restrict};
use malachite_base::num::arithmetic::traits::Gcd;

const LIMIT: CertError = CertError::BudgetExceeded("exponent");

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Form {
    num: u32,
    den: u32,
    below: Option<i8>,
    above: Option<i8>,
}

impl Form {
    pub(super) const PLAIN: Self = Self {
        num: 1,
        den: 1,
        below: Some(-1),
        above: Some(1),
    };

    pub(super) fn partial(self) -> bool {
        self.below.is_none() || self.above.is_none()
    }
    pub(super) fn neg(self) -> Self {
        Self {
            below: self.below.map(|s| -s),
            above: self.above.map(|s| -s),
            ..self
        }
    }
    pub(super) fn abs(self) -> Self {
        Self {
            below: self.below.map(i8::abs),
            above: self.above.map(i8::abs),
            ..self
        }
    }
    fn compose(self, p: u32, q: u32) -> Result<Self> {
        let a = self.num.gcd(q);
        let b = self.den.gcd(p);
        let next = |sign: i8| match sign {
            -1 if q.is_multiple_of(2) => None,
            -1 if p % 2 == 1 => Some(-1),
            _ => Some(1),
        };
        Ok(Self {
            num: (self.num / a).checked_mul(p / b).ok_or(LIMIT)?,
            den: (self.den / b).checked_mul(q / a).ok_or(LIMIT)?,
            below: self.below.and_then(next),
            above: self.above.and_then(next),
        })
    }

    fn unit(self) -> Option<i8> {
        if self.den != 1 {
            return None;
        }
        [1_i8, -1].into_iter().find(|&unit| {
            self.above.is_none_or(|x| x == unit)
                && self.below.is_none_or(|x| x == unit * parity(-1, self.num))
        })
    }
    fn exponents(self, r: Self) -> Result<(u32, u32)> {
        let a = self.num.gcd(r.num);
        let b = self.den.gcd(r.den);
        Ok((
            (self.num / a).checked_mul(r.den / b).ok_or(LIMIT)?,
            (r.num / a).checked_mul(self.den / b).ok_or(LIMIT)?,
        ))
    }
}
fn parity(value: i8, n: u32) -> i8 {
    if n % 2 == 1 { value } else { 1 }
}

impl Scalar {
    pub(super) fn power(
        &self,
        p: i64,
        q: u32,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        let mut out = self.duplicate(m)?;
        if q.is_multiple_of(2) {
            for (valid, sign) in out.valid.iter_mut().zip(self.signs(line, m)?) {
                *valid &= sign.is_some_and(|s| s >= 0);
            }
        }
        if p <= 0 {
            restrict(&mut out.valid, &line.signs(&self.p, m)?);
            if p == 0 {
                return Ok(Self::checked(vec![Q::one()], vec![Q::one()], out.valid));
            }
            std::mem::swap(&mut out.p, &mut out.q);
        }
        let form = self
            .form
            .compose(u32::try_from(p.unsigned_abs()).map_err(|_| LIMIT)?, q)?;
        if let Some(unit) = form.unit() {
            let mut num = m.power(&out.p, form.num)?;
            if unit < 0 {
                num.iter_mut().for_each(|c| *c = c.neg());
            }
            return Ok(Self::checked(num, m.power(&out.q, form.num)?, out.valid));
        }
        out.form = form;
        Ok(out)
    }

    fn sign(&self, i: usize, p: i8, q: i8) -> Option<i8> {
        if !self.valid[i] || q == 0 {
            return None;
        }
        match p * q {
            0 => Some(0),
            -1 => self.form.below,
            _ => self.form.above,
        }
    }

    pub(in crate::real) fn signs(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        let p = line.signs(&self.p, m)?;
        let q = line.signs(&self.q, m)?;
        Ok((0..line.len()).map(|i| self.sign(i, p[i], q[i])).collect())
    }

    /// A constant quotient can reduce the opposite power. Keep the
    /// sign of each unreduced factor even for a negative denominator.
    fn level(&self, n: &mut u32, m: &mut Meter<'_>) -> Result<Option<[Q; 2]>> {
        let ([p], [q]) = (self.p.as_slice(), self.q.as_slice()) else {
            return Ok(None);
        };
        let step = if *n % 2 == 1 { *n } else { *n / 2 };
        if step <= 1 {
            return Ok(None);
        }
        let width = usize::try_from(p.width().max(q.width())).map_err(|_| LIMIT)?;
        m.pay(1 + width / 32, width.saturating_mul(2))?;
        let Some(root) = p.checked_div(q, m.bits())?.root_magnitude(step) else {
            return Ok(None);
        };
        *n /= step;
        let signed = |r: Q, s: &Q| if s.sign_i8() < 0 { r.neg() } else { r };
        Ok(Some([signed(root, p), signed(Q::one(), q)]))
    }

    fn powered(
        &self,
        level: Option<[Q; 2]>,
        n: u32,
        m: &mut Meter<'_>,
    ) -> Result<(super::P, super::P)> {
        if let Some([p, q]) = level {
            Ok((m.power(&[p], n)?, m.power(&[q], n)?))
        } else {
            Ok((m.power(&self.p, n)?, m.power(&self.q, n)?))
        }
    }

    /// Compare the signs first. On equal nonzero signs raise the
    /// magnitudes by a common positive exponent, preserving their order.
    /// For signed cross-products U,V and ε = sign(UV), the magnitude
    /// difference has sign sign(U) sign(U - εV).
    pub(super) fn compare_powers(
        &self,
        r: &Self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<OrderingCell>> {
        let (mut a, mut b) = self.form.exponents(r.form)?;
        let p = line.signs(&self.p, m)?;
        let q = line.signs(&self.q, m)?;
        let h = line.signs(&r.p, m)?;
        let k = line.signs(&r.q, m)?;
        let mut out = Vec::with_capacity(line.len());
        let mut factors = vec![(0, 0); line.len()];
        for i in 0..line.len() {
            let x = self.sign(i, p[i], q[i]);
            let y = r.sign(i, h[i], k[i]);
            let difference = match (x, y) {
                (Some(l), Some(v)) if l == v && l != 0 => {
                    let u = parity(p[i], a) * parity(k[i], b);
                    let w = parity(h[i], b) * parity(q[i], a);
                    factors[i] = (u * w, l * u);
                    0
                }
                (Some(l), Some(v)) => (l - v).signum(),
                _ => 0,
            };
            out.push(OrderingCell {
                left: x.is_some(),
                right: y.is_some(),
                difference,
            });
        }
        if factors.iter().any(|(s, _)| *s != 0) {
            let l = self.level(&mut b, m)?;
            let h = r.level(&mut a, m)?;
            let (lp, lq) = self.powered(l, a, m)?;
            let (rp, rq) = r.powered(h, b, m)?;
            let u = m.product(&lp, &rq)?;
            let v = m.product(&rp, &lq)?;
            for e in [-1, 1] {
                if factors.iter().any(|(s, _)| *s == e) {
                    let signs = line.signs(&m.combine(&u, &v, e == 1)?, m)?;
                    for ((cell, &(s, f)), sign) in out.iter_mut().zip(&factors).zip(signs) {
                        if s == e {
                            cell.difference = f * sign;
                        }
                    }
                }
            }
        }
        Ok(out)
    }
}
