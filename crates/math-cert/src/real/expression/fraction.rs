//! Arithmetic of a rational function in one checked coordinate.
//! The caller owns its coordinate map and the original domain mask.
use super::super::arithmetic::{P, reduce_with_gcd};
use super::same_base::{Branch, poly_deg};
use super::{CertError, Meter, Op, Q, Result};

// Limit the intermediate cross products before exact cancellation.
pub(super) const MAX_DEGREE: usize = 16;

#[derive(Clone, Copy)]
pub(super) enum Axis {
    /// |H|^(1/k) on a nonzero branch, or a positive exponential.
    Positive,
    /// A logarithm can be zero even when its argument is positive.
    Logarithm,
}

impl Axis {
    fn guard(self, guards: &mut Vec<P>, p: &[Q], m: &mut Meter<'_>) -> Result<bool> {
        match self {
            Self::Positive => Branch::push_guard(guards, p, m),
            Self::Logarithm => super::logarithm::push_guard(guards, p, m),
        }
    }

    pub(super) fn normalize(
        self,
        n: &mut P,
        d: &mut P,
        guards: &mut Vec<P>,
        m: &mut Meter<'_>,
    ) -> Result<bool> {
        if d.is_empty() || guards.iter().any(Vec::is_empty) {
            return Ok(false);
        }
        if d.len() == 1 && d[0] == Q::one() {
            return Ok(true);
        }
        let (num, den, common) = reduce_with_gcd(n, d, m)?;
        if common.len() > 1 && !self.guard(guards, &common, m)? {
            return Ok(false);
        }
        *n = num;
        *d = den;
        Ok(true)
    }

    // Division puts the divisor numerator in the new denominator. Its
    // old denominator must survive the inversion as an exclusion. The
    // caller normalizes the pair, retaining every cancelled factor.
    pub(super) fn combine(
        self,
        op: Op,
        (a, b): (&[Q], &[Q]),
        (c, d): (&[Q], &[Q]),
        guards: &mut Vec<P>,
        m: &mut Meter<'_>,
    ) -> Result<(P, P)> {
        let product = |left: &[Q], right: &[Q], m: &mut Meter<'_>| {
            if poly_deg(left) + poly_deg(right) > 2 * MAX_DEGREE {
                return Err(CertError::UnsupportedOperator);
            }
            m.product(left, right)
        };
        Ok(match op {
            Op::Add | Op::Subtract => {
                let left = product(a, d, m)?;
                let right = product(c, b, m)?;
                (
                    m.combine(&left, &right, op == Op::Subtract)?,
                    product(b, d, m)?,
                )
            }
            Op::Multiply => (product(a, c, m)?, product(b, d, m)?),
            Op::Divide => {
                if c.is_empty() || !self.guard(guards, d, m)? {
                    return Ok((Vec::new(), Vec::new()));
                }
                (product(a, d, m)?, product(b, c, m)?)
            }
            _ => return Err(CertError::UnsupportedOperator),
        })
    }

    pub(super) fn power(
        self,
        n: &mut P,
        d: &mut P,
        guards: &mut Vec<P>,
        k: i64,
        max_degree: usize,
        m: &mut Meter<'_>,
    ) -> Result<bool> {
        if k <= 0 {
            if n.is_empty() || !self.guard(guards, d, m)? {
                return Ok(false);
            }
            if k == 0 && !self.guard(guards, n, m)? {
                return Ok(false);
            }
            std::mem::swap(n, d);
        }
        let mag = u32::try_from(k.unsigned_abs()).map_err(|_| CertError::UnsupportedOperator)?;
        if poly_deg(n).max(poly_deg(d)).saturating_mul(mag as usize) > max_degree {
            return Err(CertError::UnsupportedOperator);
        }
        *n = m.power(n, mag)?;
        *d = m.power(d, mag)?;
        Ok(true)
    }
}

#[derive(Clone, Copy)]
enum Factor {
    Guard,
    Denominator,
    Numerator,
}

/// With no numerator, return the denominator sign on the exact domain.
/// An unknown sign at a point still admitted by the mask is a failed proof.
pub(super) fn signs(
    valid: Vec<bool>,
    guards: &[P],
    den: &[Q],
    num: Option<&[Q]>,
    m: &mut Meter<'_>,
    mut eval: impl FnMut(&[Q], &mut Meter<'_>) -> Result<Vec<Option<i8>>>,
) -> Result<Vec<Option<i8>>> {
    m.pay(
        valid.len(),
        valid.len().saturating_mul(size_of::<Option<i8>>()),
    )?;
    let mut out: Vec<_> = valid.into_iter().map(|ok| ok.then_some(1)).collect();
    for (p, kind) in guards
        .iter()
        .map(|g| (g.as_slice(), Factor::Guard))
        .chain([(den, Factor::Denominator)])
        .chain(num.map(|p| (p, Factor::Numerator)))
    {
        if out.iter().all(Option::is_none) {
            break;
        }
        let evaluated = if p.len() > 1 { Some(eval(p, m)?) } else { None };
        if evaluated.as_ref().is_some_and(|s| s.len() != out.len()) {
            return Err(CertError::CompletenessUnproved);
        }
        let constant = p.first().map_or(0, Q::sign_i8);
        m.pay(out.len(), 0)?;
        for (i, slot) in out.iter_mut().enumerate() {
            let Some(value) = *slot else { continue };
            let sign = match &evaluated {
                Some(v) => v[i].ok_or(CertError::CompletenessUnproved)?,
                None => constant,
            };
            *slot = match (kind, sign) {
                (Factor::Guard | Factor::Denominator, 0) => None,
                (Factor::Guard, _) => Some(value),
                _ => Some(value * sign),
            };
        }
    }
    Ok(out)
}
