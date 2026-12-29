//! Polynomial operations for substitution in a single positive coordinate.
use super::super::super::arithmetic::{P, constant};
use super::super::{Meter, Q, Result};
use crate::poly_q;

pub(super) fn strip_zero_roots(p: &[Q]) -> P {
    let shift = p.iter().take_while(|c| c.is_zero()).count();
    p[shift..].to_vec()
}

pub(super) fn homogeneous_sub(m_y: &[Q], num: &[Q], den: &[Q], m: &mut Meter<'_>) -> Result<P> {
    let Some((lead, rest)) = m_y.split_last() else {
        return Ok(vec![]);
    };
    let mut acc = constant(lead.clone());
    let mut den_pow = vec![Q::one()];
    for c in rest.iter().rev() {
        den_pow = m.product(&den_pow, den)?;
        acc = m.product(&acc, num)?;
        if !c.is_zero() {
            let term = poly_q::poly_scale(c, &den_pow, m.bits())?;
            acc = m.combine(&acc, &term, false)?;
        }
    }
    Ok(acc)
}
