//! The checker reconstructs each exceptional chart. The wire record names
//! a point of the parent coordinate. No supplied substitution is trusted.
use super::{Axis, CertError, Meter, Q, Result, Scalar, SignDomain};
use crate::real::arithmetic::constant;
use std::collections::BTreeMap;

pub(in crate::real::section) struct Start<'a> {
    pub(in crate::real::section) binding: usize,
    pub(in crate::real::section) coordinate: usize,
    pub(in crate::real::section) value: Q,
    fixed: BTreeMap<&'a str, Q>,
    pub(super) used: Vec<bool>,
}

impl<'a> Start<'a> {
    pub(super) fn new(
        axis: &Axis<'a>,
        binding: usize,
        coordinate: usize,
        value: Q,
        used: &[bool],
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        let Axis::Graph { values, .. } = axis else {
            return Err(CertError::RouteMismatch);
        };
        m.pay(used.len(), used.len())?;
        m.pay(
            values.len(),
            values.len().saturating_mul(192).saturating_add(256),
        )?;
        let mut fixed = BTreeMap::new();
        for (name, f) in values {
            let (p, q) = f.parts();
            let a = m.value_at(p, &value)?;
            let d = m.value_at(q, &value)?;
            m.pay(name.len() + 1, size_of::<Q>())?;
            fixed.insert(*name, a.checked_div(&d, m.bits())?);
        }
        Ok(Self {
            binding,
            coordinate,
            value,
            fixed,
            used: used.to_vec(),
        })
    }

    pub(super) fn specialize(
        self,
        axis: &mut Axis<'a>,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<(usize, Vec<bool>)> {
        let Axis::Graph { values, .. } = axis else {
            return Err(CertError::RouteMismatch);
        };
        m.pay(
            self.fixed.len(),
            self.fixed.len().saturating_mul(line.len()),
        )?;
        for (name, q) in self.fixed {
            if values
                .insert(name, Scalar::new(constant(q), line))
                .is_some()
            {
                return Err(CertError::InvalidTargetArity);
            }
        }
        Ok((self.binding + 1, self.used))
    }
}
