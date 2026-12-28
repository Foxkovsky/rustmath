//! Each sibling reconstructs its prefix on a fresh line. A vertical turn
//! fixes the current prefix to exact values and discards all local masks.
use super::{Axis, CertError, Meter, Q, Result, Scalar, SignDomain, product::Pick};
use crate::real::{
    arithmetic::constant,
    section::{Choice, Split},
};
use std::{collections::BTreeMap, rc::Rc};

struct Anchor<'a> {
    fixed: BTreeMap<&'a str, Q>,
    used: Vec<bool>,
}

impl<'a> Anchor<'a> {
    fn freeze(axis: &Axis<'a>, value: &Q, used: &[bool], m: &mut Meter<'_>) -> Result<Self> {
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
            let a = m.value_at(p, value)?;
            let d = m.value_at(q, value)?;
            m.pay(name.len() + 1, size_of::<Q>())?;
            fixed.insert(*name, a.checked_div(&d, m.bits())?);
        }
        Ok(Self {
            fixed,
            used: used.to_vec(),
        })
    }
}

pub(in crate::real::section) struct Start<'a> {
    pub(in crate::real::section) binding: usize,
    pub(in crate::real::section) coordinate: usize,
    pub(in crate::real::section) choice: Choice,
    anchor: Option<Rc<Anchor<'a>>>,
    prefix: Vec<Pick<'a>>,
}

pub(super) struct Walk<'a> {
    coordinate: usize,
    anchor: Option<Rc<Anchor<'a>>>,
    resume: usize,
    picks: Vec<Pick<'a>>,
    next: usize,
    splits: std::slice::Iter<'a, Split>,
    children: Vec<Start<'a>>,
}

impl<'a> Walk<'a> {
    pub fn new(coordinate: usize, start: Option<Start<'a>>, splits: &'a [Split]) -> Self {
        let (resume, anchor, picks) =
            start.map_or((0, None, vec![]), |s| (s.binding + 1, s.anchor, s.prefix));
        Self {
            coordinate,
            anchor,
            resume,
            picks,
            next: 0,
            splits: splits.iter(),
            children: vec![],
        }
    }

    pub fn restore(
        &self,
        axis: &mut Axis<'a>,
        line: &dyn SignDomain,
        rows: usize,
        m: &mut Meter<'_>,
    ) -> Result<(usize, Vec<bool>)> {
        m.pay(rows, rows)?;
        let Some(a) = &self.anchor else {
            return Ok((0, vec![false; rows]));
        };
        let Axis::Graph { values, .. } = axis else {
            return Err(CertError::RouteMismatch);
        };
        for (&name, q) in &a.fixed {
            m.pay(line.len(), line.len() + size_of::<Q>())?;
            if values
                .insert(name, Scalar::new(constant(q.clone()), line))
                .is_some()
            {
                return Err(CertError::InvalidTargetArity);
            }
        }
        Ok((a.fixed.len(), a.used.clone()))
    }

    pub fn pick(&mut self, binding: usize, m: &mut Meter<'_>) -> Result<Pick<'a>> {
        if binding < self.resume {
            let item = self
                .picks
                .get(self.next)
                .ok_or(CertError::IncompleteCasePartition)?;
            self.next += 1;
            return Ok(*item);
        }
        let split = self
            .splits
            .next()
            .ok_or(CertError::IncompleteCasePartition)?;
        m.pay(1, 2 * size_of::<Pick>())?;
        self.picks.push(Pick { split, index: 0 });
        self.next += 1;
        for index in 1..split.factors.len() {
            let n = self.picks.len();
            m.pay(
                n,
                2 * size_of::<Start>() + n.saturating_mul(size_of::<Pick>()),
            )?;
            let mut prefix = self.picks.clone();
            prefix[n - 1].index = index;
            self.children.push(Start {
                binding,
                coordinate: self.coordinate,
                choice: Choice::Factor { index },
                anchor: self.anchor.clone(),
                prefix,
            });
        }
        Ok(Pick { split, index: 0 })
    }

    pub fn fibers(
        &mut self,
        binding: usize,
        coordinate: usize,
        axis: &Axis<'a>,
        used: &[bool],
        points: Vec<Q>,
        m: &mut Meter<'_>,
    ) -> Result<()> {
        if binding < self.resume {
            return Ok(());
        }
        for point in points {
            let value = point.canonical();
            m.pay(
                value.len(),
                value.len().saturating_add(2 * size_of::<Start>()),
            )?;
            self.children.push(Start {
                binding,
                coordinate,
                choice: Choice::Fiber { value },
                anchor: Some(Rc::new(Anchor::freeze(axis, &point, used, m)?)),
                prefix: vec![],
            });
        }
        Ok(())
    }

    pub fn finish(self) -> Result<Vec<Start<'a>>> {
        if self.splits.len() != 0 || self.next != self.picks.len() {
            return Err(CertError::IncompleteCasePartition);
        }
        Ok(self.children)
    }
}
