//! Each sibling reconstructs its prefix on a fresh line. A vertical turn
//! fixes the current prefix to exact values and discards all local masks.
use super::{
    Axis, CertError, Line, Meter, Q, Result, Scalar, SignDomain,
    product::{Pair, Pick},
};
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
    turns: Vec<Pair>,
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
            turns: vec![],
            next: 0,
            splits: splits.iter(),
            children: vec![],
        }
    }

    /// Reconstruct earlier local parameters from this chart's axis
    /// before replaying the old bindings in their original order.
    pub fn rewind(&mut self, line: &Line, m: &mut Meter<'_>) -> Result<(usize, Scalar, Vec<bool>)> {
        let mut valid = vec![true; line.len()];
        let mut column = self.coordinate;
        let mut t = Pair::variable();
        for p in self.picks.iter().rev() {
            m.pay(1, 0)?;
            if p.reverse {
                let x = p.rewind(&t, &mut valid, line, m)?;
                m.pay(1, 2 * size_of::<Pair>())?;
                self.turns.push(t);
                column = p.source;
                t = x;
            }
        }
        Ok((column, t.scalar(valid.clone()), valid))
    }

    /// The current path ends at a product without a direct graph.
    /// Its reverse graphs and exceptional fibers have their own starts.
    pub fn closed(&self) -> bool {
        self.picks
            .last()
            .is_some_and(|p| !p.reverse && p.split.factors.is_empty())
    }

    pub fn inherited(&self, index: usize) -> bool {
        index < self.resume
    }

    pub fn follow(
        &mut self,
        names: &[String],
        pick: Pick<'a>,
        axis: &Axis<'_>,
        line: &Line,
        m: &mut Meter<'_>,
    ) -> Result<Scalar> {
        let Axis::Graph { values, .. } = axis else {
            return Err(CertError::RouteMismatch);
        };
        let source = names
            .get(pick.source)
            .ok_or(CertError::InvalidTargetArity)?;
        let x = values
            .get(source.as_str())
            .ok_or(CertError::InvalidTargetArity)?;
        pick.project(x, self.turn(pick)?, line, m)
    }

    fn turn(&mut self, pick: Pick<'a>) -> Result<Option<Pair>> {
        if pick.reverse {
            return self
                .turns
                .pop()
                .map(Some)
                .ok_or(CertError::IncompleteCasePartition);
        }
        Ok(None)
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

    pub fn pick(&mut self, binding: usize, column: usize, m: &mut Meter<'_>) -> Result<Pick<'a>> {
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
        let first = Pick {
            split,
            index: 0,
            source: self.coordinate,
            reverse: false,
        };
        self.picks.push(first);
        self.next += 1;
        let choices = (1..split.factors.len())
            .map(|i| (false, i))
            .chain((0..split.reverse.len()).map(|i| (true, i)));
        for (reverse, index) in choices {
            let n = self.picks.len();
            m.pay(
                n,
                2 * size_of::<Start>() + n.saturating_mul(size_of::<Pick>()),
            )?;
            let mut prefix = self.picks.clone();
            prefix[n - 1] = Pick {
                reverse,
                index,
                ..first
            };
            self.children.push(Start {
                binding,
                coordinate: if reverse { column } else { self.coordinate },
                choice: if reverse {
                    Choice::Reverse { index }
                } else {
                    Choice::Factor { index }
                },
                anchor: self.anchor.clone(),
                prefix,
            });
        }
        Ok(first)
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
        if self.splits.len() != 0 || self.next != self.picks.len() || !self.turns.is_empty() {
            return Err(CertError::IncompleteCasePartition);
        }
        Ok(self.children)
    }
}
