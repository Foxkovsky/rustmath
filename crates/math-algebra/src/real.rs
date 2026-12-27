//! Root isolation for the union of all sign boundaries.
//!
//! The signed remainder chain is adapted from the earlier univariate
//! implementation. Only roots proposed by the search are emitted. Replay
//! independently checks the global count and every isolating interval.

use crate::{Error, Poly, Q, Result};
use math_kernel::Budget;
use std::{cmp::Ordering, collections::BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Boundary {
    Exact(Q),
    /// The monic polynomial divides the basis and need not be irreducible.
    Isolated {
        lower: Q,
        upper: Q,
        polynomial: Poly,
    },
}

impl Boundary {
    pub fn lower(&self) -> &Q {
        match self {
            Self::Exact(q) | Self::Isolated { lower: q, .. } => q,
        }
    }
    pub fn upper(&self) -> &Q {
        match self {
            Self::Exact(q) | Self::Isolated { upper: q, .. } => q,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Partition {
    pub basis: Poly,
    pub roots: Vec<Boundary>,
}

impl Partition {
    /// Build a square-free multiple by successive least common multiples.
    pub fn isolate<'a>(polys: impl IntoIterator<Item = &'a Poly>, b: &mut Budget) -> Result<Self> {
        let mut basis = Poly::one();
        let mut factors = BTreeSet::new();
        let mut rational = BTreeSet::new();
        for p in polys {
            b.work(1)?;
            if p.is_constant() {
                continue;
            }
            let reduced = p.square_free(b)?;
            if factors.contains(&reduced) {
                continue;
            }
            let common = basis.gcd(&reduced, b)?;
            let fresh = reduced.exact_div(&common, b)?;
            basis = basis.mul(&fresh, b)?;
            known_roots(&reduced, &mut rational, b)?;
            known_roots(&common, &mut rational, b)?;
            known_roots(&fresh, &mut rational, b)?;
            b.reserve(128)?;
            factors.insert(reduced);
        }
        let roots = if basis.is_constant() {
            vec![]
        } else {
            let chain = Sturm::new(&basis, b)?;
            let bound = cauchy_bound(&basis, b)?;
            for k in -2..=2 {
                let q = Q::from(k);
                if basis.eval(&q, b)?.is_zero() {
                    rational.insert(q);
                }
            }
            chain.separate(bound, &mut rational, &factors, b)?
        };
        Ok(Self { basis, roots })
    }
}

fn known_roots(p: &Poly, out: &mut BTreeSet<Q>, b: &mut Budget) -> Result<()> {
    match p.coefficients() {
        [c, d] => {
            out.insert(c.neg().div(d, b)?);
        }
        [c, d, a] => {
            let discriminant = d.mul(d, b)?.sub(&Q::from(4).mul(a, b)?.mul(c, b)?, b)?;
            if let Some(s) = discriminant.exact_sqrt(b)? {
                let twice = Q::from(2).mul(a, b)?;
                out.insert(s.sub(d, b)?.div(&twice, b)?);
                out.insert(s.neg().sub(d, b)?.div(&twice, b)?);
            }
        }
        _ => {}
    }
    Ok(())
}

fn cauchy_bound(monic: &Poly, b: &mut Budget) -> Result<Q> {
    let mut largest = Q::zero();
    for x in monic.coefficients() {
        b.work(1)?;
        largest = largest.max(x.abs());
    }
    largest.add(&Q::from(2), b)
}

struct Sturm {
    chain: Vec<Poly>,
}

#[derive(Clone)]
struct End {
    value: Q,
    changes: usize,
}

impl Sturm {
    fn new(p: &Poly, b: &mut Budget) -> Result<Self> {
        let mut a = p.clone();
        let mut d = p.derivative(b)?;
        let mut chain = vec![a.clone()];
        while !d.is_zero() {
            b.reserve(2 * size_of::<Poly>())?;
            chain.push(d.clone());
            let (_, r) = a.div_rem(&d, b)?;
            a = d;
            d = r.neg(b)?;
            if let Some(lead) = d.leading() {
                d = d.scale(&Q::one().div(&lead.abs(), b)?, b)?;
            }
        }
        Ok(Self { chain })
    }

    fn endpoint(&self, value: Q, b: &mut Budget) -> Result<End> {
        let mut last = Ordering::Equal;
        let mut changes = 0;
        for p in &self.chain {
            let sign = p.eval(&value, b)?.sign();
            if sign != Ordering::Equal {
                if last != Ordering::Equal && last != sign {
                    changes += 1;
                }
                last = sign;
            }
        }
        Ok(End { value, changes })
    }
    fn split(&self, lo: &End, hi: &End, known: &mut BTreeSet<Q>, b: &mut Budget) -> Result<End> {
        let mut mid = lo.value.midpoint(&hi.value, b)?;
        // Never feed a root as an endpoint to the variation count.
        while self.chain[0].eval(&mid, b)?.is_zero() {
            b.reserve(128)?;
            known.insert(mid.clone());
            mid = lo.value.midpoint(&mid, b)?;
        }
        self.endpoint(mid, b)
    }

    fn separate(
        &self,
        bound: Q,
        known: &mut BTreeSet<Q>,
        factors: &BTreeSet<Poly>,
        b: &mut Budget,
    ) -> Result<Vec<Boundary>> {
        let mut roots = Vec::new();
        let mut stack = vec![(self.endpoint(bound.neg(), b)?, self.endpoint(bound, b)?)];
        while let Some((lo, hi)) = stack.pop() {
            b.work(1)?;
            let count = lo
                .changes
                .checked_sub(hi.changes)
                .ok_or(Error::Invariant("increasing Sturm variations"))?;
            if count == 0 {
                continue;
            }
            b.reserve(2 * size_of::<Boundary>())?;
            if count == 1 {
                roots.push(self.isolated(lo, hi, known, factors, b)?);
                continue;
            }
            let mid = self.split(&lo, &hi, known, b)?;
            stack.push((mid.clone(), hi));
            stack.push((lo, mid));
        }
        Ok(roots)
    }

    fn isolated(
        &self,
        mut lo: End,
        mut hi: End,
        known: &mut BTreeSet<Q>,
        factors: &BTreeSet<Poly>,
        b: &mut Budget,
    ) -> Result<Boundary> {
        use std::ops::Bound::Excluded;
        // Move both sides inwards. Strict gaps leave a rational sample
        // between any two neighboring boxes, even at very close roots.
        let (mut moved_left, mut moved_right) = (false, false);
        while !moved_left || !moved_right {
            if let Some(q) = known
                .range((Excluded(&lo.value), Excluded(&hi.value)))
                .next()
            {
                return Ok(Boundary::Exact(q.clone()));
            }
            let mid = self.split(&lo, &hi, known, b)?;
            if lo.changes == mid.changes {
                lo = mid;
                moved_left = true;
            } else {
                hi = mid;
                moved_right = true;
            }
        }
        if let Some(q) = known
            .range((Excluded(&lo.value), Excluded(&hi.value)))
            .next()
        {
            return Ok(Boundary::Exact(q.clone()));
        }
        let mut polynomial = &self.chain[0];
        for factor in factors {
            if factor.degree() < polynomial.degree()
                && factor.eval(&lo.value, b)?.sign() != factor.eval(&hi.value, b)?.sign()
            {
                polynomial = factor;
            }
        }
        Ok(Boundary::Isolated {
            lower: lo.value,
            upper: hi.value,
            polynomial: polynomial.clone(),
        })
    }
}
