//! Split every rational linear factor in one isolation pass.

use crate::{Boundary, Error, Partition, Poly, Q, Result};
use math_kernel::Budget;

/// For nonzero input p, p = cofactor ∏ (x - root)^multiplicity.
/// The factors are distinct, in increasing order and have positive
/// multiplicity. The cofactor has no rational roots and retains the
/// original leading coefficient. It can still split over the rationals.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RationalFactors {
    pub roots: Vec<(Q, usize)>,
    pub cofactor: Poly,
}

impl Poly {
    pub fn split_rational(&self, b: &mut Budget) -> Result<RationalFactors> {
        b.check()?;
        if self.is_zero() {
            return Err(Error::Unsupported(
                "every rational is a zero of the zero polynomial",
            ));
        }
        let mut roots = Vec::new();
        let mut cofactor = self.clone();
        let mut zeros = 0;
        for q in self.coefficients() {
            b.work(1)?;
            if !q.is_zero() {
                break;
            }
            zeros += 1;
        }
        if zeros != 0 {
            let tail = &self.coefficients()[zeros..];
            b.reserve(tail.len().saturating_mul(2 * size_of::<Q>()))?;
            cofactor = Self::from_coefficients(tail.to_vec());
        }
        let distinct = cofactor.distinct_rational(b)?;
        b.reserve((distinct.len() + 1).saturating_mul(size_of::<(Q, usize)>()))?;
        for q in distinct {
            if zeros > 0 && q.sign().is_gt() {
                roots.push((Q::zero(), zeros));
                zeros = 0;
            }
            let mut multiplicity = 0;
            while let Some(quotient) = cofactor.divide_linear(&q, b)? {
                cofactor = quotient;
                multiplicity += 1;
            }
            if multiplicity == 0 {
                return Err(Error::Invariant(
                    "nonroot returned by rational reconstruction",
                ));
            }
            roots.push((q, multiplicity));
        }
        if zeros > 0 {
            roots.push((Q::zero(), zeros));
        }
        Ok(RationalFactors { roots, cofactor })
    }

    fn distinct_rational(&self, b: &mut Budget) -> Result<Vec<Q>> {
        if self.degree() <= Some(2) {
            let mut roots = std::collections::BTreeSet::new();
            crate::real::known_roots(self, &mut roots, b)?;
            return Ok(roots.into_iter().collect());
        }
        let partition = Partition::isolate([self], b)?;
        b.reserve(partition.roots.len().saturating_mul(size_of::<Q>()))?;
        Ok(partition
            .roots
            .into_iter()
            .filter_map(|boundary| match boundary {
                Boundary::Exact(q) => Some(q),
                Boundary::Isolated { .. } => None,
            })
            .collect())
    }

    /// Synthetic division. A failed divisibility test leaves the input intact.
    pub(crate) fn divide_linear(&self, q: &Q, b: &mut Budget) -> Result<Option<Self>> {
        if self.is_constant() {
            return Ok(None);
        }
        let Some((lead, tail)) = self.coefficients().split_last() else {
            return Err(Error::Invariant(
                "nonconstant polynomial without coefficients",
            ));
        };
        b.reserve(tail.len().saturating_mul(2 * size_of::<Q>()))?;
        let mut reversed = Vec::with_capacity(tail.len());
        let mut carry = lead.clone();
        for coefficient in tail.iter().rev() {
            let next = carry.mul(q, b)?.add(coefficient, b)?;
            reversed.push(carry);
            carry = next;
        }
        if carry.is_zero() {
            reversed.reverse();
            Ok(Some(Self::from_coefficients(reversed)))
        } else {
            Ok(None)
        }
    }
}
