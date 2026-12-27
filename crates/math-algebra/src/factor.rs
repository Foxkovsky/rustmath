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

impl Poly {
    /// Monic square-free components grouped by exact multiplicity over Q.
    /// The product with these powers recovers the monic part of the input.
    /// A constant has no such components.
    pub fn square_free_layers(&self, b: &mut Budget) -> Result<Vec<(Self, usize)>> {
        b.check()?;
        if self.is_zero() {
            return Err(Error::Unsupported("zero has no square-free decomposition"));
        }
        let monic = self.monic(b)?;
        let mut repeated = monic.gcd(&monic.derivative(b)?, b)?;
        let mut present = monic.exact_div(&repeated, b)?;
        let mut layers = Vec::new();
        let mut multiplicity = 1;
        // At entry, present contains each factor whose multiplicity
        // is at least this index. The gcd retains only larger powers.
        while !present.is_one() {
            b.work(1)?;
            let higher = if repeated.is_one() {
                Self::one()
            } else {
                present.gcd(&repeated, b)?
            };
            let layer = present.exact_div(&higher, b)?;
            if !layer.is_one() {
                b.reserve(size_of::<(Self, usize)>())?;
                layers.push((layer, multiplicity));
            }
            repeated = repeated.exact_div(&higher, b)?;
            present = higher;
            multiplicity += 1;
        }
        Ok(layers)
    }

    /// Polynomial square root over Q with nonnegative leading coefficient.
    /// Polynomial identity alone does not choose a pointwise square-root branch.
    pub fn exact_sqrt(&self, b: &mut Budget) -> Result<Option<Self>> {
        b.check()?;
        let Some(lead) = self.leading() else {
            return Ok(Some(Self::zero()));
        };
        if self.degree().is_some_and(|n| !n.is_multiple_of(2)) {
            return Ok(None);
        }
        let Some(root) = lead.exact_sqrt(b)? else {
            return Ok(None);
        };
        let mut out = Self::constant(root);
        for (layer, multiplicity) in self.square_free_layers(b)? {
            if multiplicity % 2 != 0 {
                return Ok(None);
            }
            out = out.mul(&layer.pow((multiplicity / 2) as u64, b)?, b)?;
        }
        if out.mul(&out, b)? != *self {
            return Err(Error::Invariant("failed square reconstruction"));
        }
        Ok(Some(out))
    }
}
