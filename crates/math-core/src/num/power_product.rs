//! Exact orientation of a positive product with rational exponents.
//!
//! Multiplying every exponent by the same positive number preserves the
//! comparison with one. Clear denominators and cancel a common factor before
//! raising anything to a power. A budget failure never supplies a direction.

use std::collections::BTreeMap;

use super::{Int, Rat};
use core::cmp::Ordering;

type Powers = BTreeMap<i64, Rat>;

fn primitive(powers: &Powers) -> Option<Powers> {
    if powers.keys().any(|&p| p < 2) {
        return None;
    }
    let lcm = Rat::common_denominator(powers.values())?;
    let mut common = Int::zero();
    let mut terms = BTreeMap::new();
    for (&base, exponent) in powers {
        if !exponent.is_zero() {
            let factor = lcm.checked_div_exact(&exponent.denom()).ok()??;
            let n = exponent.numer().checked_mul(&factor).ok()?;
            common = common.gcd(&n.abs());
            terms.insert(base, n);
        }
    }
    terms
        .into_iter()
        .map(|(base, n)| Some((base, Rat::from_int(n.checked_div_exact(&common).ok()??))))
        .collect()
}

fn direct(terms: &Powers) -> Option<Ordering> {
    let mut value = Rat::one();
    for (&base, e) in terms {
        let n = i32::try_from(e.numer().to_i64()?).ok()?;
        value = value
            .checked_mul(&Rat::from_i64(base).checked_pow(n).ok()?)
            .ok()?;
    }
    Some(value.cmp(&Rat::one()))
}

/// For a positive integer u, m = bit_len(u^k) − 1 gives
/// m ≤ k log₂(u) < m + 1. Negative weights reverse the bounds.
/// These small integer powers can certify a sign even when the full
/// numerator or denominator is too large to materialize.
fn bounded_log_sign(terms: &Powers) -> Option<Ordering> {
    for k in [1, 16, 256, 1024] {
        let (mut lower, mut upper) = (Int::zero(), Int::zero());
        for (&base, e) in terms {
            let p = Int::from_i64(base).checked_pow(k).ok()?;
            let m = i64::try_from(p.bit_len()).ok()? - 1;
            let n = e.numer();
            let floor = n.checked_mul(&Int::from_i64(m)).ok()?;
            let ceiling = if base.count_ones() == 1 {
                floor.clone()
            } else {
                floor.checked_add(&n).ok()?
            };
            let (lo, hi) = if n.is_negative() {
                (ceiling, floor)
            } else {
                (floor, ceiling)
            };
            lower = lower.checked_add(&lo).ok()?;
            upper = upper.checked_add(&hi).ok()?;
        }
        if lower.is_positive() {
            return Some(Ordering::Greater);
        }
        if upper.is_negative() {
            return Some(Ordering::Less);
        }
    }
    None
}

fn orientation(terms: &Powers) -> Option<Ordering> {
    if terms.is_empty() {
        return Some(Ordering::Equal);
    }
    if terms.values().all(Rat::is_positive) {
        return Some(Ordering::Greater);
    }
    if terms.values().all(Rat::is_negative) {
        return Some(Ordering::Less);
    }
    direct(terms).or_else(|| bounded_log_sign(terms))
}

/// Compare the product with one, including an empty product.
pub(crate) fn compare_to_one(powers: &Powers) -> Option<Ordering> {
    orientation(&primitive(powers)?)
}

/// A primitive integral exponent vector oriented towards a base greater than one.
/// The identity has no such base.
pub(crate) fn increasing_unit(powers: &Powers) -> Option<Powers> {
    let mut unit = primitive(powers)?;
    match orientation(&unit)? {
        Ordering::Equal => return None,
        Ordering::Less => {
            for e in unit.values_mut() {
                *e = e.neg_val();
            }
        }
        Ordering::Greater => {}
    }
    Some(unit)
}

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used)]
    use super::*;
    use core::cmp::Ordering::{Equal, Greater, Less};

    fn terms(pairs: &[(i64, i64)]) -> Powers {
        pairs.iter().map(|&(p, n)| (p, Rat::from_i64(n))).collect()
    }

    #[test]
    fn rational_common_factors_are_cleared_even_beyond_machine_integers() {
        let original = terms(&[(2, 1), (3, 700), (5, -350), (7, -250)]);
        let inverse = terms(&[(2, -1), (3, -700), (5, 350), (7, 250)]);
        let common = Rat::new(
            Int::from_i64(3).checked_pow(97).unwrap(),
            Int::from_i64(2).checked_pow(98).unwrap(),
        )
        .unwrap();
        let mut scaled = original.clone();
        scaled.insert(11, Rat::zero());
        for n in scaled.values_mut() {
            *n = n.checked_mul(&common).unwrap();
        }
        assert_eq!(compare_to_one(&scaled), Some(Less));
        assert_eq!(compare_to_one(&inverse), Some(Greater));
        assert_eq!(increasing_unit(&scaled), Some(inverse.clone()));
        assert_eq!(increasing_unit(&inverse), Some(inverse));
        assert_eq!(
            increasing_unit(&terms(&[(2, i64::MIN), (3, 1 << 62)])),
            Some(terms(&[(2, 2), (3, -1)]))
        );
    }

    #[test]
    fn the_identity_and_unbounded_exponents_have_no_invented_orientation() {
        for p in [Powers::new(), terms(&[(2, 0)]), terms(&[(4, 1), (2, -2)])] {
            assert_eq!(compare_to_one(&p), Some(Equal));
            assert!(increasing_unit(&p).is_none());
        }
        assert_eq!(
            compare_to_one(&terms(&[(3, 1_000_000), (2, -1_570_001)])),
            Some(Greater)
        );
        assert_eq!(
            compare_to_one(&terms(&[(3, -1_000_000), (2, 1_570_001)])),
            Some(Less)
        );
        // A very close convergent to log₂(3) exceeds both comparison budgets.
        assert_eq!(compare_to_one(&terms(&[(3, 190_537), (2, -301_994)])), None);
        for b in [-3, 0, 1] {
            assert!(compare_to_one(&terms(&[(b, 1)])).is_none());
        }
    }
}
