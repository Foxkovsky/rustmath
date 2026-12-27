//! Exact images of selected roots under partial rational functions.
//! Work in the quotient by a square-free defining polynomial. This
//! quotient can have zero divisors, even for an irrational input.

use crate::{
    Budget, ColumnBasis, Error, ExactReal, Fraction, Partition, Poly, Q, Reduction, Result,
    columns::charge,
};
use std::cmp::Ordering;

impl Fraction {
    /// Evaluate at one chosen real value. `None` denotes an excluded point,
    /// including a hole erased from the reduced numerator and denominator.
    pub fn value_at(&self, r: &ExactReal, b: &mut Budget) -> Result<Option<ExactReal>> {
        b.work(1)?;
        if let Some(q) = r.as_rational() {
            return self.value(q, b).map(|value| value.map(ExactReal::rational));
        }
        for g in self.guards() {
            if r.sign_of(g, b)?.is_eq() {
                return Ok(None);
            }
        }
        self.image_of_root(r, b)
    }

    /// The two-sided limit at a finite point before adding any assumptions.
    /// Returns `None` at a pole or for an expression with empty domain.
    /// The limit can exist even when `value_at` is undefined.
    pub fn finite_limit_at(&self, r: &ExactReal, b: &mut Budget) -> Result<Option<ExactReal>> {
        b.work(1)?;
        if self.nowhere() {
            return Ok(None);
        }
        if let Some(q) = r.as_rational() {
            return self
                .reduced_value(q, b)
                .map(|value| value.map(ExactReal::rational));
        }
        self.image_of_root(r, b)
    }

    fn image_of_root(&self, r: &ExactReal, b: &mut Budget) -> Result<Option<ExactReal>> {
        let d = self.denominator();
        if r.sign_of(d, b)?.is_eq() {
            return Ok(None);
        }
        let p = r
            .defining_polynomial()
            .ok_or(Error::Invariant("expected an isolated root"))?;
        // Remove exactly the components on which d is not invertible.
        // None contains the selected point. Recompute the inverse modulo
        // the smaller polynomial rather than reusing a scaled coefficient.
        let f = p.exact_div(&p.gcd(d, b)?, b)?;
        let (_, num) = self.numerator().div_rem(&f, b)?;
        let t = if d.is_one() {
            num
        } else {
            num.mul(&inverse(d, &f, b)?, b)?.div_rem(&f, b)?.1
        };
        if t.is_constant() {
            return Ok(Some(ExactReal::rational(t.coefficient(0))));
        }
        let h = relation(&t, &f, b)?;
        choose(r, &t, &h, b).map(Some)
    }
}

/// Extended Euclidean algorithm. Each coefficient satisfies c d ≡ r mod f.
fn inverse(d: &Poly, f: &Poly, b: &mut Budget) -> Result<Poly> {
    let (mut prev, mut r) = (f.clone(), d.div_rem(f, b)?.1);
    let (mut prev_c, mut c) = (Poly::zero(), Poly::one());
    while !r.is_zero() {
        let (q, next) = prev.div_rem(&r, b)?;
        prev = r;
        r = next;
        let next_c = prev_c.sub(&q.mul(&c, b)?, b)?;
        prev_c = c;
        c = next_c;
    }
    if !prev.is_constant() || prev.is_zero() {
        return Err(Error::Invariant("expected an invertible denominator"));
    }
    prev_c.scale(&Q::one().div(&prev.coefficient(0), b)?, b)
}

/// The first dependence of 1,t,...,t^k gives y^k - sum c_i y^i.
/// It annihilates the image on all surviving components at once.
fn relation(t: &Poly, f: &Poly, b: &mut Budget) -> Result<Poly> {
    let d = f.degree().ok_or(Error::Invariant("missing annihilator"))?;
    let mut basis = ColumnBasis::new(d, b)?;
    let mut power = Poly::one();
    for _ in 0..=d {
        charge(d, b)?;
        let mut v = power.coefficients().to_vec();
        v.resize(d, Q::zero());
        if let Reduction::Dependent { coefficients } = basis.push(&v, b)? {
            let mut relation = coefficients.iter().map(Q::neg).collect::<Vec<_>>();
            relation.push(Q::one());
            return Ok(Poly::from_coefficients(relation));
        }
        power = power.mul(t, b)?.div_rem(f, b)?.1;
    }
    Err(Error::Invariant("powers exceeded the quotient dimension"))
}

/// A real root of h may come from a different branch or even from a
/// complex conjugate pair. Compare the selected residue to rational cuts.
fn choose(r: &ExactReal, t: &Poly, h: &Poly, b: &mut Budget) -> Result<ExactReal> {
    let part = Partition::isolate([h], b)?;
    let mut remaining = part.roots.as_slice();
    while remaining.len() > 1 {
        let mid = remaining.len() / 2;
        let cut = remaining[mid - 1]
            .upper()
            .midpoint(remaining[mid].lower(), b)?;
        let difference = t.sub(&Poly::constant(cut.clone()), b)?;
        match r.sign_of(&difference, b)? {
            Ordering::Less => remaining = &remaining[..mid],
            Ordering::Greater => remaining = &remaining[mid..],
            Ordering::Equal => return Ok(ExactReal::rational(cut)),
        }
    }
    remaining
        .first()
        .ok_or(Error::Invariant("missing real image"))?
        .exact_value(b)
}
