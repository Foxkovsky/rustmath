//! Check both graph orientations by equality in Q(t)[Y].
//! A vanishing v removes only its own root because gcd(u,v) is a unit.
use super::{Axis, CertError, Evaluator, Line, Meter, Op, Q, Result, Scalar, SignDomain};
use crate::real::{
    arithmetic::{P, constant, polynomial, rational},
    section::{Factor, Split},
};

#[derive(Clone, Copy)]
pub(super) struct Pick<'a> {
    pub split: &'a Split,
    pub index: usize,
    pub source: usize,
    pub reverse: bool,
}

pub(super) struct Pair {
    u: P,
    v: P,
}

impl Pair {
    fn read(n: &[String], d: &[String], m: &mut Meter<'_>) -> Result<Self> {
        m.coefficients(n.len())?;
        if n.last().is_some_and(|s| s == "0") {
            return Err(CertError::NonCanonicalWitness);
        }
        let u = n.iter().map(|q| rational(q, m)).collect::<Result<P>>()?;
        let v = polynomial(d, m)?;
        m.coefficients(u.len())?;
        m.coefficients(v.len())?;
        if m.gcd(u.clone(), v.clone())?.len() != 1 {
            return Err(CertError::NonCanonicalWitness);
        }
        Ok(Self { u, v })
    }

    fn factor(f: &Factor, m: &mut Meter<'_>) -> Result<Self> {
        Self::read(&f.numerator, &f.denominator, m)
    }

    fn width(&self) -> usize {
        self.u.len().max(self.v.len())
    }

    /// The coefficient of Y^j in P(Y)t−Q(Y) is P_j t−Q_j.
    fn extend_reverse(&self, c: &mut Vec<P>, m: &mut Meter<'_>) -> Result<()> {
        let n = c.len() + self.width() - 1;
        m.pay(n, n.saturating_mul(size_of::<P>()))?;
        let mut next = vec![P::new(); n];
        for j in 0..self.width() {
            m.pay(c.len(), 0)?;
            let p = self.v.get(j).cloned().map_or_else(P::new, constant);
            let q = self.u.get(j).cloned().map_or_else(P::new, constant);
            let x = m.product(&p, &[Q::zero(), Q::one()])?;
            let a = m.combine(&x, &q, true)?;
            for (i, k) in c.iter().enumerate() {
                let term = m.product(k, &a)?;
                next[i + j] = m.combine(&next[i + j], &term, false)?;
            }
        }
        *c = next;
        Ok(())
    }

    fn extend(&self, c: &mut Vec<P>, m: &mut Meter<'_>) -> Result<()> {
        m.coefficients(c.len() + 1)?;
        m.pay(c.len(), size_of::<P>())?;
        c.push(vec![]);
        for i in (0..c.len()).rev() {
            let l = if i == 0 {
                P::new()
            } else {
                m.product(&self.v, &c[i - 1])?
            };
            let r = m.product(&self.u, &c[i])?;
            c[i] = m.combine(&l, &r, true)?;
        }
        Ok(())
    }

    /// Homogenize numerator and denominator to the same degree in
    /// the supplied rational coordinate. Its own poles remain excluded.
    fn at(&self, (p, q): (&P, &P), m: &mut Meter<'_>) -> Result<Self> {
        let mut u = P::new();
        let mut v = P::new();
        let mut d = vec![Q::one()];
        for j in (0..self.width()).rev() {
            if j + 1 != self.width() {
                d = m.product(&d, q)?;
            }
            let mut add = |poly: &P, sum: &P| -> Result<P> {
                let x = m.product(sum, p)?;
                let Some(c) = poly.get(j) else {
                    return Ok(x);
                };
                let y = m.product(&d, &constant(c.clone()))?;
                m.combine(&x, &y, false)
            };
            u = add(&self.u, &u)?;
            v = add(&self.v, &v)?;
        }
        Ok(Self { u, v })
    }

    pub(super) fn variable() -> Self {
        Self {
            u: vec![Q::zero(), Q::one()],
            v: vec![Q::one()],
        }
    }
    pub(super) fn scalar(self, valid: Vec<bool>) -> Scalar {
        Scalar::checked(self.u, self.v, valid)
    }
    fn exclude(
        &self,
        (p, q): (&P, &P),
        valid: &mut [bool],
        line: &Line,
        m: &mut Meter<'_>,
    ) -> Result<()> {
        let a = m.product(p, &self.v)?;
        let b = m.product(q, &self.u)?;
        let diff = m.combine(&a, &b, true)?;
        if diff.is_empty() {
            return Err(CertError::NonCanonicalWitness);
        }
        keep_nonzero(&diff, valid, line, m)
    }
}

fn keep_nonzero(p: &P, valid: &mut [bool], line: &Line, m: &mut Meter<'_>) -> Result<()> {
    for (ok, sign) in valid.iter_mut().zip(line.signs(p, m)?) {
        *ok &= sign != 0;
    }
    Ok(())
}

/// The parent checks the entire product before any sibling can use it.
/// Every child inherits the immutable split and its exact prefix.
fn identity(coeff: &[Scalar], split: &Split, k: &Pair, m: &mut Meter<'_>) -> Result<Option<Pair>> {
    let n = coeff.len();
    let mut degree = 0usize;
    m.pay(n, n.saturating_mul(size_of::<P>()))?;
    m.coefficients(k.u.len())?;
    let mut product = Vec::with_capacity(n);
    product.push(k.u.clone());
    let mut first = None;
    for (reverse, factors) in [(false, &split.factors), (true, &split.reverse)] {
        for fact in factors {
            let pair = Pair::factor(fact, m)?;
            let d = if reverse { pair.width() - 1 } else { 1 };
            if reverse && d < 2 {
                return Err(CertError::NonCanonicalWitness);
            }
            degree = degree.saturating_add(d.saturating_mul(fact.multiplicity));
            if fact.multiplicity == 0 || degree >= n || k.u.is_empty() {
                return Err(CertError::InvalidTargetArity);
            }
            for _ in 0..fact.multiplicity {
                if reverse {
                    pair.extend_reverse(&mut product, m)?;
                } else {
                    pair.extend(&mut product, m)?;
                }
            }
            if !reverse && first.is_none() {
                first = Some(pair);
            }
        }
    }
    for (i, c) in coeff.iter().enumerate() {
        let (p, q) = c.parts();
        let g = product.get(i).map_or(&[][..], Vec::as_slice);
        if m.product(p, &k.v)? != m.product(q, g)? {
            return Err(CertError::ConclusionMismatch);
        }
    }
    Ok(first)
}

pub(super) fn solve(
    eval: &mut Evaluator<'_>,
    axis: &Axis<'_>,
    name: &str,
    row: [usize; 2],
    pick: Pick<'_>,
    m: &mut Meter<'_>,
) -> Result<(Scalar, Vec<Q>)> {
    let line = eval.line;
    let [l, r] = row;
    let table = eval.forms(&[row], name, axis, m)?;
    let get = |j: usize| table[j].as_ref().ok_or(CertError::InvalidTargetArity);
    let coeff = get(l)?.combine(Op::Subtract, get(r)?, line, m)?.0;
    if coeff.len() < 2 {
        return Err(CertError::InvalidTargetArity);
    }
    let mut valid = eval.known_domain(axis, m)?;
    for c in &coeff {
        c.require_defined(&mut valid, line, m)?;
    }
    let factor = &pick.split.coefficient;
    let k = Pair::read(&factor.numerator, &factor.denominator, m)?;
    let first = identity(&coeff, pick.split, &k, m)?;
    // The witness cannot introduce a new hole by rescaling the product.
    for (s, ok) in line.signs(&k.v, m)?.into_iter().zip(&valid) {
        if *ok && s == 0 {
            return Err(CertError::ConclusionMismatch);
        }
    }
    let fibers = line.common_points(&k.u, &valid, m)?;
    let Some(Pair { u, v }) = first else {
        valid.fill(false);
        return Ok((Scalar::checked(vec![], vec![Q::one()], valid), fibers));
    };
    keep_nonzero(&k.u, &mut valid, line, m)?;
    Ok((Scalar::checked(u, v, valid), fibers))
}

impl Pick<'_> {
    /// Calculate the preceding parameter from this new free coordinate.
    pub(super) fn rewind(
        &self,
        y: &Pair,
        valid: &mut [bool],
        line: &Line,
        m: &mut Meter<'_>,
    ) -> Result<Pair> {
        let f = self
            .split
            .reverse
            .get(self.index)
            .ok_or(CertError::IncompleteCasePartition)?;
        let x = Pair::factor(f, m)?.at((&y.u, &y.v), m)?;
        keep_nonzero(&x.v, valid, line, m)?;
        Ok(x)
    }

    /// The split belongs to a verified parent. On the new line only
    /// substitute its parameter, enforce this choice and exclude previous
    /// owners. All original rows are still replayed after substitution.
    pub(super) fn project(
        &self,
        x: &Scalar,
        turn: Option<Pair>,
        line: &Line,
        m: &mut Meter<'_>,
    ) -> Result<Scalar> {
        let t = x.parts();
        let c = &self.split.coefficient;
        let k = Pair::read(&c.numerator, &c.denominator, m)?.at(t, m)?;
        m.pay(line.len(), line.len())?;
        let mut valid = vec![true; line.len()];
        keep_nonzero(&k.u, &mut valid, line, m)?;
        keep_nonzero(&k.v, &mut valid, line, m)?;
        let (y, prior) = if let Some(y) = turn {
            for f in &self.split.reverse[..self.index] {
                Pair::factor(f, m)?
                    .at((&y.u, &y.v), m)?
                    .exclude(t, &mut valid, line, m)?;
            }
            (y, &self.split.factors[..])
        } else {
            let Some(f) = self.split.factors.get(self.index) else {
                // A coefficient can vanish only on exceptional fibers.
                valid.fill(false);
                return Ok(Scalar::checked(vec![], vec![Q::one()], valid));
            };
            (
                Pair::factor(f, m)?.at(t, m)?,
                &self.split.factors[..self.index],
            )
        };
        for f in prior {
            Pair::factor(f, m)?
                .at(t, m)?
                .exclude((&y.u, &y.v), &mut valid, line, m)?;
        }
        Ok(y.scalar(valid))
    }
}
