//! Verify F(t,Y) = c(t) ∏ (v(t)Y - u(t))^m by coefficient equality.
//! A vanishing v removes only its own root because gcd(u,v) is a unit.
use super::{Axis, CertError, Evaluator, Line, Meter, Op, Q, Result, Scalar, SignDomain};
use crate::real::{
    arithmetic::{P, polynomial, rational},
    section::Split,
};

#[derive(Clone, Copy)]
pub(super) struct Pick<'a> {
    pub split: &'a Split,
    pub index: usize,
}

struct Pair {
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

    fn exclude(&self, r: &Self, valid: &mut [bool], line: &Line, m: &mut Meter<'_>) -> Result<()> {
        let a = m.product(&self.u, &r.v)?;
        let b = m.product(&self.v, &r.u)?;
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

fn identity(coeff: &[Scalar], split: &Split, k: &Pair, m: &mut Meter<'_>) -> Result<Vec<Pair>> {
    let n = coeff.len();
    let mut degree = 0;
    m.pay(n, n.saturating_mul(size_of::<Pair>() + size_of::<P>()))?;
    let mut pairs = Vec::with_capacity(n);
    let mut product = Vec::with_capacity(n);
    product.push(k.u.clone());
    for fact in &split.factors {
        degree = usize::saturating_add(degree, fact.multiplicity);
        if fact.multiplicity == 0 || degree >= n || k.u.is_empty() {
            return Err(CertError::InvalidTargetArity);
        }
        let pair = Pair::read(&fact.numerator, &fact.denominator, m)?;
        for _ in 0..fact.multiplicity {
            pair.extend(&mut product, m)?;
        }
        pairs.push(pair);
    }
    for (i, c) in coeff.iter().enumerate() {
        let (p, q) = c.parts();
        let g = product.get(i).map_or(&[][..], Vec::as_slice);
        if m.product(p, &k.v)? != m.product(q, g)? {
            return Err(CertError::ConclusionMismatch);
        }
    }
    Ok(pairs)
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
    let pairs = identity(&coeff, pick.split, &k, m)?;
    // The witness cannot introduce a new hole by rescaling the product.
    for (s, ok) in line.signs(&k.v, m)?.into_iter().zip(&valid) {
        if *ok && s == 0 {
            return Err(CertError::ConclusionMismatch);
        }
    }
    let fibers = line.common_points(&k.u, &valid, m)?;
    if pairs.is_empty() {
        valid.fill(false);
        return Ok((Scalar::checked(vec![], vec![Q::one()], valid), fibers));
    }
    keep_nonzero(&k.u, &mut valid, line, m)?;
    let chosen = pairs.get(pick.index).ok_or(CertError::InvalidTargetArity)?;
    for prior in &pairs[..pick.index] {
        chosen.exclude(prior, &mut valid, line, m)?;
    }
    let Pair { u, v } = pairs
        .into_iter()
        .nth(pick.index)
        .ok_or(CertError::InvalidTargetArity)?;
    Ok((Scalar::checked(u, v, valid), fibers))
}
