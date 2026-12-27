//! Independent point evaluation. The result is its own witness.
//!
//! The argument polynomial need not be irreducible. Never invert a
//! denominator modulo that polynomial or require equality at other roots.

use super::{
    Goal, Limits, Meter, Point, Result, VERSION,
    arithmetic::{P, constant, polynomial, rational, tarski},
    basis::SignDomain,
    expression::{Value, read},
    table,
};
use crate::{CertError, ExactRat as Q};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    /// A single scalar input with its variable, interpretation and assumptions.
    pub question: super::Request,
    pub argument: Point,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Report {
    OutsideAssumptions,
    Undefined,
    Value { value: Point },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Certificate {
    pub version: u32,
    pub request: Request,
    pub report: Report,
}

pub fn decode(json: &str) -> Result<Certificate> {
    crate::program::decode(json, "invalid_image_certificate")
}

pub fn verify(expected: &Request, proof: &Certificate, limits: Limits) -> Result<()> {
    verify_with(expected, proof, limits, &mut |_, _| Ok(()))
}

pub fn verify_with(
    expected: &Request,
    proof: &Certificate,
    limits: Limits,
    charge: &mut dyn FnMut(u64, usize) -> Result<()>,
) -> Result<()> {
    if proof.version != VERSION {
        return Err(CertError::UnsupportedVersion(proof.version));
    }
    if expected != &proof.request {
        return Err(CertError::ClaimMismatch);
    }
    let mut m = Meter {
        limit: limits,
        external: charge,
    };
    let question = &expected.question;
    let [input] = question.inputs.as_slice() else {
        return Err(CertError::InvalidTargetArity);
    };
    if question.variable.is_empty() || question.goal != Goal::Sign {
        return Err(CertError::ProblemConclusionMismatch);
    }
    m.pay(question.variable.len(), 0)?;
    let x = Selected::check(&expected.argument, &mut m)?;
    let admitted = table::admitted(question, &x, &mut m)?;
    let Value::Scalar(scalar) = read(input, &question.variable, &x, &mut m, false)? else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    let pair = scalar.at_point()?;
    if admitted.as_slice() == [false] {
        return matches!(proof.report, Report::OutsideAssumptions)
            .then_some(())
            .ok_or(CertError::ConclusionMismatch);
    }
    if let Some((a, b)) = pair {
        let denom = x.sign(&b, &mut m)?;
        if denom != 0 {
            let Report::Value { value } = &proof.report else {
                return Err(CertError::ConclusionMismatch);
            };
            return x.confirm(&a, &b, denom, Selected::check(value, &mut m)?, &mut m);
        }
    }
    matches!(proof.report, Report::Undefined)
        .then_some(())
        .ok_or(CertError::ConclusionMismatch)
}

#[derive(Debug)]
enum Selected {
    Rational(Q),
    Root { p: P, lo: Q, hi: Q },
}

impl SignDomain for Selected {
    fn len(&self) -> usize {
        1
    }
    fn signs(&self, p: &[Q], m: &mut Meter<'_>) -> Result<Vec<i8>> {
        m.pay(1, 1)?;
        Ok(vec![self.sign(p, m)?])
    }
}

impl Selected {
    fn check(point: &Point, m: &mut Meter<'_>) -> Result<Self> {
        match point {
            Point::Rational { value } => Ok(Self::Rational(rational(value, m)?)),
            Point::Isolated {
                polynomial: coefficients,
                lower,
                upper,
            } => {
                let p = polynomial(coefficients, m)?;
                let (lo, hi) = (rational(lower, m)?, rational(upper, m)?);
                if p.len() < 2
                    || lo >= hi
                    || m.eval(&p, &lo)? * m.eval(&p, &hi)? != -1
                    || tarski(&p, None, Some((&lo, &hi)), m)? != 1
                {
                    return Err(CertError::CompletenessUnproved);
                }
                Ok(Self::Root { p, lo, hi })
            }
        }
    }

    fn sign(&self, h: &[Q], m: &mut Meter<'_>) -> Result<i8> {
        if h.len() <= 1 {
            return Ok(h.first().map_or(0, Q::sign_i8));
        }
        match self {
            Self::Rational(q) => m.eval(h, q),
            Self::Root { p, lo, hi } => match tarski(p, Some(h), Some((lo, hi)), m)? {
                s @ -1..=1 => Ok(s as i8),
                _ => Err(CertError::CompletenessUnproved),
            },
        }
    }

    fn confirm(&self, a: &[Q], b: &[Q], denom: i8, value: Self, m: &mut Meter<'_>) -> Result<()> {
        // sign(a/b - q) = sign(a - bq) sign(b), even for b < 0.
        let mut compare = |q: Q| -> Result<i8> {
            let qb = m.product(b, &constant(q))?;
            let diff = m.combine(a, &qb, true)?;
            Ok(self.sign(&diff, m)? * denom)
        };
        match value {
            Self::Rational(q) if compare(q.clone())? == 0 => Ok(()),
            Self::Root { p, lo, hi } if compare(lo.clone())? == 1 && compare(hi.clone())? == -1 => {
                let linear;
                let modulus = match self {
                    Self::Rational(q) => {
                        linear = vec![q.neg(), Q::one()];
                        &linear
                    }
                    Self::Root { p, .. } => p,
                };
                let test = homogeneous(&p, a, b, modulus, m)?;
                if self.sign(&test, m)? != 0 {
                    return Err(CertError::ConclusionMismatch);
                }
                Ok(())
            }
            _ => Err(CertError::ConclusionMismatch),
        }
    }
}

/// Compute B^deg(h) h(A/B) by Horner, reducing degrees modulo the
/// argument polynomial. The final remainder need only vanish at x.
fn homogeneous(h: &[Q], a: &[Q], b: &[Q], modulus: &[Q], m: &mut Meter<'_>) -> Result<P> {
    let (lead, rest) = h.split_last().ok_or(CertError::NonCanonicalWitness)?;
    let mut total = constant(lead.clone());
    let mut d = constant(Q::one());
    let a = m.divide(a, modulus)?.1;
    let b = m.divide(b, modulus)?.1;
    for c in rest.iter().rev() {
        let next = m.product(&d, &b)?;
        d = m.divide(&next, modulus)?.1;
        let x = m.product(&total, &a)?;
        let term = m.product(&d, &constant(c.clone()))?;
        let sum = m.combine(&x, &term, false)?;
        total = m.divide(&sum, modulus)?.1;
    }
    Ok(total)
}
