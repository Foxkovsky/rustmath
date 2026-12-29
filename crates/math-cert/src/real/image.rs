//! Independent point evaluation. The result is its own witness.
//!
//! The argument polynomial need not be irreducible. Never invert a
//! denominator modulo that polynomial or require equality at other roots.

use super::{
    Goal, Limits, Meter, Point, Result, VERSION,
    arithmetic::{Interval, P, constant, polynomial, rational, tarski},
    basis::SignDomain,
    expression::{Value, read},
    section::Axis,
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
    let axis = Axis::Free(&question.variable);
    let admitted = table::admitted(&question.assumptions, &axis, &x, &mut m)?;
    let Value::Scalar(scalar) = read(input, &axis, &x, &mut m, false)? else {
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
            let y = Selected::check(value, &mut m)?;
            return (x.compare(&a, &b, denom, &y, &mut m)? == 0)
                .then_some(())
                .ok_or(CertError::ConclusionMismatch);
        }
    }
    matches!(proof.report, Report::Undefined)
        .then_some(())
        .ok_or(CertError::ConclusionMismatch)
}

#[derive(Debug)]
pub(super) enum Selected {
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
    fn compare_rational_at(
        &self,
        index: usize,
        num: &[Q],
        den: &[Q],
        den_sign: i8,
        value: &Q,
        m: &mut Meter<'_>,
    ) -> Result<i8> {
        if index != 0 {
            return Err(CertError::InvalidTargetArity);
        }
        let scaled = m.product(den, &constant(value.clone()))?;
        let diff = m.combine(num, &scaled, true)?;
        Ok(self.sign(&diff, m)? * den_sign)
    }
}

impl Selected {
    pub(super) fn check(point: &Point, m: &mut Meter<'_>) -> Result<Self> {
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
                    || tarski(&p, None, Interval::Open(&lo, &hi), m)? != 1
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
            Self::Root { p, lo, hi } => match tarski(p, Some(h), Interval::Open(lo, hi), m)? {
                s @ -1..=1 => Ok(s as i8),
                _ => Err(CertError::CompletenessUnproved),
            },
        }
    }

    /// Sign of A(x)/B(x) − value, with the verified nonzero sign of B(x).
    pub(super) fn compare(
        &self,
        a: &[Q],
        b: &[Q],
        denom: i8,
        value: &Self,
        m: &mut Meter<'_>,
    ) -> Result<i8> {
        let mut compare = |q: &Q| -> Result<i8> {
            let qb = m.product(b, &constant(q.clone()))?;
            let diff = m.combine(a, &qb, true)?;
            Ok(self.sign(&diff, m)? * denom)
        };
        let (p, lo, hi) = match value {
            Self::Rational(q) => return compare(q),
            Self::Root { p, lo, hi } => (p, lo, hi),
        };
        if compare(lo)? <= 0 {
            return Ok(-1);
        }
        if compare(hi)? >= 0 {
            return Ok(1);
        }
        // Inside this box p has exactly one simple root. On its right
        // the sign is p(hi)'s sign, on its left the opposite sign.
        let linear;
        let modulus = match self {
            Self::Rational(q) => {
                linear = vec![q.neg(), Q::one()];
                &linear
            }
            Self::Root { p, .. } => p,
        };
        let test = homogeneous(p, a, b, modulus, m)?;
        let scale = if p.len() % 2 == 0 { denom } else { 1 };
        Ok(self.sign(&test, m)? * scale * m.eval(p, hi)?)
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

/// A caller-supplied description of the argument, before any algebraic
/// simplification. Only the polynomial can mention the formal symbol t.
#[derive(Clone, Debug)]
pub enum Argument {
    Rational(super::Program),
    SquareRoot {
        radicand: super::Program,
        negative: bool,
    },
    Root {
        polynomial: super::Program,
        lower: super::Program,
        upper: super::Program,
    },
}

/// Construct the expected argument without searching for a root. The
/// resulting descriptor must still pass isolation checks in `verify_with`.
pub fn describe_with(
    arg: &Argument,
    limits: Limits,
    charge: &mut dyn FnMut(u64, usize) -> Result<()>,
) -> Result<Point> {
    let mut m = Meter {
        limit: limits,
        external: charge,
    };
    let rational = |q: Q| Point::Rational {
        value: q.canonical(),
    };
    Ok(match arg {
        Argument::Rational(program) => rational(number(program, &mut m)?),
        Argument::SquareRoot { radicand, negative } => {
            let q = number(radicand, &mut m)?;
            if q.sign_i8() < 0 {
                return Err(CertError::NonCanonicalWitness);
            }
            if q.is_zero() {
                return Ok(rational(q));
            }
            let h = q.checked_add(&Q::one(), m.bits())?;
            let (lower, upper) = if *negative {
                (h.neg(), Q::zero())
            } else {
                (Q::zero(), h)
            };
            Point::Isolated {
                polynomial: vec![q.neg().canonical(), "0".into(), "1".into()],
                lower: lower.canonical(),
                upper: upper.canonical(),
            }
        }
        Argument::Root {
            polynomial,
            lower,
            upper,
        } => {
            let (p, _) = pair(polynomial, "t", &mut m)?;
            let lead = p
                .last()
                .filter(|_| p.len() > 1)
                .ok_or(CertError::NonCanonicalWitness)?;
            m.pay(p.len(), p.len().saturating_mul(size_of::<String>()))?;
            let polynomial = p
                .iter()
                .map(|x| {
                    let text = x.checked_div(lead, m.bits())?.canonical();
                    m.pay(text.len(), text.len())?;
                    Ok(text)
                })
                .collect::<Result<Vec<_>>>()?;
            Point::Isolated {
                polynomial,
                lower: number(lower, &mut m)?.canonical(),
                upper: number(upper, &mut m)?.canonical(),
            }
        }
    })
}

/// Restrict every divisor and every domain check to constants. In
/// particular, (t²-1)/(t-1) is not accepted as a polynomial description.
struct Formal;
impl SignDomain for Formal {
    fn len(&self) -> usize {
        1
    }
    fn signs(&self, p: &[Q], m: &mut Meter<'_>) -> Result<Vec<i8>> {
        m.pay(1, 1)?;
        match p {
            [] => Ok(vec![0]),
            [c] => Ok(vec![c.sign_i8()]),
            _ => Err(CertError::UnsupportedOperator),
        }
    }
    fn compare_rational_at(
        &self,
        _index: usize,
        _num: &[Q],
        _den: &[Q],
        _den_sign: i8,
        _value: &Q,
        _m: &mut Meter<'_>,
    ) -> Result<i8> {
        Err(CertError::UnsupportedOperator)
    }
}

fn number(program: &super::Program, m: &mut Meter<'_>) -> Result<Q> {
    let (a, b) = pair(program, "", m)?;
    if a.len() > 1 {
        return Err(CertError::UnsupportedOperator);
    }
    a.first()
        .cloned()
        .unwrap_or_else(Q::zero)
        .checked_div(&b, m.bits())
}

fn pair(program: &super::Program, var: &str, m: &mut Meter<'_>) -> Result<(P, Q)> {
    use super::{Op, Term};
    m.pay(program.terms.len(), 0)?;
    for term in &program.terms {
        match term {
            Term::Number { .. }
            | Term::Apply {
                op: Op::Add | Op::Subtract | Op::Negate | Op::Multiply | Op::Divide | Op::Power,
                ..
            } => {}
            Term::Variable { name } if !var.is_empty() && name == var => {}
            _ => return Err(CertError::UnsupportedOperator),
        }
    }
    let Value::Scalar(s) = read(program, &Axis::Free(var), &Formal, m, false)? else {
        return Err(CertError::UnsupportedOperator);
    };
    let Some((a, b)) = s.at_point()? else {
        return Err(CertError::NonCanonicalWitness);
    };
    let [denom] = b.as_slice() else {
        return Err(CertError::UnsupportedOperator);
    };
    Ok((a, denom.clone()))
}
