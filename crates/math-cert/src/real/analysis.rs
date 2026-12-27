//! One partition for a rational function, its derivative and its premises.
//!
//! Replay keeps the original exclusions, then derives a unique reduced
//! extension on the full line. A function with no intrinsic domain has
//! no such extension. Caller premises never change the derivative.

use super::{
    Goal, Limits, Meter, Order, Program, Request, Result, VERSION, Witness,
    arithmetic::P,
    basis::{Line, SignDomain},
    expression,
    section::Axis,
    table::{admitted, order},
};
use crate::{CertError, ExactRat as Q, poly_q};
use serde::{Deserialize, Serialize};

/// Increasing degree order. The zero polynomial is the empty array.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Extension {
    pub numerator: Vec<String>,
    /// Monic and coprime to the numerator.
    pub denominator: Vec<String>,
    /// The quotient on division, giving the polynomial at infinity.
    pub polynomial_part: Vec<String>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Cell {
    /// Every supplied premise is true on this cell.
    pub admitted: bool,
    /// Unavailable only where the original expression is undefined.
    pub sign: Order,
    /// On the original domain, before imposing premises.
    pub derivative: Order,
    /// Sign of the reduced denominator. Zero indicates an intrinsic pole.
    pub denominator: Order,
}

impl Cell {
    pub fn defined(self) -> bool {
        self.sign != Order::Unavailable
    }
    pub fn in_domain(self) -> bool {
        self.admitted && self.defined()
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Report {
    pub extension: Option<Extension>,
    /// Even indices are open intervals. Odd index 2k+1 is witness point k.
    pub cells: Vec<Cell>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Certificate {
    pub version: u32,
    pub request: Request,
    pub witness: Witness,
    pub report: Report,
}

pub fn decode(json: &str) -> Result<Certificate> {
    crate::program::decode(json, "invalid_analysis_certificate")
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
    if replay_with(expected, &proof.witness, limits, charge)? != proof.report {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

pub fn replay_with(
    request: &Request,
    witness: &Witness,
    limits: Limits,
    charge: &mut dyn FnMut(u64, usize) -> Result<()>,
) -> Result<Report> {
    let mut m = Meter {
        limit: limits,
        external: charge,
    };
    let (cells, function) = table(request, witness, &mut m)?;
    let extension = match function {
        Some(f) => Some(Extension {
            numerator: encode(&f.a, &mut m)?,
            denominator: encode(&f.b, &mut m)?,
            polynomial_part: encode(&f.part, &mut m)?,
        }),
        None => None,
    };
    Ok(Report { extension, cells })
}

pub(super) struct Reduced {
    pub a: P,
    pub b: P,
    pub part: P,
}

pub(super) fn table(
    request: &Request,
    witness: &Witness,
    m: &mut Meter<'_>,
) -> Result<(Vec<Cell>, Option<Reduced>)> {
    let [input] = request.inputs.as_slice() else {
        return Err(CertError::InvalidTargetArity);
    };
    if request.goal != Goal::Sign || request.variable.is_empty() {
        return Err(CertError::ProblemConclusionMismatch);
    }
    m.pay(request.variable.len(), 0)?;
    on_axis(
        input,
        &request.assumptions,
        &Axis::Free(&request.variable),
        witness,
        m,
    )
}

pub(super) fn on_axis(
    input: &Program,
    premises: &[Program],
    axis: &Axis<'_>,
    witness: &Witness,
    m: &mut Meter<'_>,
) -> Result<(Vec<Cell>, Option<Reduced>)> {
    let line = Line::check(witness, m)?;
    m.pay(line.len(), line.len().saturating_mul(size_of::<Cell>()))?;
    let allowed = admitted(premises, axis, &line, m)?;
    let (p, q, mut valid) = expression::rational_parts(input, axis, &line, m)?;
    for (ok, s) in valid.iter_mut().zip(line.signs(&q, m)?) {
        *ok &= s != 0;
    }
    let mut cells = allowed
        .into_iter()
        .map(|admitted| Cell {
            admitted,
            sign: Order::Unavailable,
            derivative: Order::Unavailable,
            denominator: Order::Unavailable,
        })
        .collect::<Vec<_>>();
    let extension = if valid.iter().any(|&ok| ok) {
        // A nonempty rational domain omits only a finite set of points.
        if valid.iter().step_by(2).any(|&ok| !ok) {
            return Err(CertError::CompletenessUnproved);
        }
        Some(derive(&p, &q, &line, &valid, &mut cells, m)?)
    } else {
        None
    };
    Ok((cells, extension))
}

fn reduce(p: &[Q], q: &[Q], m: &mut Meter<'_>) -> Result<(P, P)> {
    m.coefficients(p.len())?;
    m.coefficients(q.len())?;
    let g = m.gcd(p.to_vec(), q.to_vec())?;
    let (a, r) = m.divide(p, &g)?;
    let (d, s) = m.divide(q, &g)?;
    if !r.is_empty() || !s.is_empty() {
        return Err(CertError::CompletenessUnproved);
    }
    let scale = Q::one().checked_div(d.last().ok_or(CertError::NonCanonicalWitness)?, m.bits())?;
    m.coefficients(a.len())?;
    m.coefficients(d.len())?;
    Ok((
        poly_q::poly_scale(&scale, &a, m.bits())?,
        poly_q::poly_scale(&scale, &d, m.bits())?,
    ))
}

fn derive(
    p: &[Q],
    q: &[Q],
    line: &Line,
    valid: &[bool],
    cells: &mut [Cell],
    m: &mut Meter<'_>,
) -> Result<Reduced> {
    let (a, d) = reduce(p, q, m)?;
    let (part, _) = m.divide(&a, &d)?;
    // The squared denominator is strictly positive wherever defined.
    let u = m.quotient_numerator(&a, &d)?;
    let numerator = line.signs(&a, m)?;
    let denominator = line.signs(&d, m)?;
    let slope = line.signs(&u, m)?;
    for (i, c) in cells.iter_mut().enumerate() {
        c.denominator = order(Some(denominator[i]));
        if valid[i] {
            if denominator[i] == 0 {
                return Err(CertError::CompletenessUnproved);
            }
            c.sign = order(Some(numerator[i] * denominator[i]));
            c.derivative = order(Some(slope[i]));
        }
    }
    Ok(Reduced { a, b: d, part })
}

fn encode(p: &[Q], m: &mut Meter<'_>) -> Result<Vec<String>> {
    m.pay(p.len(), p.len().saturating_mul(size_of::<String>()))?;
    p.iter()
        .map(|q| {
            let s = q.canonical();
            m.pay(s.len(), s.len())?;
            Ok(s)
        })
        .collect()
}
