//! Sharp global bounds for a rational function on a restricted real domain.
//!
//! Only the two bounds are proposed. Replay derives every attaining cell
//! from the same complete partition that certifies the derivative signs.

use super::{
    Limits, Meter, Order, Point, Request, Result, VERSION, Witness,
    analysis::{self, Cell, Reduced},
    image::Selected,
};
use crate::{CertError, ExactRat as Q};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Limit {
    Unbounded,
    Finite { value: Point },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Claim {
    Empty,
    Nonempty { infimum: Limit, supremum: Limit },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Certificate {
    pub version: u32,
    pub request: Request,
    pub witness: Witness,
    pub claim: Claim,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Report {
    pub cells: Vec<Cell>,
    /// All attaining cell indices, in increasing order.
    pub minima: Vec<usize>,
    pub maxima: Vec<usize>,
}

pub fn decode(json: &str) -> Result<Certificate> {
    crate::program::decode(json, "invalid_bounds_certificate")
}

pub fn verify(expected: &Request, proof: &Certificate, limits: Limits) -> Result<Report> {
    verify_with(expected, proof, limits, &mut |_, _| Ok(()))
}

pub fn verify_with(
    expected: &Request,
    proof: &Certificate,
    limits: Limits,
    charge: &mut dyn FnMut(u64, usize) -> Result<()>,
) -> Result<Report> {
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
    let table = analysis::table(expected, &proof.witness, &mut m)?;
    check(table, &proof.witness, &proof.claim, &mut m)
}

pub(super) fn check(
    (cells, extension): (Vec<Cell>, Option<Reduced>),
    witness: &Witness,
    claim: &Claim,
    m: &mut Meter<'_>,
) -> Result<Report> {
    let any = cells.iter().any(|c| c.in_domain());
    let (minima, maxima) = match claim {
        Claim::Empty if !any => (vec![], vec![]),
        Claim::Nonempty { infimum, supremum } if any => {
            let f = extension.ok_or(CertError::CompletenessUnproved)?;
            let mut sides = [Side::new(infimum, -1, m)?, Side::new(supremum, 1, m)?];
            candidates(&cells, witness, &f, &mut sides, m)?;
            let [lower, upper] = sides;
            if !lower.tight || !upper.tight {
                return Err(CertError::ConclusionMismatch);
            }
            (lower.attained, upper.attained)
        }
        _ => return Err(CertError::ConclusionMismatch),
    };
    Ok(Report {
        cells,
        minima,
        maxima,
    })
}

struct Side {
    value: Option<Selected>,
    direction: i8,
    tight: bool,
    attained: Vec<usize>,
}

impl Side {
    fn new(limit: &Limit, direction: i8, m: &mut Meter<'_>) -> Result<Self> {
        let value = match limit {
            Limit::Finite { value } => Some(Selected::check(value, m)?),
            Limit::Unbounded => None,
        };
        Ok(Self {
            value,
            direction,
            tight: false,
            attained: vec![],
        })
    }
}

/// A pole or a polynomial tail diverges with the sign on its open cell.
fn diverges(sides: &mut [Side; 2], sign: Order) -> Result<()> {
    let edge = match sign {
        Order::Negative => &mut sides[0],
        Order::Positive => &mut sides[1],
        _ => return Err(CertError::CompletenessUnproved),
    };
    if edge.value.is_some() {
        return Err(CertError::ConclusionMismatch);
    }
    edge.tight = true;
    Ok(())
}

fn finite(
    sides: &mut [Side; 2],
    cell: Option<usize>,
    m: &mut Meter<'_>,
    mut compare: impl FnMut(&Selected, &mut Meter<'_>) -> Result<i8>,
) -> Result<()> {
    for edge in sides {
        let Some(y) = &edge.value else { continue };
        match compare(y, m)? * edge.direction {
            1 => return Err(CertError::ConclusionMismatch),
            0 => {
                edge.tight = true;
                if let Some(i) = cell {
                    m.pay(1, size_of::<usize>())?;
                    edge.attained.push(i);
                }
            }
            _ => {}
        }
    }
    Ok(())
}

fn constant(sides: &mut [Side; 2], p: &[Q], cell: Option<usize>, m: &mut Meter<'_>) -> Result<()> {
    finite(sides, cell, m, |y, m| {
        Selected::Rational(Q::zero()).compare(p, &[Q::one()], 1, y, m)
    })
}

/// On each open cell f is constant or strictly monotone. The latter
/// contributes only the two limits. Every admitted point contributes its
/// own value, including isolated points. A deleted point contributes a
/// limit only from an adjacent interval that belongs to the domain.
fn candidates(
    cells: &[Cell],
    w: &Witness,
    f: &Reduced,
    sides: &mut [Side; 2],
    m: &mut Meter<'_>,
) -> Result<()> {
    m.pay(cells.len(), 0)?;
    for (i, c) in cells.iter().enumerate() {
        if i % 2 == 0 {
            if !c.in_domain() {
                continue;
            }
            if c.derivative == Order::Zero {
                if f.b.len() != 1 || f.a.len() > 1 {
                    return Err(CertError::CompletenessUnproved);
                }
                constant(sides, &f.a, Some(i), m)?;
            } else if i == 0 || i + 1 == cells.len() {
                // Both tails in a single cell would have the same limit
                // (same finite part, or the same divergent sign). This is
                // impossible for a strictly monotone function on R.
                if cells.len() == 1 {
                    return Err(CertError::CompletenessUnproved);
                }
                if f.part.len() > 1 {
                    diverges(sides, c.sign)?;
                } else {
                    constant(sides, &f.part, None, m)?;
                }
            }
            continue;
        }
        let adjacent = [cells[i - 1], cells[i + 1]];
        if c.denominator == Order::Zero {
            for a in adjacent {
                if a.in_domain() {
                    diverges(sides, a.sign)?;
                }
            }
        } else if c.in_domain() || adjacent.iter().any(|a| a.in_domain()) {
            let x = Selected::check(&w.points[i / 2], m)?;
            let sign = match c.denominator {
                Order::Positive => 1,
                Order::Negative => -1,
                _ => return Err(CertError::CompletenessUnproved),
            };
            finite(sides, c.in_domain().then_some(i), m, |y, m| {
                x.compare(&f.a, &f.b, sign, y, m)
            })?;
        }
    }
    Ok(())
}
