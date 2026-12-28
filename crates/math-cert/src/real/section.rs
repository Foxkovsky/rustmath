//! Prove that a projection of the original system is exact. Affine
//! spaces use a checked rank witness. Rational graphs bind one coordinate
//! at a time and impose all equations on the full real line.

mod graph;

use super::{
    Decision, Goal, Limits, Meter, Program, Result, VERSION, Witness, analysis,
    arithmetic::{P, constant, rational},
    basis::{Line, SignDomain},
    bounds,
    expression::Scalar,
    table,
};
use crate::{CertError, ExactRat as Q, linear};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Task {
    Real { goal: Goal },
    Bounds,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    pub system: linear::Request,
    pub assumptions: Vec<Program>,
    pub task: Task,
    pub inputs: Vec<Program>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Claim {
    Real { decision: Decision },
    Bounds { range: bounds::Claim },
}

/// Side of an original equality that names the variable being defined.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Side {
    Left,
    Right,
}

/// A projection recipe identifies original rows, never computed coefficients.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Binding {
    /// Zero-based row of the root system. A single equality has row zero.
    Explicit { row: usize, target: Side },
    /// Eliminate one coordinate using jointly affine rows.
    Linear { column: usize, rows: Vec<usize> },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Projection {
    Affine {
        space: linear::Report,
        rank: linear::Witness,
    },
    Graph {
        coordinate: usize,
        bindings: Vec<Binding>,
    },
}

/// Recomputed coefficients, constant first. Only the joint domain licenses
/// evaluation. A component can have holes invisible in this quotient.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Coordinate {
    pub numerator: Vec<String>,
    pub denominator: Vec<String>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Certificate {
    pub version: u32,
    pub request: Request,
    pub projection: Projection,
    pub witness: Witness,
    pub claim: Claim,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Outcome {
    Real(super::Report),
    Bounds(bounds::Report),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Report {
    /// Projected original coordinate. A singleton or empty set uses column zero.
    pub coordinate: usize,
    /// Points of the original system, before the caller's extra premises.
    pub domain: Vec<bool>,
    /// Coordinates in caller order for a rational graph. Affine coefficients
    /// are already available from the independently checked rank proof.
    pub graph: Option<Vec<Coordinate>>,
    /// Recomputed on the full section, indexed by that coordinate.
    pub outcome: Outcome,
}

pub fn decode(json: &str) -> Result<Certificate> {
    crate::program::decode(json, "invalid_section_certificate")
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
    let line = Line::check(&proof.witness, &mut m)?;
    let system = &expected.system;
    let (coordinate, axis, graph) = match &proof.projection {
        Projection::Affine { space, rank } => {
            let free = linear::verify_components(system, space, rank, &mut m)?;
            let coordinate = match free.as_slice() {
                [] => 0,
                [j] => *j,
                _ => return Err(CertError::InvalidTargetArity),
            };
            (
                coordinate,
                Axis::checked(&system.variables, space, &mut m)?,
                None,
            )
        }
        Projection::Graph {
            coordinate,
            bindings,
        } => {
            let (axis, values) = graph::check(system, *coordinate, bindings, &line, &mut m)?;
            (*coordinate, axis, Some(values))
        }
    };
    let domain = axis.mask(&line, &mut m)?;
    let outcome = check_goal(proof, &axis, &line, &mut m)?;
    Ok(Report {
        coordinate,
        domain,
        graph,
        outcome,
    })
}

fn check_goal(
    proof: &Certificate,
    axis: &Axis<'_>,
    line: &Line,
    m: &mut Meter<'_>,
) -> Result<Outcome> {
    let expected = &proof.request;
    let inputs = expected.inputs.as_slice();
    let premises = &expected.assumptions;
    let outcome = match (expected.task, &proof.claim) {
        (Task::Real { goal }, Claim::Real { decision }) => {
            if goal == Goal::Derivative {
                return Err(CertError::UnsupportedRoute);
            }
            let report = table::evaluate(goal, inputs, premises, axis, line, m)?;
            if *decision != report.decision {
                return Err(CertError::ConclusionMismatch);
            }
            Outcome::Real(report)
        }
        (Task::Bounds, Claim::Bounds { range }) => {
            let [input] = inputs else {
                return Err(CertError::InvalidTargetArity);
            };
            let table = analysis::on_axis(input, premises, axis, line, m)?;
            Outcome::Bounds(bounds::check(table, &proof.witness, range, m)?)
        }
        _ => return Err(CertError::RouteMismatch),
    };
    Ok(outcome)
}

pub(super) enum Extent {
    Line,
    Point(Q),
    Empty,
}

pub(super) enum Axis<'a> {
    Free(&'a str),
    Graph {
        values: BTreeMap<&'a str, Scalar>,
        valid: Vec<bool>,
    },
    Affine {
        values: BTreeMap<&'a str, P>,
        extent: Extent,
    },
}

impl<'a> Axis<'a> {
    /// Use the validated origin and direction at every occurrence of each
    /// variable, including inside the premises. A contradiction still requires
    /// well-formed programs and a complete binding of every name.
    fn checked(names: &'a [String], space: &linear::Report, m: &mut Meter<'_>) -> Result<Self> {
        m.pay(names.len(), names.len().saturating_mul(128))?;
        let mut values = BTreeMap::new();
        let extent = match space {
            linear::Report::Empty => {
                for name in names {
                    values.insert(name.as_str(), vec![]);
                }
                Extent::Empty
            }
            linear::Report::Affine { origin, directions } => {
                for (i, (name, p)) in names.iter().zip(origin).enumerate() {
                    let a = rational(p, m)?;
                    let b = match directions.first() {
                        None => Q::zero(),
                        Some(v) => rational(&v[i], m)?,
                    };
                    let poly = if b.is_zero() { constant(a) } else { vec![a, b] };
                    m.coefficients(poly.len())?;
                    values.insert(name.as_str(), poly);
                }
                if directions.is_empty() {
                    Extent::Point(rational(&origin[0], m)?)
                } else {
                    Extent::Line
                }
            }
        };
        Ok(Self::Affine { values, extent })
    }

    pub(super) fn coordinate(
        &self,
        name: &str,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Scalar> {
        match self {
            Self::Free(var) if *var == name => Ok(Scalar::new(vec![Q::zero(), Q::one()], line)),
            Self::Graph { values, .. } => {
                m.pay(name.len(), 0)?;
                values
                    .get(name)
                    .ok_or(CertError::InvalidTargetArity)?
                    .duplicate(m)
            }
            Self::Affine { values, .. } => {
                m.pay(name.len(), 0)?;
                let p = values.get(name).ok_or(CertError::InvalidTargetArity)?;
                m.coefficients(p.len())?;
                for q in p {
                    m.pay(
                        1,
                        usize::try_from(q.width().div_ceil(8)).unwrap_or(usize::MAX),
                    )?;
                }
                Ok(Scalar::new(p.clone(), line))
            }
            _ => {
                m.pay(name.len(), name.len())?;
                Err(CertError::UnboundVariable(name.to_owned()))
            }
        }
    }

    /// The extra coordinate filter is applied outside all original
    /// predicates. Substituting x₀ = p₀ inside this filter would turn a
    /// singleton into an entire line.
    pub(super) fn mask(&self, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Vec<bool>> {
        m.pay(line.len(), line.len())?;
        Ok(match self {
            Self::Graph { valid, .. } => valid.clone(),
            Self::Affine {
                extent: Extent::Empty,
                ..
            } => vec![false; line.len()],
            Self::Affine {
                extent: Extent::Point(p),
                ..
            } => {
                let signs = line.signs(&[p.neg(), Q::one()], m)?;
                signs.into_iter().map(|s| s == 0).collect()
            }
            _ => vec![true; line.len()],
        })
    }
}
