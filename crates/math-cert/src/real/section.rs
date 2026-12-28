//! Prove that a projection of the original system is exact. Affine
//! spaces use a checked rank witness. Rational graphs bind individual
//! coordinates or a final affine block and impose every equation.

mod cover;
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

/// A projection recipe identifies original rows. Product evidence is local to each chart.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Binding {
    /// Zero-based row of the root system. A single equality has row zero.
    Explicit { row: usize, target: Side },
    /// Eliminate one coordinate using jointly affine rows.
    Linear { column: usize, rows: Vec<usize> },
    /// Use a complete product identity in one new coordinate.
    Polynomial { column: usize, row: usize },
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
    Plane {
        proof: Box<Plane>,
    },
}

/// In the order of the two source variables, t = x + shear*y.
/// The first combination produces a nonzero polynomial in t. Modulo
/// its square-free part, the second is (y-ordinate(t))^power. The
/// monic eliminant describes exactly the reduced image of the system.
/// Each combination is indexed by row, y power, then t power.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Plane {
    pub shear: i64,
    pub ordinate: Vec<String>,
    pub eliminant: Vec<String>,
    pub power: usize,
    pub eliminate: Vec<Vec<Vec<String>>>,
    pub recover: Vec<Vec<Vec<String>>>,
}

/// The two polynomials of one rational graph must be coprime. A pole
/// excludes only this graph at the indicated parameter.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Factor {
    pub numerator: Vec<String>,
    pub denominator: Vec<String>,
    pub multiplicity: usize,
}

/// A candidate identity. The coefficient includes any vertical content.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Split {
    pub coefficient: Coordinate,
    /// Factors v(t)y − u(t).
    pub factors: Vec<Factor>,
    /// Factors P(y)t − Q(y), each of degree at least two in y.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub reverse: Vec<Factor>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Choice {
    Fiber { value: String },
    Factor { index: usize },
    Reverse { index: usize },
}

/// Rational coefficients, constant first. Only the joint domain licenses
/// evaluation. A component can have holes invisible in this quotient.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Coordinate {
    pub numerator: Vec<String>,
    pub denominator: Vec<String>,
}

/// A polynomial left multiplier for the last jointly affine rows.
/// Columns to solve follow the original order of all unbound variables.
/// Each entry is an ascending list of rational coefficients. The empty
/// list is zero. At each exceptional parameter, `free` chooses the
/// original variable that parametrizes the next chart.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Block {
    pub rows: Vec<usize>,
    pub left: Vec<Vec<Vec<String>>>,
    pub free: Vec<usize>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Certificate {
    pub version: u32,
    pub request: Request,
    pub projection: Projection,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub splits: Vec<Split>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub block: Option<Block>,
    pub witness: Witness,
    pub claim: Claim,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub branches: Vec<Branch>,
}

/// One required continuation in breadth-first order. The root
/// chart is zero. Every additional chart has a unique earlier parent.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Branch {
    pub parent: usize,
    /// Binding index, or the length of the list for a terminal block.
    pub binding: usize,
    pub choice: Choice,
    /// Product witnesses for the new suffix only.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub splits: Vec<Split>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub block: Option<Block>,
    pub witness: Witness,
    pub claim: Claim,
}

impl Certificate {
    pub fn chart(&self, index: usize) -> Option<(&Witness, &Claim)> {
        if index == 0 {
            return Some((&self.witness, &self.claim));
        }
        self.branches.get(index - 1).map(|p| (&p.witness, &p.claim))
    }
}

/// A checked union of disjoint charts. A sign or solution set is indexed by
/// chart. The global decision and extreme sides are derived by replay.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Report {
    pub charts: Vec<Chart>,
    pub summary: Summary,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Summary {
    /// A counterexample cell belongs to this chart. Otherwise the chart
    /// provides a representative decision of the indicated kind.
    Real { decision: Decision, chart: usize },
    /// Indices of every chart tied for each global bound, including limits.
    /// Both lists are empty precisely when the objective domain is empty.
    Bounds {
        infimum: Vec<usize>,
        supremum: Vec<usize>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Outcome {
    Real(super::Report),
    Bounds(bounds::Report),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Chart {
    /// Index of the projected coordinate. A separating linear form
    /// uses both original variables and therefore carries no index.
    pub coordinate: Option<usize>,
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
    cover::verify(proof, &mut m)
}

/// Recover the free coordinate and the original affine space from the rank proof.
fn affine<'a>(
    system: &'a linear::Request,
    space: &linear::Report,
    rank: &linear::Witness,
    m: &mut Meter<'_>,
) -> Result<(usize, Axis<'a>)> {
    let free = linear::verify_components(system, space, rank, m)?;
    let coordinate = match free.as_slice() {
        [] => 0,
        [j] => *j,
        _ => return Err(CertError::InvalidTargetArity),
    };
    Ok((coordinate, Axis::checked(&system.variables, space, m)?))
}

fn check_goal(
    expected: &Request,
    witness: &Witness,
    claim: &Claim,
    axis: &Axis<'_>,
    line: &Line,
    m: &mut Meter<'_>,
) -> Result<Outcome> {
    let inputs = expected.inputs.as_slice();
    let premises = &expected.assumptions;
    let outcome = match (expected.task, claim) {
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
            Outcome::Bounds(bounds::check(table, witness, range, m)?)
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
