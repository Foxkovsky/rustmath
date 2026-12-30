//! Serializable evidence. Claims are reconstructed separately from input.
//! Programs use backward references, so decoding never needs recursive ASTs.

use serde::{Deserialize, Serialize};

use super::{Mode, Program};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Goal {
    /// Exact sign and domain of one scalar.
    Sign,
    /// Complete truth set of one predicate.
    Solve,
    /// Equal as partial functions or as three-valued predicates.
    Strict,
    /// Agree wherever both operands are defined. Requires nonempty intersection.
    Common,
    /// The right side has the source domain and equals the derivative
    /// of the left rational expression at each admitted point of it.
    Derivative,
    /// The two predicates have the same set of true points.
    Solutions,
    /// Each true point of the first predicate satisfies the second.
    Implies,
}

/// This schema is restricted to the real line with one named indeterminate.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    pub mode: Mode,
    pub variable: String,
    pub goal: Goal,
    pub inputs: Vec<Program>,
    pub assumptions: Vec<Program>,
}

/// Rationals in evidence are reduced signed decimal integers or n/d with
/// d greater than one. Coefficient arrays are in ascending degree order.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Point {
    Rational {
        value: String,
    },
    Isolated {
        lower: String,
        upper: String,
        polynomial: Vec<String>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Witness {
    pub basis: Vec<String>,
    pub points: Vec<Point>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub power_images: Vec<PowerImage>,
    /// Ordered root levels, including half-integer labels for gaps between rational powers.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub levels: Vec<String>,
    /// Candidates for affine slopes and ratios of powers of a common quadratic base.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub scales: Vec<String>,
    /// (p,k,q) proposes A^q = r^k B^p. Identity is implicit.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub power_relations: Vec<(i64, i64, u32)>,
    /// Proposed quadratic coefficients or positive bases, ordered by value tuple.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub quadratics: Vec<QuadraticHint>,
}

/// With no power this proposes a + b sqrt(d). With (p,q) it proposes
/// a positive base whose q-th power equals (a + b sqrt(d))^p.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct QuadraticHint {
    pub a: String,
    pub b: String,
    pub d: i64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub power: Option<(i64, u32)>,
}

/// A proposed projection S(t) | M(t^index) and cuts in the t coordinate.
/// Neither the projection nor the ordering of its roots is trusted.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PowerImage {
    pub index: u32,
    pub source: Vec<String>,
    pub image: Vec<String>,
    pub separators: Vec<String>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum State {
    Absent,
    Undefined,
    Defined,
    True,
    False,
}

impl State {
    pub fn is_defined(self) -> bool {
        matches!(self, Self::Defined | Self::True | Self::False)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Order {
    Unavailable,
    Negative,
    Zero,
    Positive,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Location {
    Interior { sample: String },
    Boundary { index: usize },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Cell {
    pub location: Location,
    pub admitted: bool,
    pub left: State,
    pub right: State,
    /// Sign of the difference for two scalar operands, or of the sole scalar.
    pub order: Order,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Decision {
    Established,
    Counterexample { cell: usize },
    InconsistentAssumptions,
    NoCommonDomain,
    EmptyDerivativeDomain,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Report {
    pub decision: Decision,
    /// Alternating open intervals and points. Index zero is the left ray.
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
