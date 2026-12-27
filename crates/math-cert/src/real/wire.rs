//! Serializable evidence. Claims are reconstructed separately from input.
//! Programs use backward references, so decoding never needs recursive ASTs.

use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Mode {
    School,
    Programmable,
}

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

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Op {
    Add,
    Subtract,
    Negate,
    Multiply,
    Divide,
    Power,
    Sqrt,
    Root,
    Abs,
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    And,
    Or,
    Not,
    Implies,
    Equivalent,
    Element,
    Require,
    System,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Term {
    Number { decimal: String },
    Variable { name: String },
    Reals,
    Apply { op: Op, args: Vec<u32> },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Program {
    /// The last instruction is the root. All instructions must be reachable.
    pub terms: Vec<Term>,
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
