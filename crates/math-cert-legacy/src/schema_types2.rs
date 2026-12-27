//! Additional structured schema types for step-level Micro-TCB routes (#31-#44).

use serde::{Deserialize, Serialize};

use crate::rat::CertRat;

/// Elementary bidirectional polynomial equation transformation (`EqStepQ`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
pub enum EqStepOpSpec {
    /// Add polynomial `delta(x)` to both sides.
    AddPoly {
        /// Canonical ascending coefficients of `delta(x)`.
        delta: Vec<CertRat>,
    },
    /// Multiply both sides by a provably nonzero rational scalar `factor`.
    ScaleConst {
        /// Nonzero rational multiplier.
        factor: CertRat,
    },
}

/// Elementary bidirectional polynomial inequality transformation (`IneqStepQ`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
pub enum IneqStepOpSpec {
    /// Add polynomial `delta(x)` to both sides (preserves direction).
    AddPoly {
        /// Canonical ascending coefficients of `delta(x)`.
        delta: Vec<CertRat>,
    },
    /// Multiply both sides by nonzero `factor` (flips direction iff `factor < 0`).
    ScaleConst {
        /// Nonzero rational multiplier.
        factor: CertRat,
    },
}

/// Degenerate polynomial equation outcome (`PolyOutcomeQ`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PolyOutcomeKind {
    /// `lhs(x) - rhs(x) == 0` identically for all `x`.
    Identity,
    /// `lhs(x) - rhs(x) == c != 0` for all `x`.
    NoSolution,
}

/// Certified injective map over `Q` (`InjectiveStepQ`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "map", rename_all = "snake_case", deny_unknown_fields)]
pub enum InjectiveMapSpec {
    /// Nonzero affine map `x -> a * x + b` (`a != 0`).
    Affine {
        /// Nonzero slope `a`.
        a: CertRat,
        /// Intercept `b`.
        b: CertRat,
    },
    /// Real cubic map `x -> x^3` (globally injective over `Q` and `R`).
    Cube,
}

/// Symbolic differentiation step rule kind (`DerivStepQ`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DerivStepKind {
    /// `(f + g)' = f' + g'`.
    SumRule,
    /// `(f * g)' = f' * g + f * g'`.
    ProductRule,
    /// `(f o g)' = (f' o g) * g'`.
    ChainRule,
}

/// Forward-implication step kind (`ImplicationStepQ`, sound-only).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
pub enum ImplicationOpSpec {
    /// Square both sides: `L = R => L^2 = R^2`.
    SquareBothSides,
    /// Multiply both sides by polynomial `factor(x)`: `L = R => factor*L = factor*R`.
    MultiplyPoly {
        /// Canonical ascending coefficients of multiplier polynomial.
        factor: Vec<CertRat>,
    },
}
