//! Shared value types for v1 proof-certificate claims and witnesses.

use serde::{Deserialize, Serialize};

use crate::rat::CertRat;

/// Base value domain for a certificate claim.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BaseSet {
    /// Rational numbers `Q`.
    Rationals,
    /// Real numbers `R`.
    Reals,
    /// Complex numbers `C`.
    Complex,
    /// Integers `Z`.
    Integers,
}

/// Requested completeness strength of a solution claim.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Completeness {
    /// Every listed answer belongs to the domain and satisfies the predicate.
    SoundOnly,
    /// Sound and complete: no admissible solution is missing.
    Complete,
}

/// Ordering predicate for polynomial inequality certificates.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CertRelOp {
    /// Strict less-than `<`.
    Lt,
    /// Non-strict less-or-equal `<=`.
    Le,
    /// Strict greater-than `>`.
    Gt,
    /// Non-strict greater-or-equal `>=`.
    Ge,
}

/// One lower or upper endpoint of a certified real/rational interval.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CertBound {
    /// Finite canonical rational endpoint, or `None` for `-inf` (lower) / `+inf` (upper).
    pub value: Option<CertRat>,
    /// True iff the endpoint is included (must be `false` when `value` is `None`).
    pub closed: bool,
}

/// One canonical non-empty interval `[lower, upper]` (or open/half-open/unbounded).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CertInterval {
    /// Lower bound.
    pub lower: CertBound,
    /// Upper bound.
    pub upper: CertBound,
}

/// Degenerate solution outcome when the leading coefficient `A(p) = 0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ParamDegenerateOutcome {
    /// Identity `0 * x + 0 = 0`: every value in the base set satisfies the equation.
    AllBaseSet,
    /// Contradiction `0 * x + c = 0` (`c != 0`): no solution exists.
    NoSolution,
}

/// One exceptional branch `param = param_value` of a parametric linear partition.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ParamExceptionalBranch {
    /// Rational parameter value where `A(param_value) = 0`.
    pub param_value: CertRat,
    /// Complete outcome at this degenerate parameter value.
    pub outcome: ParamDegenerateOutcome,
}

/// Minimal branch descriptor for parametric partition conformance checks.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BranchSpec {
    /// Guarded parameter symbol.
    pub param: String,
    /// True for `param = 0`, false for `param != 0`.
    pub equals_zero: bool,
}

/// Linear factor `(x - root)^multiplicity` in a split polynomial root-set witness.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RootFactor {
    /// Canonical rational root value.
    pub root: CertRat,
    /// Positive multiplicity (`>= 1`).
    pub multiplicity: u32,
}

/// Exact Gaussian rational `re + im * i` over `Q(i)`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CertComplex {
    /// Canonical rational real part.
    pub re: CertRat,
    /// Canonical rational imaginary part.
    pub im: CertRat,
}

/// Structured Gaussian rational arithmetic AST for `ComplexArithQ` certificates.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
pub enum CertComplexExpr {
    /// Constant `re + im * i`.
    Const {
        /// Canonical Gaussian rational constant.
        value: CertComplex,
    },
    /// Addition `left + right`.
    Add {
        /// Left operand.
        left: Box<Self>,
        /// Right operand.
        right: Box<Self>,
    },
    /// Subtraction `left - right`.
    Sub {
        /// Left operand.
        left: Box<Self>,
        /// Right operand.
        right: Box<Self>,
    },
    /// Multiplication `left * right`.
    Mul {
        /// Left operand.
        left: Box<Self>,
        /// Right operand.
        right: Box<Self>,
    },
    /// Negation `-inner`.
    Neg {
        /// Inner expression.
        inner: Box<Self>,
    },
    /// Complex conjugate `conj(inner)`.
    Conj {
        /// Inner expression.
        inner: Box<Self>,
    },
    /// Exact quotient `num / den` (`|den|^2 > 0`).
    Div {
        /// Numerator.
        num: Box<Self>,
        /// Nonzero denominator.
        den: Box<Self>,
    },
    /// Nonnegative integer power `base ^ exp`.
    Pow {
        /// Base expression.
        base: Box<Self>,
        /// Nonnegative integer exponent.
        exp: u32,
    },
}

/// Combinatorial operation kind for `CombinatoricsQ`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CombOp {
    /// Factorial `n!` (requires `k == 0`).
    Factorial,
    /// Binomial coefficient `C(n, k)` (requires `k <= n`).
    Choose,
    /// Falling permutation `P(n, k)` (requires `k <= n`).
    Perm,
}

/// Conic section family determined by exact discriminant `B^2 - 4*A*C`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ConicFamily {
    /// `B^2 - 4*A*C < 0`.
    EllipseOrCircle,
    /// `B^2 - 4*A*C = 0`.
    Parabola,
    /// `B^2 - 4*A*C > 0`.
    Hyperbola,
}

/// Exact rational coefficients of `a*x^2 + b*x*y + c*y^2 + d*x + e*y + f = 0`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ConicCoeffs {
    /// Coefficient of `x^2`.
    pub a: CertRat,
    /// Coefficient of `x*y`.
    pub b: CertRat,
    /// Coefficient of `y^2`.
    pub c: CertRat,
    /// Coefficient of `x`.
    pub d: CertRat,
    /// Coefficient of `y`.
    pub e: CertRat,
    /// Constant term.
    pub f: CertRat,
}

/// Single multivariate monomial `coeff * prod_j x_j^(exps[j])` over `Q[x_1, ..., x_m]`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MvTerm {
    /// Canonical rational coefficient.
    pub coeff: CertRat,
    /// Nonnegative integer exponents aligned with variable coordinates `0..m`.
    pub exps: Vec<u32>,
}

/// Exact rational unit-circle trigonometric identity kind (`TrigCircleQ`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TrigCircleOp {
    /// Double-angle identity `(c, s) -> (c^2 - s^2, 2*c*s)`.
    DoubleAngle,
    /// Angle-addition identity `(c1, s1), (c2, s2) -> (c1*c2 - s1*s2, s1*c2 + c1*s2)`.
    AngleAdd,
}

/// Invertible elementary matrix row operation (`MatrixRowStepQ`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
pub enum RowOpSpec {
    /// Swap rows `r1` and `r2`.
    Swap {
        /// First row index.
        r1: usize,
        /// Second row index.
        r2: usize,
    },
    /// Scale row `row` by a provably nonzero rational `factor`.
    Scale {
        /// Target row index.
        row: usize,
        /// Nonzero rational factor.
        factor: CertRat,
    },
    /// Add `factor * row[src]` to `row[dst]` (`src != dst`).
    AddMul {
        /// Source row index.
        src: usize,
        /// Destination row index (`!= src`).
        dst: usize,
        /// Rational multiplier.
        factor: CertRat,
    },
}

/// Polynomial function-analysis feature point classification (`FuncExtremaQ`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FuncFeatureKind {
    /// `p'(x0) = 0` and `p''(x0) > 0`.
    LocalMin,
    /// `p'(x0) = 0` and `p''(x0) < 0`.
    LocalMax,
    /// `p''(x0) = 0` and `p'''(x0) != 0`.
    Inflection,
}

/// Limit approach target for exact rational-function limits (`RatLimitQ`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum RatLimitTarget {
    /// Finite limit point `x -> x0`.
    Finite {
        /// Rational approach point `x0`.
        x0: CertRat,
    },
    /// Limit at infinity `x -> +/-inf`.
    Infinity,
}
