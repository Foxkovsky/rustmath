//! Strict versioned schema and JSON duplicate-key guard for v1 certificates.

use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

use crate::CertError;
use crate::rat::CertRat;

/// Versioned certificate envelope with exact required fields (`version`, `claim`, `witness`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CertificateEnvelope {
    /// Protocol version; must equal `1`.
    pub version: u32,
    /// Structured claim independently matched against caller expectations.
    pub claim: Claim,
    /// Route-tagged witness checked without calling any solver.
    pub witness: Witness,
}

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

/// Structured univariate expression for the certificate language.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
pub enum CertExpr {
    /// Canonical rational constant `num / den`.
    Rat {
        /// Reduced rational value.
        value: CertRat,
    },
    /// Variable symbol.
    Var {
        /// Variable identifier.
        name: String,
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
    /// Nonnegative integer power `base ^ exp`.
    Pow {
        /// Base expression.
        base: Box<Self>,
        /// Nonnegative integer exponent.
        exp: u32,
    },
    /// Division `num / den` (tracks denominator domain exclusions).
    Div {
        /// Numerator expression.
        num: Box<Self>,
        /// Denominator expression.
        den: Box<Self>,
    },
    /// Equality predicate `lhs = rhs`.
    Eq {
        /// Left side.
        lhs: Box<Self>,
        /// Right side.
        rhs: Box<Self>,
    },
    /// Non-equality predicate `lhs != rhs`.
    Neq {
        /// Left side.
        lhs: Box<Self>,
        /// Right side.
        rhs: Box<Self>,
    },
    /// Ordering predicate `lhs rel rhs` (`<`, `<=`, `>`, `>=`).
    Ineq {
        /// Comparison operator.
        rel: CertRelOp,
        /// Left side.
        lhs: Box<Self>,
        /// Right side.
        rhs: Box<Self>,
    },
    /// Conjunction of equations forming a system.
    System {
        /// Ordered equation expressions.
        equations: Vec<Self>,
    },
}

/// Structured conclusion claimed by a certificate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Conclusion {
    /// Expression identity `lhs = rhs`.
    Identity {
        /// Left-hand expression.
        lhs: CertExpr,
        /// Right-hand expression.
        rhs: CertExpr,
    },
    /// Finite root set for an equation.
    RootSet {
        /// Listed rational roots.
        roots: Vec<CertRat>,
    },
    /// Unique rational solution vector aligned with `Claim::targets`.
    LinearSolution {
        /// Ordered solution coordinates matching `targets`.
        values: Vec<CertRat>,
    },
    /// Canonical disjoint coalesced solution intervals of an inequality.
    IntervalSet {
        /// Ordered disjoint intervals (empty vector for no solution).
        intervals: Vec<CertInterval>,
    },
    /// Claim that all values in the base set satisfy the problem.
    AllBaseSet,
    /// Parametric case split over branches.
    CaseSplit {
        /// Listed branch guards (`guard_var`, `is_zero`).
        branches: Vec<BranchSpec>,
    },
    /// Complete covering-partition solution of a parametric linear equation `A(p)*x + B(p) = 0`.
    ParametricLinear {
        /// Parameter symbol `p` (distinct from target `x`).
        param: String,
        /// Generic unique solution expression `N(p)/D(p)` valid when `A(p) != 0`.
        generic_root: CertExpr,
        /// Ordered exceptional branches at every root of `A(p)`.
        exceptional: Vec<ParamExceptionalBranch>,
    },
    /// Euclidean polynomial division `A(x) = B(x) * quotient(x) + remainder(x)` with `deg(R) < deg(B)`.
    PolyDivision {
        /// Quotient polynomial expression `Q(x)`.
        quotient: CertExpr,
        /// Remainder polynomial expression `R(x)`.
        remainder: CertExpr,
    },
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

/// Complete structured claim supplied independently by the caller and embedded in the envelope.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Claim {
    /// Original structured problem.
    pub problem: CertExpr,
    /// Ordered target variables (every variable in the problem/conclusion must be bound).
    pub targets: Vec<String>,
    /// Underlying value set.
    pub base_set: BaseSet,
    /// Required list of explicit domain restrictions (may be empty).
    pub domain_restrictions: Vec<CertExpr>,
    /// Required list of assumptions (may be empty).
    pub assumptions: Vec<CertExpr>,
    /// Claimed conclusion.
    pub conclusion: Conclusion,
    /// Requested completeness level.
    pub completeness: Completeness,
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

/// Route-tagged proof witness containing only route-specific evidence.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "route", rename_all = "snake_case", deny_unknown_fields)]
pub enum Witness {
    /// Univariate polynomial identity over `Q`: ascending coefficients without trailing zeros.
    PolyIdentityQ {
        /// Common reduced coefficient vector in ascending degree order (`[]` for zero).
        coeffs: Vec<CertRat>,
    },
    /// Complete split-factorization witness `leading * prod_i (x - root_i)^m_i` over `Q`/`R`/`C`.
    PolyRootSetQ {
        /// Nonzero canonical leading coefficient.
        leading: CertRat,
        /// Distinct linear factors with positive multiplicities matching `Conclusion::RootSet`.
        factors: Vec<RootFactor>,
    },
    /// Complete unique-solution witness for a square linear system `A * x = b` via `B * A = I`.
    LinearSystemQ {
        /// Explicit left-inverse matrix `B` in row-major order.
        inverse: Vec<Vec<CertRat>>,
    },
    /// Rational cancellation `N(x)/D(x) = R(x)` certified by `N(x) = D(x) * R(x)` with `D(x) != 0`.
    RationalCancelQ {
        /// Canonical ascending coefficients of nonzero denominator `D(x)`.
        denom_coeffs: Vec<CertRat>,
        /// Canonical ascending coefficients of simplified polynomial `R(x)`.
        quotient_coeffs: Vec<CertRat>,
    },
    /// Complete sign-chart witness `leading * prod_i (x - root_i)^m_i` for a split polynomial inequality.
    PolySignIntervalQ {
        /// Nonzero canonical leading coefficient.
        leading: CertRat,
        /// Strictly increasing rational roots with positive multiplicities.
        factors: Vec<RootFactor>,
    },
    /// Complete covering-partition witness for `A(p)*x + B(p) = 0` with simplified root `N(p)/D(p)`.
    ParametricLinearQ {
        /// Nonzero leading coefficient of `A(p)`.
        a_leading: CertRat,
        /// Strictly increasing rational roots of `A(p)` with positive multiplicities.
        a_factors: Vec<RootFactor>,
        /// Polynomial cofactor proving `D(p) * d_cofactor(p) = A(p)` (so `A(p) != 0 => D(p) != 0`).
        d_cofactor: Vec<CertRat>,
    },
    /// Univariate Euclidean polynomial division witness over `Q`: `A = B*Q + R`, `B != 0`, `deg(R) < deg(B)`.
    PolyDivQ {
        /// Canonical ascending coefficients of nonzero divisor `B(x)`.
        divisor_coeffs: Vec<CertRat>,
        /// Canonical ascending coefficients of quotient `Q(x)`.
        quotient_coeffs: Vec<CertRat>,
        /// Canonical ascending coefficients of remainder `R(x)` (`len < divisor_coeffs.len()`).
        remainder_coeffs: Vec<CertRat>,
    },
    /// Substitution-only verification witness (sound-only; cannot discharge `Complete`).
    SubstitutionOnly {
        /// Substituted values checked against the predicate.
        checked_roots: Vec<CertRat>,
    },
    /// Partition witness for a parametric case split.
    CasePartition {
        /// Parameter symbols covered by the partition.
        covered_params: Vec<String>,
    },
}

/// Scans raw JSON text and rejects any object with duplicate keys before deserialization.
pub fn reject_duplicate_json_keys(input: &str) -> Result<(), CertError> {
    let bytes = input.as_bytes();
    let mut pos = 0usize;
    scan_value(bytes, &mut pos, 0)?;
    skip_ws(bytes, &mut pos);
    if pos != bytes.len() {
        return Err(CertError::MalformedEnvelope("trailing_json_tokens"));
    }
    Ok(())
}

fn scan_value(bytes: &[u8], pos: &mut usize, depth: usize) -> Result<(), CertError> {
    if depth > 64 {
        return Err(CertError::BudgetExceeded("json_depth"));
    }
    skip_ws(bytes, pos);
    match bytes.get(*pos).copied() {
        Some(b'{') => scan_object(bytes, pos, depth + 1),
        Some(b'[') => scan_array(bytes, pos, depth + 1),
        Some(b'"') => scan_string(bytes, pos).map(|_| ()),
        Some(b't' | b'f' | b'n' | b'-' | b'0'..=b'9') => scan_primitive(bytes, pos),
        _ => Err(CertError::MalformedEnvelope("unexpected_json_token")),
    }
}

fn scan_object(bytes: &[u8], pos: &mut usize, depth: usize) -> Result<(), CertError> {
    *pos += 1;
    let mut keys = BTreeSet::new();
    skip_ws(bytes, pos);
    if bytes.get(*pos) == Some(&b'}') {
        *pos += 1;
        return Ok(());
    }
    loop {
        skip_ws(bytes, pos);
        let key = scan_string(bytes, pos)?;
        if !keys.insert(key) {
            return Err(CertError::DuplicateKey);
        }
        skip_ws(bytes, pos);
        if bytes.get(*pos) != Some(&b':') {
            return Err(CertError::MalformedEnvelope("expected_colon"));
        }
        *pos += 1;
        scan_value(bytes, pos, depth)?;
        skip_ws(bytes, pos);
        match bytes.get(*pos) {
            Some(&b',') => *pos += 1,
            Some(&b'}') => {
                *pos += 1;
                return Ok(());
            }
            _ => return Err(CertError::MalformedEnvelope("expected_object_end")),
        }
    }
}

fn scan_array(bytes: &[u8], pos: &mut usize, depth: usize) -> Result<(), CertError> {
    *pos += 1;
    skip_ws(bytes, pos);
    if bytes.get(*pos) == Some(&b']') {
        *pos += 1;
        return Ok(());
    }
    loop {
        scan_value(bytes, pos, depth)?;
        skip_ws(bytes, pos);
        match bytes.get(*pos) {
            Some(&b',') => *pos += 1,
            Some(&b']') => {
                *pos += 1;
                return Ok(());
            }
            _ => return Err(CertError::MalformedEnvelope("expected_array_end")),
        }
    }
}

fn scan_string(bytes: &[u8], pos: &mut usize) -> Result<String, CertError> {
    if bytes.get(*pos) != Some(&b'"') {
        return Err(CertError::MalformedEnvelope("expected_string"));
    }
    let start = *pos;
    *pos += 1;
    while let Some(&b) = bytes.get(*pos) {
        *pos += 1;
        if b == b'\\' {
            if *pos >= bytes.len() {
                return Err(CertError::MalformedEnvelope("unterminated_escape"));
            }
            *pos += 1;
        } else if b == b'"' {
            let slice = core::str::from_utf8(&bytes[start..*pos])
                .map_err(|_| CertError::MalformedEnvelope("invalid_utf8"))?;
            return serde_json::from_str::<String>(slice)
                .map_err(|_| CertError::MalformedEnvelope("invalid_json_string"));
        }
    }
    Err(CertError::MalformedEnvelope("unterminated_string"))
}

fn scan_primitive(bytes: &[u8], pos: &mut usize) -> Result<(), CertError> {
    while let Some(&b) = bytes.get(*pos) {
        if matches!(b, b' ' | b'\t' | b'\r' | b'\n' | b',' | b'}' | b']') {
            break;
        }
        *pos += 1;
    }
    Ok(())
}

fn skip_ws(bytes: &[u8], pos: &mut usize) {
    while matches!(bytes.get(*pos), Some(b' ' | b'\t' | b'\r' | b'\n')) {
        *pos += 1;
    }
}
