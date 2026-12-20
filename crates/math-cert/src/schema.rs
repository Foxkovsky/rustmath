//! Strict versioned schema for v1 proof certificates.

use serde::{Deserialize, Serialize};

use crate::rat::CertRat;
pub use crate::schema_types::{
    BaseSet, BranchSpec, CertBound, CertComplex, CertComplexExpr, CertInterval, CertRelOp, CombOp,
    Completeness, ConicCoeffs, ConicFamily, ParamDegenerateOutcome, ParamExceptionalBranch,
    RootFactor,
};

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

/// Structured problem expression for the certificate language.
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
    /// Constant rational matrix in row-major order.
    Matrix {
        /// Row-major canonical rational entries.
        rows: Vec<Vec<CertRat>>,
    },
    /// Infinite geometric series `sum_{k=0}^inf first_term * ratio^k`.
    GeoSeries {
        /// Initial term `a`.
        first_term: CertRat,
        /// Common ratio `r`.
        ratio: CertRat,
    },
    /// Gaussian rational arithmetic expression over `Q(i)`.
    ComplexArith {
        /// Structured `Q(i)` expression tree.
        expr: CertComplexExpr,
    },
    /// Exact combinatorial expression (`n!`, `C(n, k)`, `P(n, k)`).
    Combinatorics {
        /// Combinatorial operator.
        comb_op: CombOp,
        /// Upper integer parameter `n`.
        n: u64,
        /// Lower integer parameter `k` (`0` for factorial).
        k: u64,
    },
    /// Greatest common divisor `gcd(a, b)`.
    GcdPair {
        /// First nonnegative integer.
        a: u64,
        /// Second nonnegative integer.
        b: u64,
    },
    /// Least common multiple `lcm(a, b)`.
    LcmPair {
        /// First nonnegative integer.
        a: u64,
        /// Second nonnegative integer.
        b: u64,
    },
    /// Modular inverse `a^(-1) mod m`.
    ModInverse {
        /// Base integer `a`.
        a: u64,
        /// Modulus `m > 1`.
        modulus: u64,
    },
    /// Rational conic section `a*x^2 + b*x*y + c*y^2 + d*x + e*y + f = 0`.
    Conic {
        /// Canonical rational conic coefficients.
        coeffs: ConicCoeffs,
    },
    /// Constant-coefficient linear ODE `a2*y'' + a1*y' + a0*y = forcing(x)` over `Q[x]`.
    OdeLinearConst {
        /// Coefficient of `y''`.
        a2: CertRat,
        /// Coefficient of `y'`.
        a1: CertRat,
        /// Coefficient of `y`.
        a0: CertRat,
        /// Canonical ascending coefficients of forcing polynomial `f(x)`.
        forcing: Vec<CertRat>,
        /// Optional initial condition `(x0, y0)` asserting `y(x0) = y0`.
        ic: Option<(CertRat, CertRat)>,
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
    /// Formal `order`-th derivative `d^order/dx^order problem = derivative`.
    PolyDerivative {
        /// Positive differentiation order (`>= 1`).
        order: u32,
        /// Claimed derivative polynomial expression.
        derivative: CertExpr,
    },
    /// Polynomial antiderivative `d/dx antiderivative = problem` (up to `+ C`).
    PolyAntiderivative {
        /// Claimed antiderivative polynomial expression.
        antiderivative: CertExpr,
    },
    /// Definite polynomial integral `integral_{lower}^{upper} problem dx = value` via FTC.
    PolyDefiniteIntegral {
        /// Lower rational bound `a`.
        lower: CertRat,
        /// Upper rational bound `b`.
        upper: CertRat,
        /// Exact rational value `F(b) - F(a)`.
        value: CertRat,
    },
    /// Exact rational eigenpair `A * eigenvector = eigenvalue * eigenvector` (`eigenvector != 0`).
    MatrixEigenpair {
        /// Exact rational eigenvalue `lambda`.
        eigenvalue: CertRat,
        /// Nonzero rational eigenvector `v`.
        eigenvector: Vec<CertRat>,
    },
    /// Convergent infinite geometric series sum `sum_{k=0}^inf a * r^k = sum` (`|r| < 1`).
    GeoSeriesSum {
        /// Exact rational limit sum `a / (1 - r)`.
        sum: CertRat,
    },
    /// Exact Gaussian rational value `re + im * i` over `Q(i)`.
    ComplexValue {
        /// Canonical Gaussian rational result.
        value: CertComplex,
    },
    /// Exact nonnegative integer combinatorial value encoded as canonical decimal digits.
    CombValue {
        /// Canonical base-10 integer string without leading zeros.
        decimal: String,
    },
    /// Exact greatest common divisor `gcd(a, b) = gcd`.
    GcdValue {
        /// Positive greatest common divisor.
        gcd: u64,
    },
    /// Exact least common multiple `lcm(a, b) = lcm`.
    LcmValue {
        /// Exact least common multiple.
        lcm: u64,
    },
    /// Exact unique modular inverse `x` in `0..m` satisfying `(a * x) % m = 1`.
    ModInverseValue {
        /// Canonical residue `0 <= inverse < m`.
        inverse: u64,
    },
    /// Conic section family and optional exact center `(h, k)` over `Q`.
    ConicClass {
        /// Classified conic family.
        family: ConicFamily,
        /// Optional exact center `(h, k)` when `Delta != 0`.
        center: Option<(CertRat, CertRat)>,
    },
    /// Exact LU decomposition `P * A = L * U` with unit lower-triangular `L` and upper-triangular `U`.
    MatrixLuDecomp {
        /// Row permutation matrix `P`.
        p_mat: Vec<Vec<CertRat>>,
        /// Unit lower-triangular factor `L`.
        l_mat: Vec<Vec<CertRat>>,
        /// Upper-triangular factor `U`.
        u_mat: Vec<Vec<CertRat>>,
    },
    /// Exact nonzero nullspace vector `v` satisfying `A * v = 0`.
    MatrixNullspaceVec {
        /// Nonzero kernel vector `v`.
        vector: Vec<CertRat>,
    },
    /// Polynomial solution `y(x) in Q[x]` of `a2*y'' + a1*y' + a0*y = forcing(x)`.
    OdePolySolution {
        /// Canonical ascending coefficients of `y(x)`.
        solution_coeffs: Vec<CertRat>,
    },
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
    /// Formal polynomial differentiation witness over `Q`.
    PolyDerivQ {
        /// Canonical ascending coefficients of the input polynomial `P(x)`.
        input_coeffs: Vec<CertRat>,
        /// Canonical ascending coefficients of the `order`-th derivative `P^(order)(x)`.
        deriv_coeffs: Vec<CertRat>,
    },
    /// Polynomial antiderivative and definite FTC witness over `Q`.
    PolyIntegralQ {
        /// Canonical ascending coefficients of the integrand `P(x)`.
        integrand_coeffs: Vec<CertRat>,
        /// Canonical ascending coefficients of an antiderivative `F(x)` with `F'(x) = P(x)`.
        antideriv_coeffs: Vec<CertRat>,
    },
    /// Rational eigenpair witness over `Q` certifying `v != 0` and `A * v = lambda * v`.
    MatrixEigenQ {
        /// Certified square matrix `A` in row-major order matching `claim.problem`.
        matrix: Vec<Vec<CertRat>>,
    },
    /// Infinite geometric series witness over `Q` certifying `|r| < 1` and `sum * (1 - r) = a`.
    GeoSeriesQ {
        /// Initial term `a` matching `claim.problem`.
        first_term: CertRat,
        /// Contractive common ratio `r` (`|r| < 1`) matching `claim.problem`.
        ratio: CertRat,
    },
    /// Exact Gaussian rational arithmetic replay witness over `Q(i)`.
    ComplexArithQ {
        /// Expected normalized value matching `Conclusion::ComplexValue`.
        value: CertComplex,
    },
    /// Exact combinatorics witness (`n!`, `C(n, k)`, `P(n, k)`).
    CombinatoricsQ {
        /// Canonical base-10 decimal result matching `Conclusion::CombValue`.
        decimal: String,
    },
    /// Bézout witness `(u, v)` certifying `u*a + v*b = g` for GCD/LCM, or modular inverse replay.
    NumberTheoryQ {
        /// Certified GCD `g` (used for `GcdValue` and `LcmValue`; `0` for `ModInverseValue`).
        gcd: u64,
        /// Bézout multiplier `u` for `a`.
        bezout_u: i64,
        /// Bézout multiplier `v` for `b`.
        bezout_v: i64,
    },
    /// Rational conic classification & centering witness over `Q`.
    ConicCheckQ {
        /// Certified coefficients matching `claim.problem`.
        coeffs: ConicCoeffs,
    },
    /// Exact matrix LU decomposition / nullspace witness over `Q`.
    MatrixDecompQ {
        /// Certified matrix `A` matching `claim.problem`.
        matrix: Vec<Vec<CertRat>>,
    },
    /// Constant-coefficient linear ODE polynomial solution witness over `Q[x]`.
    OdePolyQ {
        /// Certified solution polynomial coefficients matching `Conclusion::OdePolySolution`.
        solution_coeffs: Vec<CertRat>,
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
