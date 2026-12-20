//! Strict versioned schema for v1 proof certificates.

use serde::{Deserialize, Serialize};

use crate::rat::CertRat;
pub use crate::schema_types::{
    BaseSet, BranchSpec, CertBound, CertComplex, CertComplexExpr, CertInterval, CertRelOp, CombOp,
    Completeness, ConicCoeffs, ConicFamily, MvTerm, ParamDegenerateOutcome, ParamExceptionalBranch,
    RootFactor, TrigCircleOp,
};
pub use crate::schema_witness::Witness;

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
    /// Taylor expansion of polynomial `poly` around `x0`.
    TaylorPoly {
        /// Canonical ascending coefficients of `P(x)`.
        poly: Vec<CertRat>,
        /// Expansion center `x0`.
        x0: CertRat,
    },
    /// Rational vector pair `(u, v)` for dot or 3D cross product.
    VectorPair {
        /// Left operand vector `u`.
        u: Vec<CertRat>,
        /// Right operand vector `v`.
        v: Vec<CertRat>,
    },
    /// Direct/inverse polynomial Laplace transform problem `L{time_poly}(s)`.
    LaplacePoly {
        /// Canonical ascending coefficients of `P(t)`.
        time_poly: Vec<CertRat>,
    },
    /// Multivariate polynomial `P(x_1, ..., x_m)` of arity `arity` for gradient certification.
    MultivarPoly {
        /// Number of coordinate variables `m >= 1`.
        arity: usize,
        /// Monomial list representing `P`.
        terms: Vec<MvTerm>,
    },
    /// Bivariate implicit curve `F(x, y) = 0` evaluated at rational point `(x0, y0)`.
    ImplicitCurve {
        /// Bivariate monomial list (`exps.len() == 2`).
        terms: Vec<MvTerm>,
        /// Curve point x-coordinate.
        x0: CertRat,
        /// Curve point y-coordinate.
        y0: CertRat,
    },
    /// Exact rational unit-circle trigonometry identity problem (`c^2 + s^2 = 1`).
    TrigCircle {
        /// Operation kind (`double_angle` or `angle_add`).
        op_kind: TrigCircleOp,
        /// First unit-circle point `(c1, s1)`.
        first: (CertRat, CertRat),
        /// Optional second unit-circle point `(c2, s2)` (required for `angle_add`, `None` for `double_angle`).
        second: Option<(CertRat, CertRat)>,
    },
    /// Constant-coefficient linear ODE system `x'(t) = A * x(t) + f(t)` over `Q[t]^n`.
    OdeSystemConst {
        /// Square `n x n` coefficient matrix `A`.
        matrix: Vec<Vec<CertRat>>,
        /// Forcing polynomial vector `f(t)` (length `n`, each canonical ascending).
        forcing: Vec<Vec<CertRat>>,
    },
    /// Exact finite polynomial sum `sum_{j = 0}^{count - 1} f(start + j)`.
    FinitePolySum {
        /// Canonical ascending coefficients of polynomial term `f(k)`.
        term_poly: Vec<CertRat>,
        /// Integer lower bound `a`.
        start: i64,
        /// Nonnegative term count `n`.
        count: u64,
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
    /// Exact Taylor coefficients `[c_0, ..., c_n]` in `(x - x0)^k`.
    TaylorCoeffs {
        /// Canonical Taylor coefficients around `x0`.
        coeffs: Vec<CertRat>,
    },
    /// Exact rational dot product `u . v`.
    VectorDotValue {
        /// Exact scalar dot product.
        value: CertRat,
    },
    /// Exact 3D rational cross product `u x v`.
    VectorCross3Value {
        /// Exact 3-element cross-product vector.
        vector: Vec<CertRat>,
    },
    /// Polynomial Laplace transform coefficients `b_k` in `sum b_k / s^(k+1)`.
    LaplacePolyCoeffs {
        /// Canonical ascending coefficients `[b_0, b_1, ...]`.
        laplace_coeffs: Vec<CertRat>,
    },
    /// Exact multivariate gradient `[dP/dx_0, ..., dP/dx_{m-1}]`.
    GradientPolys {
        /// Ordered partial-derivative polynomials matching `arity`.
        partials: Vec<Vec<MvTerm>>,
    },
    /// Exact implicit derivative slope `dy/dx` at `(x0, y0)` on `F(x, y) = 0`.
    ImplicitSlope {
        /// Exact rational slope satisfying `F_x(x0, y0) + F_y(x0, y0) * slope = 0`.
        slope: CertRat,
    },
    /// Exact unit-circle `(cos, sin)` output pair.
    TrigCirclePair {
        /// Exact cosine output.
        cos_val: CertRat,
        /// Exact sine output.
        sin_val: CertRat,
    },
    /// Polynomial solution vector `x(t) in Q[t]^n` of `x' = A * x + f(t)`.
    OdeSystemPolySolution {
        /// Component polynomials `[x_0(t), ..., x_{n-1}(t)]` in ascending canonical form.
        solution_polys: Vec<Vec<CertRat>>,
    },
    /// Exact rational value of a finite polynomial sum.
    FiniteSumValue {
        /// Exact total `sum_{j = 0}^{count - 1} f(start + j)`.
        total: CertRat,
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
