# Certificate contract v1 (design)

The existing `Solution` verifier checks solver traces. This contract defines a
separate replay boundary. A successful legacy `Report` is not a v1 certificate.

## Trust boundary

The caller supplies the expected claim independently of the certificate.
The producer may search, simplify, call external tools or fail. The checker
receives only the claim and bounded evidence. It must not call the solver,
use cached verdicts, infer missing assumptions, or accept a rendered answer
or a producer-supplied confidence flag as evidence.

The envelope contains exactly `version`, `claim`, `witness`. Version is the
integer `1`. The claim contains the original structured problem, ordered
targets, base set, domain restrictions, assumptions, conclusion and requested
completeness. All fields are required, including empty lists. Structural
equality with the caller's claim is checked before mathematical replay.
The checker derives obligations from the claim, never from a list chosen by
the producer. Witnesses are tagged by route and contain only route-specific
data. Unknown versions, tags or fields, duplicate keys, unbound variables,
invalid indices and noncanonical rationals are rejected. Budget exhaustion
means no verdict, never acceptance.

For the first identity route the base set is the rationals, there is one
variable, and assumptions and restrictions are empty. Input operators are
addition, multiplication and nonnegative integer powers. Constants are
reduced numerator/positive denominator pairs, with zero represented by `0/1`.
The witness is a common coefficient vector in ascending degree order, with
no trailing zeros (empty for zero). Replay computes both vectors independently
from the two expressions and compares each to the witness. A sample of equal
evaluations cannot discharge this obligation.

## Completeness

For `PolyAreaSplitQ`, Rust checks that no open partition cell contains
an odd-multiplicity root using exact Sturm sequences before evaluating the
signed antiderivative differences. An even-multiplicity root may lie inside
a cell. The Lean model checks the signed sum separately and does not prove
the Rust root-counting implementation.

For an equation with admissible domain D, predicate P and answer S:

- Sound-only: every element of S belongs to D and satisfies P.
- Complete: sound-only **and** every element of D satisfying P belongs to S.
  An empty answer still requires exclusion of all admissible solutions.
- A case split also requires a covering partition under the original
  assumptions. Check all feasible branches, including zero coefficients
  and exceptional parameter values. Dividing by a factor requires proving it
  nonzero on that branch or separately discharging the zero branch.
- An implication-only rewrite needs an explicit check against the original
  predicate. Substitution can remove extraneous candidates but does not show
  that every solution was generated. Never upgrade sound-only to complete.

## Legacy route inventory

Source of truth: [`Obligation`](../crates/math-core/src/ast/obligation.rs).
Step evidence and nested detail are checked by
[`verify_step_full`](../crates/math-core/src/verify/obligations.rs);
[`verify`](../crates/math-core/src/verify/solution.rs) checks the chain,
targets, conclusion, alternatives, branch reports and confidence.

| Family | Current obligations |
|---|---|
| Identities and equations | `ExprIdentity`, `EqAddSub`, `EqScale`, `Substitution`, `RootIsolation`, `NoSolutionProof`, `IdentityProof` |
| Domains and order | `InequalityPreserved`, `ImplicationStep`, `ApplyInjective`, `DomainFilter`, `IntervalSignProof`, `ParametricCaseSplit` |
| Systems | `SystemEquivStep`, `SystemSubstitution`, `NonlinearSystemProof` |
| Trigonometry | `TrigIdentity`, `TrigEquationProof`, `TrigInequalityProof` |
| Calculus | `DerivativeCheck`, `DerivStep`, `ImplicitDerivCheck`, `GradientCheck`, `TaylorCheck`, `LimitCheck`, `LimitStep`, `IntegralStep`, `AntiderivativeCheck`, `AntiderivativeBackSubst`, `DefiniteIntegralCheck`, `FtcEvalBar`, `AreaCheck` |
| Differential equations | `OdeCheck`, `OdeStep`, `OdeSystemCheck`, `LaplaceCheck` |
| Linear algebra | `MatrixCheck`, `MatrixStep`, `MatrixDecompCheck` |
| Other exact and analytic routes | `ComplexIdentity`, `CombinatoricsCheck`, `NumberTheoryCheck`, `SumStep`, `SeriesCheck`, `ConicCheck`, `FunctionAnalysisCheck` |

## Conformance cases

| Claim and evidence | Required outcome |
|---|---|
| `(x+1)² = x²+2x+1`, coefficients `[1,2,1]` | Accept |
| `x−x = 0`, coefficients `[]` | Accept |
| Same identity, `[0]` | Reject noncanonical evidence |
| `(x+1)² = x²+2x+2`, coefficients `[1,2,1]` | Reject altered conclusion |
| Correct identity, coefficient `2/2` | Reject noncanonical rational |
| Correct proof for a different variable or stronger assumptions | Reject claim mismatch |
| `x²=1`, answer `{1}`, substitution only | Reject complete claim |
| `x/x=1`, answer all reals | Reject lost exclusion at zero |
| `ax=0`, only the branch `a≠0` | Reject missing branch |
| Missing witness, duplicate key or version `2` | Reject before replay |

## Reference implementation and trust budget

The standalone v1 checker lives in `crates/math-cert/` with `#![forbid(unsafe_code)]`,
zero `unwrap`/`expect`/`panic`, and a boundary check in `tools/ci/check_modularity.sh`
forbidding dependencies on `math-core`, `math-steps`, `math-ffi`, or `math-oracle`.

| Layer | Modules | Executable scope | Assumptions / boundary |
|---|---|---|---|
| Micro-TCB certificate checker (`crates/math-cert`) | 39 modules (`lib.rs`, `rat.rs`, `rat_interval.rs`, `schema*.rs`, `json_guard.rs`, `guards.rs`, `*_q.rs`, `routes_ext*.rs`, `check.rs`, `lean_export*.rs`, `#[cfg(kani)] kani_proofs.rs`) | 9,013 LOC total; zero solver imports; certified exact rational interval arithmetic & monotone root-isolation boxes (`ClosedRatInterval`), Kani bounded harnesses, and deterministic Lean 4 proof-certificate exporter (`export_certificate_lean` covering all 44 routes / 46 obligation families) | Trusts Rust stdlib, `malachite` exact integer arithmetic, and `serde`/`serde_json` schema decoding after duplicate-key scanning |
| Formal model (`formal/lean`) | 85 files (44 route model files covering all 46 `Obligation` families + 40 cross-cutting algebraic/analytic/linear-algebra/number-theory/complex/recurrence/calculus/series/ODE/probability/partial-fraction/Hessian/3D-geometry/modular-ring/interpolation/Euclid/Cauchy-Chebyshev/orthogonal-poly/discrete-calculus/Diophantine/hyperbolic/continued-fraction soundness modules + shared `Conformance.lean`) | Core Lean 4 proofs for all 46 `Obligation` route models plus domain/constraint lattice monotonicity, exact rational interval arithmetic, radical/log/abs/exp laws, monotone root isolation, 2x2 & 3x3 determinant/orthogonal/Cramer/independence/spectral/Sylvester-Hessian/3D-geometry laws, Gaussian De Moivre/norm laws, Fibonacci/progression recurrences, Leibniz product rule & alternating-series truncation brackets, arbitrary-degree polynomial remainder/factor/integer-root, IBP, linear-ODE superposition/Wronskian, Lagrange interpolation/Vandermonde uniqueness & cubic Simpson quadrature exactness, Heaviside partial fractions, Weierstrass trig/stereographic, multiple-angle/hyperbolic Lorentz boost & Chebyshev `T_n`/`U_n` Pell/Turán laws, discrete calculus rising-factorial integration / Faulhaber / Nicomachus laws, discrete probability/variance laws, modular congruence ring / binary `powMod` / base-10 divisibility / extended Euclid-Bézout-coprime / Pell Diophantine / continued-fraction convergent irreducibility laws, n-dimensional Cauchy-Schwarz & Chebyshev inequalities, and Vieta/means/binomial/CRT/conic/Taylor-remainder laws; zero `sorry`, zero external packages | Proves all 44 Micro-TCB mathematical route models covering 46/46 obligation families and cross-cutting textbook invariants over `Q`, `Q(i)`, and `N`/`Z` using only `[propext, Classical.choice, Quot.sound]` |
| Legacy trace verifier (`crates/math-core/src/verify`) | 46 `Obligation` variants across 8 families | Checks solver step chains and detail payloads | Separate from v1 certificates; legacy `Report::passed()` is not a v1 certificate |

**Route coverage (reported separately per `ROADMAP.md`):**
- **v1 certificate replay coverage**: `46 / 46` `Obligation` families have standalone polynomial/rational Micro-TCB v1 checkers and Lean 4 model soundness proofs (with `ImplicationStepQ` and `SubstCheckQ` strictly enforcing `Completeness::SoundOnly`); transcendental and non-polynomial cases outside the exact `Q`/`Q(i)`/`Z` sub-classes continue to be verified by `math-core::verify`.
- **Direct implementation-proof coverage**: `0 / 46` (the Lean 4 theorems prove soundness and completeness of the mathematical models in `formal/lean/`, not the compiled Rust binary).

**Recorded gap between Lean 4 model and executable Rust checker:**
1. The Lean 4 model uses unbounded `Int`/`Nat` arithmetic without resource caps, while `crates/math-cert` enforces explicit `Budget` limits (`max_depth`, `max_nodes`, `max_degree`, `max_exponent`, `max_int_bits`) and fails closed on exhaustion.
2. The Rust checker additionally enforces JSON wire parsing, duplicate-key rejection (`reject_duplicate_json_keys`), envelope version (`1`), structural claim equality, variable binding, and domain/partition conformance guards before dispatching to `poly_q`.
3. `crates/math-cert/src/rat.rs` relies on `malachite::Integer`/`Natural` for arbitrary-precision reduction and multiplication, whereas `PolyIdentity.lean` proves reduction directly on Lean's `Int`/`Nat`.

## Per-route verification ledger (46 / 46 obligations)

Every `Obligation` variant in `crates/math-core/src/ast/obligation.rs` maps to a
standalone Micro-TCB v1 route over its exact polynomial/rational/integer subclass,
an independent Lean 4 model soundness theorem in `formal/lean/` (`91` files, zero
`sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`), and bounded
conformance/mutation tests. Direct Rust-to-theorem implementation proofs remain
`0 / 46` (scheduled for the `v5.4.0` pilot).

| Obligation family | `Obligation` variants | Rust Micro-TCB route (`crates/math-cert`) | Lean 4 model (`formal/lean/`) | Completeness boundary | Lean exporter |
|---|---|---|---|---|---|
| Identities & equations | `ExprIdentity` | `PolyIdentityQ`, `RationalCancelQ`, `PolyDivQ` | `PolyIdentity`, `RationalCancelCert`, `PolyDivCert`, `PolyRemainderFactorCert` | `Complete` over `Q[x]`/`Q(x)` | Yes |
| Identities & equations | `EqAddSub`, `EqScale` | `EqStepQ` (`step_alg_q`) | `EqEquivCert` (`checkEqStep_equiv`) | `Complete` bidirectional step | Yes |
| Identities & equations | `RootIsolation` | `PolyRootSetQ`, `ClosedRatInterval::check_root_isolation_list` | `PolyRootCert`, `SturmRootCert`, `QuarticRationalRootCert` | `Complete` (split `Q`) / monotone boxes | Yes |
| Identities & equations | `NoSolutionProof`, `IdentityProof` | `PolyOutcomeQ` (`step_alg_q`) | `PolyOutcomeCert`, `PolyVietaCert` | `Complete` over `Q[x]` | Yes |
| Identities & equations | `Substitution` | `SubstCheckQ` (`step_ext_q`) | `SubstCert` | **`SoundOnly` strictly enforced** | Yes |
| Domains & order | `InequalityPreserved` | `IneqStepQ` (`step_alg_q`) | `IneqStepCert` (`checkIneqStep_equiv`) | `Complete` bidirectional step | Yes |
| Domains & order | `ImplicationStep` | `ImplicationStepQ` (`step_ext_q`) | `ImplicationCert` (`squaring_not_reversible`) | **`SoundOnly` strictly enforced** | Yes |
| Domains & order | `ApplyInjective` | `InjectiveStepQ` (`step_alg_q`) | `InjectiveCert` (`rat_cube_injective`) | `Complete` over `Q` | Yes |
| Domains & order | `DomainFilter` | `DomainFilterQ` (`step_alg_q`) | `DomainFilterCert`, `DomainLatticeCert` | `Complete` partition | Yes |
| Domains & order | `IntervalSignProof` | `PolySignIntervalQ` (`ineq_q`) | `PolyIneqCert`, `RatIntervalCert` | `Complete` split `Q[x]` | Yes |
| Domains & order | `ParametricCaseSplit` | `ParametricLinearQ` (`param_q`) | `ParametricLinearCert` | `Complete` covering partition | Yes |
| Systems | `SystemEquivStep` | `LinearSysStepQ` (`step_alg_q`) | `SystemEquivCert` | `Complete` invertible row ops | Yes |
| Systems | `SystemSubstitution` | `LinearSystemQ` (`linear_q`) | `LinearSystemCert`, `LinearSystemCramerCert` | `Complete` via `B * A = I` | Yes |
| Systems | `NonlinearSystemProof` | `NonlinearSystemQ` (`analysis_q`) | `NonlinearSystemCert` | `SoundOnly` nonempty tuple verification | Yes |
| Trigonometry | `TrigIdentity` | `TrigCircleQ` (`multivar_q`) | `TrigCircleCert`, `WeierstrassTrigCert`, `ChebyshevPolyCert`, `ComplexPolarExpCert` | `Complete` on rational unit circle | Yes |
| Trigonometry | `TrigEquationProof`, `TrigInequalityProof` | `TrigCosEqQ`, `TrigCosGeQ` (`step_ext_q`) | `TrigEqBoundCert` | `Complete` (empty/all) or `SoundOnly` (one point) | Yes |
| Calculus | `DerivativeCheck`, `DerivStep` | `PolyDerivQ`, `DerivStepQ` | `PolyDerivCert`, `DerivStepCert`, `LeibnizProductRuleCert` | `Complete` over `Q[x]` | Yes |
| Calculus | `ImplicitDerivCheck`, `GradientCheck` | `ImplicitDerivQ`, `GradPartialQ` | `ImplicitDerivCert`, `MultivarDerivCert` | `Complete` over `Q[x_1..x_m]` | Yes |
| Calculus | `TaylorCheck` | `TaylorPolyQ` (`calc_ext_q`) | `TaylorExpandCert`, `TaylorRemainderCert` | `Complete` over `Q[x]` | Yes |
| Calculus | `LimitCheck`, `LimitStep` | `RatLimitQ`, `LimitStepQ` | `RatLimitCert`, `LimitStepCert` | `Complete` over `Q(x)` | Yes |
| Calculus | `AntiderivativeCheck`, `DefiniteIntegralCheck` | `PolyIntegralQ` (`calc_q`) | `PolyIntegralCert`, `LagrangeInterpCert` | `Complete` over `Q[x]` | Yes |
| Calculus | `IntegralStep`, `AntiderivativeBackSubst` | `IntegralIbpQ`, `IntegralUSubstQ` | `IntegralStepCert`, `IntegrationPartsCert`, `PartialFractionCert` | `Complete` over `Q[x]` | Yes |
| Calculus | `FtcEvalBar`, `AreaCheck` | `FtcBarQ`, `PolyAreaSplitQ` | `FtcBarCert`, `AreaSplitCert` | `Complete` over `Q[x]` | Yes |
| Differential equations | `OdeCheck`, `OdeStep`, `OdeSystemCheck` | `OdePolyQ`, `OdeStepQ`, `OdeSystemQ` | `OdePolyCert`, `OdeStepCert`, `OdeSystemCert`, `LinearOdeSuperpositionCert` | `Complete` over `Q[t]` | Yes |
| Differential equations | `LaplaceCheck` | `LaplacePolyQ` (`calc_ext_q`) | `LaplaceCert` (`laplacePolyAux_injective`) | `Complete` over `Q[t]` | Yes |
| Linear algebra | `MatrixCheck`, `MatrixStep`, `MatrixDecompCheck` | `MatrixEigenQ`, `VectorAlgebraQ`, `MatrixRowStepQ`, `MatrixDecompQ` | `MatrixEigenCert`, `EigenTraceDetCert`, `VectorAlgebraCert`, `VectorCauchyCert`, `Vector3DGeometryCert`, `LinearIndependenceCert`, `MatrixRowStepCert`, `MatrixDecompCert`, `MatrixOrthogonalCert`, `Matrix3x3DetCert`, `Matrix3x3InverseCert` | `Complete` over `Q` | Yes |
| Other exact & analytic | `ComplexIdentity` | `ComplexArithQ` (`complex_q`) | `ComplexArithCert`, `ComplexRootsUnityCert`, `ComplexDeMoivreCert`, `DiscreteFourierParsevalCert` | `Complete` over `Q(i)` | Yes |
| Other exact & analytic | `CombinatoricsCheck`, `NumberTheoryCheck` | `CombinatoricsQ`, `NumberTheoryQ` (`discrete_q`) | `CombinatoricsCert`, `BinomialPascalCert`, `ProbabilityDiscreteCert`, `ModularArithCert`, `ModularCongruenceCert`, `ModularArithmeticRingCert`, `EuclidGcdBezoutCert`, `PellEquationCert`, `ContinuedFractionCert`, `ChineseRemainderCert` | `Complete` over `N`/`Z` | Yes |
| Other exact & analytic | `SumStep`, `SeriesCheck` | `FiniteSumQ`, `GeoSeriesQ` | `FiniteSumCert` (`discrete_ftc`), `RisingFactSumCert`, `GeoSeriesCert`, `RecurrenceFibCert`, `AlternatingSeriesCert`, `HarmonicOresmeCert` | `Complete` over `Q` | Yes |
| Other exact & analytic | `ConicCheck`, `FunctionAnalysisCheck` | `ConicCheckQ`, `FuncExtremaQ` | `ConicSectionCert`, `ConicFocusDirectrixCert`, `FuncAnalysisCert`, `QuadraticFormDefiniteCert` | `Complete` over `Q` | Yes |
| Cross-cutting laws | Radical/log, abs/exp, det2, means & interval TCB laws | `ClosedRatInterval` (`rat_interval.rs`), `#[cfg(kani)] kani_proofs.rs` | `DomainLatticeCert`, `RatIntervalCert`, `AlgRadLogCert`, `SturmRootCert`, `AbsExpIneqCert`, `Det2LawsCert`, `InequalityMeansCert`, `CauchySchwarzChebyshevCert`, `BernoulliPowerBoundCert` | Sound enclosure, order, det & domain laws | Lean model |

## Direct Rust-to-Theorem Verification Boundary (`v5.4.0` Pilot Specification)

To close the gap between the Lean 4 mathematical models (`91` files, `0 sorry`) and the
compiled Rust Micro-TCB executable, the critical arithmetic and checking slice is frozen as
follows (direct implementation proof status remains `0 / 46` until mechanized by Verus/Aeneas):

| Target module (`crates/math-cert/src/`) | Frozen critical functions | Proof obligations | Unproved boundary |
|---|---|---|---|
| `rat.rs` | `ExactRat::{from_i64, add, sub, mul, div, neg, cmp}` | Denominator `> 0`, reduced canonical form (`gcd(\|n\|, d) = 1`), algebraic agreement with `RatQ` in `PolyIdentity.lean`, panic-freedom | `malachite::Integer` limb arithmetic |
| `rat_interval.rs` | `ClosedRatInterval::{add, sub, mul, contains_zero, check_root_isolation_box}` | Well-formed `lo <= hi`, sound enclosure matching `RatIntervalCert.lean` & `SturmRootCert.lean`, overflow/panic-freedom | `Budget` cap wrapper |
| `poly_q.rs` | `eval_poly_expr`, `poly_add`, `poly_mul`, `poly_div_rem`, `poly_deriv` | Trailing-zero canonicality, homomorphism agreement with `PolyIdentity.lean` / `PolyDivCert.lean` / `PolyDerivCert.lean`, bounded depth termination | `serde_json` wire parsing & `json_guard.rs` |
