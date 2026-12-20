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
| Micro-TCB certificate checker (`crates/math-cert`) | `lib.rs`, `rat.rs`, `schema.rs`, `json_guard.rs`, `guards.rs`, `poly_q.rs`, `linear_q.rs`, `ineq_q.rs`, `param_q.rs`, `calc_q.rs`, `eigen_q.rs`, `series_q.rs`, `routes_ext.rs`, `check.rs` | 2,715 LOC total; zero solver imports | Trusts Rust stdlib, `malachite` exact integer arithmetic, and `serde`/`serde_json` schema decoding after duplicate-key scanning |
| Formal model (`formal/lean`) | `PolyIdentity.lean`, `PolyRootCert.lean`, `LinearSystemCert.lean`, `RationalCancelCert.lean`, `PolyIneqCert.lean`, `ParametricLinearCert.lean`, `PolyDivCert.lean`, `PolyDerivCert.lean`, `PolyIntegralCert.lean`, `MatrixEigenCert.lean`, `GeoSeriesCert.lean`, `Conformance.lean` | Core Lean 4 proofs for `checkPolyIdentity` (soundness), `checkPolyRootSet` (soundness & completeness), `checkLinearSystem` (soundness & uniqueness), `checkRationalCancel` (soundness), `checkPolyIneq` (soundness & completeness), `checkParametricLinear` (soundness, completeness & covering partition), `checkPolyDiv` (soundness & Euclidean uniqueness), `checkPolyDeriv` (linearity, Leibniz product rule, power/chain rule, and arbitrary-order soundness), `checkPolyAntideriv`/`checkPolyDefinite` (FTC soundness & `+ C` antiderivative independence), `checkMatrixEigen` (soundness, kernel membership, singularity of `A - λI`, and spectral power law `A^k v = λ^k v`), and `checkGeoSeries` (exact partial-sum telescoping, residual identity, and constructive ε-N convergence for `|r| < 1`); zero `sorry`, zero external packages | Proves polynomial identity, split rational root-set, linear-system uniqueness, rational cancellation, polynomial sign-interval, parametric linear partition, Euclidean polynomial division, formal polynomial differentiation, FTC integration, matrix eigenpair, and convergent infinite geometric series theorems over `Q` using only `[propext, Classical.choice, Quot.sound]` |
| Legacy trace verifier (`crates/math-core/src/verify`) | 46 `Obligation` variants across 8 families | Checks solver step chains and detail payloads | Separate from v1 certificates; legacy `Report::passed()` is not a v1 certificate |

**Route coverage (reported separately per `ROADMAP.md`):**
- **v1 certificate replay coverage**: `11 / 46` obligation routes (`PolyIdentityQ` univariate polynomial identities over `Q`, `PolyRootSetQ` complete split rational polynomial root sets, `LinearSystemQ` unique rational linear-system solutions via `B * A = I`, `RationalCancelQ` rational fraction cancellation with explicit denominator exclusion, `PolySignIntervalQ` complete coalesced sign-interval sets for split rational polynomial inequalities, `ParametricLinearQ` complete covering-partition solutions of parametric linear equations `A(p)*x + B(p) = 0`, `PolyDivQ` unique univariate Euclidean polynomial division `A(x) = B(x)*Q(x) + R(x)` with `deg(R) < deg(B)`, `PolyDerivQ` formal first- and higher-order polynomial differentiation `d^n/dx^n P(x)`, `PolyIntegralQ` polynomial antiderivatives and FTC definite integrals `F(b) - F(a)`, `MatrixEigenQ` nonzero rational matrix eigenpairs `A*v = λ*v` with singularity of `A - λI`, and `GeoSeriesQ` convergent infinite geometric series `sum_{k=0}^inf a*r^k = a/(1-r)` for `|r| < 1`); remaining 35 legacy routes continue to be checked by `math-core::verify`.
- **Direct implementation-proof coverage**: `0 / 46` (the Lean 4 theorems prove soundness and completeness of the mathematical models in `formal/lean/`, not the compiled Rust binary).

**Recorded gap between Lean 4 model and executable Rust checker:**
1. The Lean 4 model uses unbounded `Int`/`Nat` arithmetic without resource caps, while `crates/math-cert` enforces explicit `Budget` limits (`max_depth`, `max_nodes`, `max_degree`, `max_exponent`, `max_int_bits`) and fails closed on exhaustion.
2. The Rust checker additionally enforces JSON wire parsing, duplicate-key rejection (`reject_duplicate_json_keys`), envelope version (`1`), structural claim equality, variable binding, and domain/partition conformance guards before dispatching to `poly_q`.
3. `crates/math-cert/src/rat.rs` relies on `malachite::Integer`/`Natural` for arbitrary-precision reduction and multiplication, whereas `PolyIdentity.lean` proves reduction directly on Lean's `Int`/`Nat`.
