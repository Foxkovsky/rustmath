# Roadmap

RustMath is developed in versioned releases — **no calendar dates**, only concrete quality gates. A release ships only when tests, independent verification, differential oracles, visual checks, and latency budgets are green.

For the core principles behind these engineering, verification, design, and repository choices, see [PHILOSOPHY.md](PHILOSOPHY.md).

## Milestone 0 — Specification & Architecture (`v0.0.1-spec`, Completed)
- Complete declarative Rule YAML DSL specification (`docs/PLAN.md`).
- Detailed M1 task breakdown (<= 4 hours per task, explicit Definition of Done).
- Verification soundness & completeness risk matrix (`verify` coverage).
- Crate boundaries (`docs/ARCHITECTURE.md`) and dependency licensing (`docs/LICENSE-DECISION.md`).

## Milestone 1 — Core Skeleton Without Python (`v0.1.0`, Completed)
- **`v0.1.0-m1-core` (Rust core)**:
  - `math-core`: 143-node IR, keyboard protocol parser, exact arithmetic (`malachite` behind `math_core::num`), canonical normal form, rule engine, independent `verify`, headless CLI (`--steps --json`).
  - Rules: arithmetic simplification, linear and quadratic equations.
  - `math-steps`: step card rendering + RU/EN template loader.
  - `math-ffi`: thin FFI API contract + unit tests.
  - `math-oracle`: offline SymPy 1.14.0 differential harness.
  - Criteria: >= 500 tests, `cargo clippy -- -D warnings`, 100% `verify` pass rate, zero `unwrap`/`panic` in library crates, typing latency p99 <= 20 ms.
- **`v0.1.0` (App integration)**:
  - Native JNI bridge connecting Compose Multiplatform `app/` to `math-ffi`, zero Python runtime, zero `.py` files in release builds.

## Milestone 2 — Algebra (`v0.2.0`, Completed)
- Polynomials over Q, GCD, factorization, rational expressions, powers/roots/logarithms.
- Equations: rational, irrational, exponential, logarithmic, absolute value, parametric (`ax^2 + bx + c = 0`, solve-for-variable).
- Inequalities: all classes + parametric case analysis (`x^2 > a`).
- Linear systems 2x2 and 3x3 (substitution, elimination, Cramer, Gaussian elimination, matrix inverse, parametric degenerate cases).
- Criteria: >= 98% agreement with SymPy oracle on corpus; 100% hand-verified parametric expectations.

## Milestone 3 — Calculus (`v0.3.0`, Completed)
- Limits (Taylor series, L'Hopital, equivalent infinitesimals), symbolic differentiation, indefinite/definite/improper integrals, area under curves.
- Developer QA utility `tools/seedgen`: deterministic seed-indexed difficulty ladder over `0..=i32::MAX` (power-of-10 tiers `T0..T6` covering M1–M3, `T8` stress compositions, plus log-uniform `--random`, `--range --only-interesting`, and live RU/EN step inspection via `math-core` + `math-steps`).
- Criteria: 100% steps either symbolically proved or explicitly tagged `Confidence::Numeric`; 10,000 randomized integrand numerical checks with zero false "proved" labels.

## Milestone 4 — Advanced Topics & ODEs (`v0.4.0`, Completed)
- Series, finite sums, convergence tests, radius of convergence, matrices/vectors, complex numbers, combinatorics, conic sections, function properties & graph sampling.
- ODEs: 1st-order (separable, linear, Bernoulli, homogeneous, exact), 2nd-order linear constant-coefficient (homogeneous + polynomial/exp/trig RHS), initial value problems (Cauchy), singular/excluded solutions — all verified by symbolic substitution.
- Extend `tools/seedgen` with Tier `T7` (`100_000_000..=999_999_999`) covering all M4 topics while keeping all earlier seeds `0..=99_999_999` strictly immutable.
- Criteria: 100% topic coverage; >= 10,000 fuzz cases per topic with zero panics.

## Milestone 5 — Content & Release Quality (`v1.0.0`, Completed)
- Textbook-grade intermediate step depth across all M1–M4 solvers: explicit coefficient identification, discriminant (`D = b^2 - 4ac`) and quadratic-formula substitution steps, step-by-step common-denominator fraction addition and reduction, and full intermediate rewrites for every alternative method.
- Precedence-aware human-readable expression rendering in `math-core` / `math-steps` (proper parenthesization of additive factors inside products such as `(x - 3)(x - 2)` and canonical subtraction formatting instead of `+ -`).
- Explanation catalog expanded from 1,090 to 3,200+ RU+EN keys with strict `ARGn` arity checks and original phrasing.
- "Why?" theory cards for every rule.
- Interactive didactic QA and bug-hunting sweep using `tools/seedgen` (`--random`, `--sweep`, `--only-interesting`, `--all-methods`) alongside automated metric thresholds in CI, >= 5,000-problem corpus at 100% oracle agreement, on-device performance budgets verified.
- Pre-release verification gate (`v1.0.0`):
  - `make seedgen-audit` passing in release mode (100% method coverage, zero open known solver gaps, per-tier p99 latency budgets, and `>= 90%` mutation-gate kill rate across all answer/step mutation classes).
  - Metamorphic property-test suite across M1–M4 solvers (equation scaling and term/row reordering invariance, `A * A^-1 = I`, `d/dx(integral(f)) = f`, and variable-renaming invariance).
  - Dedicated parser and keyboard-protocol fuzzing campaign (`cargo-fuzz` over malformed and arbitrary byte inputs) with zero panics, stack overflows, or resource-budget bypasses.

## Formal TCB Hardening (`v1.1.0`, Completed)
- Bounded model checking with [Kani](https://model-checking.github.io/kani/) scoped strictly to the compact Trusted Computing Base (TCB) rather than the full rule search engine:
  - Total-order axioms (antisymmetry, transitivity) for `Ord` on `Expr` up to bounded tree depth.
  - Panic-freedom and slice/overflow safety across keyboard-protocol lexing, parsing, and budget guards on bounded input lengths.
  - `Domain` and interval/boundary monotonicity proofs (guaranteed preservation of pole exclusions and non-zero side conditions).
  - Soundness proofs for core `verify` obligation checkers (`EqScale`, `RootIsolation`, `NoSolutionProof`) on bounded integer coefficients, ensuring forged zero-factor steps or false `NoSolution` proofs cannot pass `Confidence::Proved`.

## 2D Formula Editor & 3-Sheet Keyboard Redesign (`v1.2.0`, Completed)
- Shared Rust/Kotlin keyboard protocol contract, zero-jitter 2D formula canvas, `CaretMap` hit-testing, 3-sheet constant-height keyboard with flick-up gestures and 2D trackpad, AST v2 with fluid/ghost parentheses, prefix heads, RU/EN notation locale, balanced selection, floating toolbar, and Smart Undo.

## Verified Human Steps & Steps-First QA (`v1.3.0` → `v2.0.0`, Completed)
- **`v1.3.0`**: Presentation-only 22-variant `math-core::display_ast`, read-only `DisplayFormulaView`, frozen DTO v2, `preview_only` single-flight live solve, 100/100 non-degenerate "Why?" theory cards, and Steps-First Real-World QA harness (`docs/TOPIC-COVERAGE.md`).
- **`v1.4.0`**: Verified `StepDetail` / `SubProof` / `CalcLine`, bottom-up `Confidence::combine`, M1 arithmetic/linear/4-method quadratics (Factoring, Formula, Vieta, Completing the Square), expandable substeps UI.
- **`v1.5.0`**: M2 equations, parametric trees, inequalities with `SignChart` and 1D Compose Canvas number line, 5-method `Ax = b` linear systems.
- **`v1.6.0`**: Compositional M3 verifiers (`TrigIdentity`, `DerivStep`, `IntegralStep`, `AntiderivativeBackSubst`, `LimitStep`, `FtcEvalBar`), multi-method indeterminate limits and indefinite integrals.
- **`v1.7.0`**: Compositional M4 verifiers (`OdeStep`, `SumStep`), multi-step ODE/matrix/vector/complex/combinatorics/series/conics/function analysis, server-driven `available_actions` chips, global `NoOpTransform` ban and unconditional `steps[0].before` anchoring.
- **`v2.0.0`**: Semantic AST diff highlighting (`Added`, `Changed`, `Substituted`, `Cancelled` with diagonal strikethrough), Tutor Focus Mode polish, "Open in Editor", deterministic Unicode/Markdown/LaTeX export, lossless 22-node display gate, 60/60 methods, 92/92 M1–M4 subtopics (766 clean-room cases), 6,019/6,019 SymPy 1.14.0 oracle agreement, and 250 RU+EN golden walkthrough snapshots.

---

## Roadmap `v2.1.0` → `v3.0.0` (Completed): Zero-Gap Tutor Steps, Broad Coverage & TeX-Grade Editor

### Motivation & Four Core Pillars

Audit of `v2.0.0` outputs, real-world usage, and editor ergonomics identified four structural priorities for the `v3.0.0` cycle:

1. **Zero-Gap Tutor-Grade Step Granularity (All Methods)**:
   - Even with `StepDetail` and `substeps` in place, solvers still emit abrupt jumps across methods:
     - Quadratic factoring jumps directly `x^2 - 5x + 6 = 0 -> (x - 3)(x - 2) = 0` without splitting the middle term (`x^2 - 3x - 2x + 6 = 0`), grouping (`x(x - 3) - 2(x - 3) = 0`), or factoring out `(x - 3)`; non-monic factoring outputs fractional factors (`2(x - 2)(x + 1/2) = 0`) instead of integer factors `(2x + 1)(x - 2) = 0`.
     - Calculation chains jump straight from symbolic formula to final value (`D = b^2 - 4ac = 1`, `x_1 = (-b + sqrt(D))/(2a) = 3`) without showing intermediate numeric substitution and arithmetic (`(-5)^2 - 4*1*6 = 25 - 24 = 1`, `(5 + 1)/2 = 6/2 = 3`).
     - Completing the square, radical/rational/transcendental equations, calculus rules, matrix row operations, and ODE algebra similarly skip intermediate expansions (e.g., collapsing multiple squarings and nested quadratic solves into a single transition).
     - Canonical ordering leaks into rendered expressions (`65 + x^2 - 18x = 0`, `-4ac + b^2`, `sqrt(-1 + 2x)`), and several `Conclusion` summaries repeat the unchanged equation instead of summarizing derived facts (`a = 1, b = -5, c = 6`, `D = 1 > 0`).
   - **Target model**: hierarchical tutor depth — every `CalcLine.chain` carries the full verified substitution and arithmetic reduction chain, and every multi-operation `Transform` carries verified `substeps`. The UI keeps a clean scannable skeleton by default and adds a **3-level detail switcher** (**Brief / Standard / Detailed**).
2. **Dramatically Broader Math Coverage & 3-Tier Real-World Testing**:
   - Too many everyday school, exam, calculus, and university problems currently return `Unsupported` (e.g., trigonometric equations/inequalities, mixed numbers, percentages/proportions/GCD-LCM, systems of inequalities, literal solve-for-variable formulas, polynomial long division, nonlinear systems, implicit/partial derivatives, Taylor expansion tasks, ODE systems, Laplace transforms, LU/QR/nullspace).
   - **3-tier real-world QA**:
     1. Expand tracked clean-room corpora (`tools/seedgen/corpora/realworld_m*.json`) from 766 cases / 92 subtopics to **>= 2,500 cases across >= 180 subtopics**, adding strict step-granularity rubrics (minimum `CalcLine.chain` depth, required algebraic `substeps`, zero canonical-order leaks).
     2. Introduce an **unfiltered real-problem benchmark** (>= 1,000 raw exam and textbook-style problems sampled without pre-filtering for supported forms) measuring headline **`Unsupported %`** and **`Step-Teleport %`** on every release, with automated failure clustering driving solver priorities.
     3. Expand the offline SymPy differential oracle to **>= 12,000 cases** (including multi-method coverage) and maintain full RU+EN `insta` golden walkthroughs across every subtopic.
3. **TeX-Grade 2D Formula Editor, Rock-Solid Caret & Native Mixed Fractions**:
   - Eliminate caret placement/drift defects (such as the main-row caret inheriting raised `Sup` or lowered `Sub` vertical bounds after exiting scripts, tall-construct edge anchor glitches, and layout/position sync lag), replace default sans-serif rendering with a bundled open-source math typeface and TeX spacing rules across both editor and step display, and add full native support for **mixed fractions** (`2 1/3`).
4. **Interactive 2D Mathematical Visualization**:
   - Deliver interactive Compose Canvas 2D plots (functions, conics, shaded area, Argand complex plane) as a dedicated stage before `v3.0.0`.

---

### `v2.1.0` — TeX-Grade 2D Editor, Caret Overhaul, Native Mixed Fractions & Wild Benchmark Baseline (Completed)
- **Native Mixed Fractions (`MixedFraction(whole, num, den)`) End-to-End**:
  - Editor AST node (`MathNode.MixedFraction`), dedicated keyboard key with smart promotion (typing an integer then pressing the mixed-fraction key moves the integer into `whole` and focuses `num`), protocol serialization/parsing, and `math-core` AST + `display_ast` support.
  - Pedagogical conversion step (`2 1/3 -> (2*3 + 1)/3 -> 7/3`) verified in `math-core`, plus a user setting/toggle to format improper fractional answers as mixed numbers or improper fractions.
- **TeX-Grade Mathematical Typography (Shared by Editor & `DisplayFormulaView`)**:
  - Bundle an open-source mathematical font family (e.g., KaTeX / STIX Two Math, OFL-licensed) with italic variables, upright functions/digits/constants, proper TeX binary vs unary operator and relation spacing, crisp vector radicals (`sqrt`), integrals, summations, stretched delimiters, and balanced fraction vinculum and script (`Sup`/`Sub`) metrics.
- **Caret & Navigation Audit**:
  - Rewrite caret anchor calculation strictly around `MathAxis` so main-row carets never float into `Sup` or sink into `Sub`, stabilize edge anchors adjacent to tall constructs (fractions, roots, matrices, systems), synchronize layout geometry and screen coordinates atomically during edits/scrolls, and refine tap hit-testing into nested slots.
  - Add a headless Skia **visual and caret-geometry regression gallery** covering 30+ deeply nested formulas (including mixed fractions, stacked scripts, matrices, integrals, and limits).
- **Unfiltered Wild Benchmark Baseline**:
  - Build the >= 1,000-problem unfiltered real-problem benchmark harness and record the `v2.1.0` baseline for `Unsupported %`, `Step-Teleport %`, and top failure clusters to guide `v2.2.0`–`v2.6.0`.

### `v2.2.0` — Universal Granular Step Engine & Zero-Teleport Refactor (All M1–M4 Methods, Completed)
- **Reusable Verified Step-Expansion Infrastructure (`math-core`)**:
  - Build a generic, independently verified arithmetic & algebraic chain builder (`eval_chain`) that expands any symbolic formula + bindings step-by-step (`formula -> substituted -> powers/roots -> products/quotients -> sums/fractions -> final`), preserving unsimplified intermediate expressions for `CalcLine.chain`.
  - Fix textbook display ordering across `display_ast` (descending degree in polynomials, standard `b^2 - 4ac` order, `2x - 1` instead of `-1 + 2x`) and populate meaningful derived `summary_spans` on every `Conclusion` step (`a = ..., b = ..., c = ...`, `D = 1 > 0 => 2 real roots`).
- **Full M1–M4 Method Granularity Pass**:
  - **M1**: quadratic factoring via split-middle-term + grouping and integer non-monic factors `(2x + 1)(x - 2)`; full numeric substitution chains for discriminant `D`, roots `x_1, x_2`, Vieta checks, and completing the square (move constant, add `(b/2)^2` to both sides, combine RHS fractions, take square roots); step-by-step arithmetic and linear expansion substeps; accurate rule titles for dividing by leading coefficient.
  - **M2**: multi-step radical squaring (expand binomials, isolate remaining radical, second squaring, collect terms, and nested quadratic/linear `SubProof`); rational LCD clearing & expansion substeps; polynomial synthetic/long division substeps; log/exp/abs algebraic reduction chains; detailed cell-level arithmetic inside 5-method linear systems.
  - **M3**: explicit intermediate substitution & simplification chains in derivatives (product/quotient/chain algebra), limits (factoring, conjugate expansion, L'Hopital quotient simplification), integrals (u-sub Jacobian rearrangement, IBP `u*v - int(v du)` algebra, partial-fraction coefficient chains, definite FTC `F(b) - F(a)` arithmetic), and trig identity rewrites.
  - **M4**: explicit arithmetic chains in matrix products, cofactor determinants, Gauss-Jordan row operations, complex division/polar modulus-argument evaluation, combinatorics expansions, finite sum/series test limits, conic completing-the-square chains, and ODE integration/IVP substitution steps.
- **UI 3-Level Detail Selector & Step-Granularity CI Gate**:
  - Add **Brief / Standard / Detailed** step-verbosity control in `StepsScreen` and `Settings` (with schema-safe persistence migration).
  - Add automated CI **Step-Granularity / Zero-Teleport Gate** in `tools/seedgen` rejecting collapsed 2-element `[formula, result]` calculation chains, unexpanded multi-op jumps, and canonical-order display leaks across all 60 existing methods; regenerate all RU+EN M1–M4 golden walkthrough snapshots.

### `v2.3.0` — School & Exam Mathematics Coverage Pack (Completed)
- **Arithmetic & Number Theory**: percentages (`p% of x`, percentage increase/decrease, reverse percentage), ratios & proportions (`a/b = c/x`), prime factorization (factor tree / division steps), GCD & LCM (prime-factor and Euclidean algorithm methods), modular arithmetic & divisibility.
- **Trigonometric Equations & Inequalities**: basic equations (`sin(x) = a`, `cos(x) = a`, `tan(x) = a`, `cot(x) = a`) with verified periodic general solutions (`+ 2*pi*k`, `+ pi*k`) and bounded interval filtering (`x in [0, 2*pi]`), quadratic-in-trig (`2*cos^2(x) - cos(x) - 1 = 0`), homogeneous (`a*sin(x) + b*cos(x) = 0`), auxiliary-angle (`a*sin(x) + b*cos(x) = c`), and basic trigonometric inequalities.
- **Algebraic Tools & Systems of Inequalities**:
  - Systems of 1-variable inequalities (`{x > 1, 2x - 3 <= 7}`) with intersected number-line sign chart.
  - Literal equations ("solve for variable" in multivariable physics/geometry formulas such as `A = pi*r^2` for `r`, `1/f = 1/u + 1/v` for `v`).
  - Standalone polynomial long division & Horner/synthetic division (quotient + remainder steps).
  - Rationalizing denominators (monomial and binomial conjugate) and radical simplification / nested radical denesting.
- **QA Gate**: add >= 450 clean-room cases, RU+EN golden walkthroughs, SymPy oracle coverage, and publish updated wild-benchmark `Unsupported %` drop.

### `v2.4.0` — Advanced Algebra & Nonlinear Systems Pack (Completed)
- **Nonlinear Systems (`2x2` and `3x3`)**: linear + quadratic (circle/parabola + line), quadratic + quadratic, symmetric systems (`x + y = s, x*y = p`), homogeneous systems, and radical/fractional systems — with multi-method substitution/elimination steps and independent symbolic verification of every solution tuple.
- **Extended Single-Variable Equations**: biquadratic (`ax^4 + bx^2 + c = 0`), reciprocal/palindromic polynomials, substitution-reducible equations (`f(g(x)) = 0`), multi-radical equations, nested absolute-value equations, and broader exponential/logarithmic forms (different bases, quadratic-in-`a^x`, log base changes).
- **Extended Inequalities & Parametric Analysis**: richer radical, logarithmic, exponential, and nested absolute-value inequalities with full domain guards and sign charts; expanded parametric equation/inequality case trees.
- **QA Gate**: add >= 400 clean-room cases, RU+EN golden walkthroughs, multi-method SymPy oracle tests, and wild-benchmark progress report.

### `v2.5.0` — Calculus & Multivariable Analysis Pack (Completed)
- **Differentiation Extensions**: implicit differentiation (`F(x, y) = 0 -> dy/dx`), logarithmic differentiation (`y = x^x`, products/powers), partial derivatives (`df/dx`, `df/dy`, mixed partials), gradient vector, and directional derivatives.
- **Series Expansions**: standalone Taylor and Maclaurin polynomial/series expansion up to order `n` around `x_0` (both via derivative table and known-series composition/substitution, with explicit term-by-term verification).
- **Integration Extensions**: trigonometric substitutions (`sqrt(a^2 - x^2)`, `sqrt(a^2 + x^2)`, `sqrt(x^2 - a^2)`), universal tangent-half-angle (Weierstrass) substitution, rationalizing root substitutions, expanded improper integrals (interior discontinuities and mixed bounds), and iterated double/triple integrals with inner-to-outer `SubProof` traces.
- **QA Gate**: add >= 450 clean-room cases, compositional verifier obligations + adversarial mutation tests, SymPy oracle checks, and RU+EN golden walkthroughs.

### `v2.6.0` — Higher Mathematics Pack (ODEs, Laplace & Linear Algebra, Completed)
- **Expanded ODEs & Systems of ODEs**:
  - Cauchy-Euler (equidimensional) equations, variation of parameters, reduction of order, and higher-order (3rd/4th-order) constant-coefficient linear ODEs.
  - `2x2` first-order linear constant-coefficient ODE systems (eigenvalue/eigenvector method and elimination method, real/repeated/complex eigenvalues, plus IVPs), verified by symbolic vector substitution.
- **Laplace & Inverse Laplace Transforms**:
  - Direct Laplace transform (`L{f(t)}`) via linearity, shifting, and derivative/integral rules; inverse Laplace transform (`L^{-1}{F(s)}`) via partial fractions and completing the square; solving linear constant-coefficient IVPs via the Laplace method as an alternative to characteristic-polynomial ODE solving.
- **Linear Algebra Decompositions & Subspaces**:
  - Step-by-step LU decomposition (with pivoting), Gram-Schmidt orthogonalization & QR decomposition, nullspace (kernel) and column-space bases via RREF, linear independence tests, and change-of-basis / projection steps — all backed by independent matrix verification (`P*A = L*U`, `Q^T*Q = I`, `Q*R = A`, `A*v = 0`).
- **QA Gate**: add >= 450 clean-room cases, new compositional `verify` obligations, SymPy oracle checks, and RU+EN golden walkthroughs.

### `v2.7.0` — Interactive 2D Graphing & Visual Geometry (Completed)
- **Interactive 2D Function Plotter (Compose Canvas)**:
  - Smooth pan & pinch/wheel zoom over verified Rust sampling (`FunctionAnalysis.graph_samples` with adaptive viewport resampling), exact discontinuity gaps at poles/holes, vertical/horizontal/oblique asymptotes, and interactive labeled markers for intercepts, local extrema, and inflection points.
- **Domain-Specific 2D Visualizations**:
  - **Conic Sections**: plotted circle/ellipse/parabola/hyperbola with center, vertices, foci, axes, and asymptotes/directrices.
  - **Definite Integrals & Area**: shaded signed/unsigned region under or between curves (`AreaSplitZeros`) with marked split zeros.
  - **Complex Numbers**: interactive Argand plane plotting operands, result vector, modulus `r`, argument `phi`, and `n`-th roots of complex numbers on the circle `|z| = r^(1/n)`.
- **QA Gate**: deterministic headless Skia render tests across all 4 plot types, viewport/pole clipping invariants, and UI frame-budget checks.

### `v3.0.0` — Consolidation, Verification Hardening & Release Gates (Completed)
- **Zero-Gap Step Quality Gate**:
  - `0` no-op `Transform` steps, `0` visual no-ops, `0` collapsed calculation chains, `0` unexpanded algebraic teleports, `0` canonical-order display leaks across all methods and alternatives.
- **Real-World Coverage & Wild Benchmark Gate**:
  - `>= 2,500` tracked clean-room cases across `>= 180` active subtopics in `docs/TOPIC-COVERAGE.md` (`100%` active pass, `0` overdue xfail).
  - Unfiltered real-problem benchmark (`>= 1,000` problems) audited with verified reduction in `Unsupported %` and `0%` step-teleport violations on solved problems.
  - `>= 12,000` differential oracle cases at `100%` agreement with SymPy 1.14.0 (including multi-method checks) and full RU+EN `insta` golden walkthrough coverage.
- **Soundness, Visual & Engineering Gates**:
  - Updated Kani bounded model checks covering new TCB verifier gates and mixed-fraction / periodic-solution / nonlinear-tuple / Laplace obligations.
  - `make ci`, `make seedgen-audit` (100% method coverage, `>= 95%` mutation kill rate), 10M+ parser/protocol fuzzing with zero panics, Skia visual/caret/graph regression gallery passing, strict per-file modularity caps (`<= 500 LOC`), zero `.py` files in release builds, and on-device latency budgets verified.

---

## `v3.1.0` → `v4.0.0` (Completed): End-to-End Usability, Anti-Black-Box Pedagogy, Lossless AST & Fuzzing

The [bilingual audit plan](docs/ROADMAP-v4.md) defines the scenario banks, scoring rubric, and UX gates for this cycle.

**Standing release checks from this cycle onward:**

- **Trust budget**: inventory trusted modules, executable lines, assumptions, and every route to `Confidence::Proved`. Report certificate coverage and implementation-proof coverage separately as checked routes / total routes. Explain any growth in the trusted base in a design record.
- **Complexity budget**: freeze per-workload limits for elapsed time, memory, tree depth, and intermediate node count before benchmarking. Test each boundary and require safe refusal on exhaustion. Publish limits and observed peaks with each release.
- **Reproducibility**: record revisions, tool versions, configuration, workload identifiers, and seeds. Minimize failures and retain replayable regressions.

### `v3.1.0` — Universal LaTeX Paste & Headless QA Harness (Completed)
- Full textbook/regional LaTeX paste normalization, `StrictKeyboardSession` reachability checks, headless `StepsScreen` transcript dumper, and automated pedagogical linters.

### `v3.2.0` → `v3.6.0` — Bilingual Audits, Anti-Black-Box Overhaul & Fluid Craft UI (Completed)
- 100% physical keyboard reachability across curated banks.
- Eliminated shallow/black-box derivations across algebra, trigonometry, systems, calculus, ODEs, matrices, vectors, complex numbers, conics, combinatorics, and series.
- Fluid Craft UI upgrades: hardware-tiered optical glass, 120 Hz pacing, velocity-inheriting springs, and Compose stability.

### `v3.7.0` — Structural AST-over-FFI & Single Semantic Truth (Completed)
- [Editor solve contract](docs/ARCHITECTURE.md#editor-solve-contract-v37): `editor_ast` v1 for preview and full solve, verified `problem_display` and active domain for the steps header. `ProtocolContractTest` checks 66 shared cases; `ProblemIdentityTest` compares keyboard, LaTeX and direct trees with independent expression and domain expectations.
- Replace lossy "editor tree -> infix wire string -> Rust re-parse" transport with an unambiguous, versioned **structured AST protocol** across FFI while keeping the live 2D `RowNode` editor and touch ergonomics untouched.
- Render the problem header on `StepsScreen` directly from the Rust core's verified `DisplayAst`, ensuring what the user sees always matches what the verifier proved.
- Fail closed and surface clear disambiguation hints on ambiguous pasted syntax.
- For each shared fixture, compare keyboard, LaTeX, and structured input against an independently specified expression and domain. Check the rendered header for grouping, signs, and exclusions, including cases where distinct inputs could look identical.

### `v3.8.0` — Explicit Editor & UI Finite State Machine (Completed)
- [Interaction replay](docs/ARCHITECTURE.md#editor-and-ui-transitions-v38): `:shared:interactionReplay` passed seeds `0..1999999` including recorded solver responses and snapshot round-trips.
- Model the 2D formula editor, cursor movement, paste pipeline, Smart Undo/Redo, method switching, and sheet transitions as an explicit deterministic state machine `(State, Event) -> State'`.
- Run at least two million seeded action sequences checking cursor validity, AST well-formedness, lossless round-trips, and panic-freedom. Replay from initial state and recorded events, including external responses; shrink failures to the shortest reproducer found.

### `v3.9.0` — Continuous Differential Fuzzing, Interval Oracle & Bilingual Polish (Completed)
- [Reproduction and scope](fuzz/README.md#semantic-campaigns): 2,000,000 canonical polynomial print/parse checks and 10,000 differential cases (seeds 0–4999, three input spellings each), zero disagreements, timeouts or inconclusive results. [Archived RU/EN replay](docs/ROADMAP-v4.md#replaying-the-archived-banks): zero step lints across 352 runs.
- Expand `fuzz/` into continuous **semantic differential fuzzing**: generate randomized and mutated AST/LaTeX inputs and cross-check RustMath against independent CAS backends (SymPy and complementary solvers) plus an independent arbitrary-precision interval evaluator.
- Check `parse(pretty(ast)) == ast` on at least two million canonical, printable trees. Compare normalized semantics for inputs with multiple equivalent spellings.
- Triage each disagreement against the stated domain and assumptions. Record independent evidence for solver defects, reference defects, or convention differences. Report timeouts and inconclusive checks separately; neither counts as agreement.
- Close remaining non-ratcheted RU/EN step-quality lints.

### `v4.0.0` — Hardened End-to-End Release (Completed)
- [Release results and scope](docs/ROADMAP-v4.md#v400-release-results).
- Pass the preceding checks with zero semantic mismatches, replay divergences, invariant failures, or unresolved differential disagreements. Pass all [bilingual audit gates](docs/ROADMAP-v4.md) on 136 regression and 40 previously unseen scenarios in both languages, with zero mathematical errors.

---

## `v4.1.0` → `v5.0.0`: Proof-Carrying Foundations & Problem-Book Mastery

### How solutions should read

Each milestone covers three things together: the problems we solve, the evidence we check, and how the reader can follow the solution.

- Keep one compact walkthrough. Show the operation, the relevant substitution and the result. Keep restrictions, lost cases and checks visible. Put longer calculations in the existing expandable steps and the applicable rule under **Why?**. The earlier three-level selector proposal is retired.
- Prefer structured formulas, aligned equalities and links between changed terms. Reuse captions across methods. Add translated prose only when the notation alone leaves an important choice unclear. Keep all eight languages available offline on Android and Desktop, with LTR mathematics inside RTL layouts.
- When a picture explains a step, link its objects to that step. For example, selecting the roots of a quadratic highlights the corresponding intercepts. Let the reader inspect a point and return to the calculation. Keep the solution readable with the graph collapsed, motion disabled or color cues unavailable.
- Derive exact labels, exclusions and highlighted answers from checked facts. Distinguish sampled coordinates from exact values. Split curves at known gaps and omit geometry that cannot be displayed reliably. A plot cannot certify a claim, infer completeness from a viewport or change the original answer when a parameter moves.

### `v4.1.0` — Certificate Contract & Trust Boundary (Completed)

Design and legacy route inventory: [certificate contract](docs/CERTIFICATES.md).

- Specify versioned claims, domains, assumptions, witnesses, and completeness obligations. Separate witness generation from checking. A valid substitution alone cannot certify a complete solution set.
- Inventory existing proof routes and freeze positive and negative conformance cases. Reject unknown versions, malformed evidence, and missing obligations.
- Finish the eight-language walkthrough review using the [v4 rubric](docs/ROADMAP-v4.md#stage-d-evidence-and-scoring). Preserve first observations and re-inspect changed transcripts and conditional renders. Fix missing arithmetic transitions, misleading captions and unrelated theory before extending these patterns.

### `v4.2.0` — Micro-TCB & Lean 4 Pilot (Completed)

- Deliver one end-to-end slice for univariate polynomial identities over the rationals: independent certificate replay without solver code, bilingual steps, and a Lean 4 proof of checker soundness for the model.
- Check the same claims in both systems, including mutations of coefficients and conclusions. Require zero false acceptances and zero unexplained differences. Record the remaining gap between the model and the executable checker.
- In parallel, extend the existing formula highlights and 2D plot canvas. Pilot step selection, marker inspection and compact phone / wide-screen layouts on linear and quadratic equations, a cancelled factor with a domain exclusion, and an inequality. Check both navigation directions and reset on method or problem changes.
- From `v4.3.0`, every new proof route must ship with a certificate checker, rejection tests, a derivation in all eight languages, and independent oracle coverage.

### Benchmark contract

Target full coverage of **20 books**. Before development, freeze editions, problem IDs, input conventions, eligibility rules, exclusions with reasons, and resource limits. Deduplicate across splits. Use three books per subject for development and seal the fourth for the `v5.0.0` audit. Previously inspected material is regression-only.

Assign each item one outcome. Classify `Invalid`, `Ambiguous`, and `OutOfScope` before running the solver. All other items stay eligible: `Verified` (independently checked), `Unsupported` (no solution produced), `Unverified` (candidate without sufficient evidence), or `Wrong` (incorrect answer presented as certified). Record parse failures, timeouts, verifier rejections, and oracle disagreements separately. A failed run cannot shrink the denominator.

Report counts and ratios per book, per subject, and overall:

| Measure | Definition |
|---|---|
| Raw coverage | Verified / all items |
| Eligible coverage | Verified / eligible items |
| Soundness audit | Wrong / all certified answers; report zero answers as unevaluated |
| Pedagogical coverage | Verified with complete steps in all eight languages / eligible items; also report each language separately |
| Step continuity | Verified walkthroughs with all essential transitions and restrictions visible or accessible / verified walkthroughs reviewed |
| Visual coverage | Problems with a useful step-linked visualization / eligible problems designated for visualization before the run |
| Visual correctness | Checked diagrams consistent with the facts, units, exclusions and answer / diagrams reviewed |
| Presentation quality | Reviewed renders free of clipping, overlap and direction errors / renders reviewed, by platform and locale |
| Blind generalization | The same measures on sealed books, reported separately before any fixes |

Each subject release requires at least **99% eligible coverage per development book**, complete steps in all eight languages for every verified answer, zero wrong or uncertified answers shown as proved, and zero unresolved oracle disagreements. Publish every remaining gap. Keep bulk corpora and manifests offline; track only aggregate results, compact clean-room regressions, and deterministic generators per the [repository policy](PHILOSOPHY.md#5-lean-immaculate-repository).

Freeze visualization eligibility by task type alongside the benchmark. Report sample sizes, missing renders and unreviewed cases; an empty denominator is unevaluated. Block release on a misleading diagram, a lost domain condition, a missing essential transition or an unreadable formula. Exercise pan, zoom, reset and selection on touch and desktop, both themes, reduced motion and Arabic RTL. Keep the existing latency budgets.

### `v4.3.0` — School & Competition Algebra (Problem Books 1–4)
- Cover school and competition problems involving nested radicals, high-degree, symmetric and reciprocal equations, inequalities, multi-branch parameter analysis, nonlinear systems, trigonometry, and elementary number theory.
- Connect graphs to equation roots, intersections, sign charts and excluded endpoints. Link the unit circle to trigonometric solutions. Let parameter sliders explore changes in the number of roots, including degenerate cases.

### `v4.4.0` — Single-Variable Calculus (Problem Books 5–8)
- Cover sequence and function limits, asymptotic expansions, higher derivatives, Leibniz rules, curve analysis, cyclic and parametric integrals, non-elementary substitutions, improper integrals with parameters, and geometric applications.
- Require independent symbolic checks and certified interval bounds where applicable.
- Link one-sided limits, secants and tangents, extrema, monotonicity and asymptotes to their derivations. Show signed integrals, geometric area and adjustable Riemann sums with distinct conventions.

### `v4.5.0` — Linear Algebra & Analytic Geometry (Problem Books 9–12)
- Cover symbolic and $n \times n$ determinants, matrix equations, parametric rank, eigenvalues and eigenvectors, Jordan and spectral forms, orthogonalization, projections, bilinear and quadratic forms, conics, quadric surfaces, and 3D geometry.
- Verify matrix identities exactly and expose row operations and geometric constructions.
- Highlight row/column products and pivots. Visualize vector projections, plane transformations, eigendirections, foci and directrices.

### `v4.6.0` — Multivariable Calculus, Series & Differential Equations (Problem Books 13–16)
- Cover partial and implicit derivatives, Jacobians, constrained extrema, multiple, line and surface integrals, convergence and summation of numerical, functional, Fourier and power series, ODEs and systems, boundary-value problems, and Laplace and Fourier transforms.
- Require verified substitution and compositional step proofs.
- Show level curves, integration regions, partial sums, convergence intervals, direction fields and selected initial-value curves where applicable.

### `v4.7.0` — Complex Analysis, Discrete Mathematics & Probability (Problem Books 17–20)
- Cover complex algebra, roots, elementary analytic functions, residues, combinatorics, recurrences, modular and discrete structures, symbolic probability, and cross-topic university examinations.
- Extend the complex plane with rotations and root geometry. Use event diagrams, discrete distributions and cumulative probability plots where they clarify the calculation.

### `v5.0.0` — Universal Problem-Book Oracle Release
- Freeze the candidate before opening the five sealed books. Apply the same per-book gates to all 20 books. Preserve first-run results, move opened material into regression, and use fresh unseen replacements for subsequent blind audits, including retries.
- Repeat the walkthrough and visualization checks on the frozen candidate. Report blind results separately from improvements made after inspection.

---

## `v5.1.0` → `v6.0.0`: Micro-TCB Distillation & Formal Verification with Lean 4

Compress the verifier into a minimal, formally proved mathematical kernel (the de Bruijn / LCF principle).

### `v5.1.0` — Migrate Remaining Proof Routes to the Micro-TCB
- Separate witness generation cleanly from witness checking: solvers emit explicit proof certificates (substitutions, polynomial identities, Sturm root-isolation certificates, antiderivative witnesses, certified interval enclosures) verified by a compact, isolated **Micro-TCB**.
- Enforce strict isolation so verifier code never shares heuristic shortcuts with solver code.

### `v5.2.0` — Lean 4 (`Mathlib`) Proof-Certificate Exporter & CI Oracle
- Add an optional dev/CI certificate exporter in `math-core` emitting self-contained **Lean 4** proof obligations for algebraic identities, equation/inequality witnesses, derivatives, elementary integrals, and matrix decompositions.
- Verify exported certificates independently with the minimal Lean 4 kernel in CI.

### `v5.3.0` — Formal Lean 4 Axiomatization & Expanded Kani Proofs
- Formalize and prove the core mathematical laws behind the TCB in **Lean 4**: `Domain` / `Constraint` implication lattices over $\mathbb{R}$ and $\mathbb{C}$, pole preservation, certified rational interval arithmetic (`rat_interval`), and soundness of algebraic/radical/logarithmic reductions.
- Expand live-Rust **Kani** bounded model-checking harnesses across all new Micro-TCB gates and arithmetic primitives.

### `v5.4.0` — Direct Rust-to-Theorem Verification Pilot (`Verus` / `Aeneas`)
- Bridge the gap between mathematical model and implementation by proving the core Micro-TCB arithmetic and certificate-checking functions directly from safe Rust via **Verus** and/or **Aeneas** (Rust-to-Lean translation).

### `v6.0.0` — Micro-TCB Release with Scoped Formal Guarantees
- Require independent certificate checking on 100% of `Confidence::Proved` routes. Reject any bypass. Publish a per-route ledger linking checker versions to Lean theorems, bounded Kani checks with bounds, direct implementation proofs, and residual assumptions.
- Freeze the critical arithmetic and checker paths before the pilot and require direct proofs for every path in that set. List unproved code and translation boundaries explicitly. A model theorem or bounded check alone does not establish unrestricted implementation correctness.

---

## `v6.1.0+` & Long-Term Horizon: Platform Expansion & Perpetual Bleeding Edge

The core architecture stays cross-platform by design (one Rust brain, versioned C-ABI/UniFFI boundary, shared `commonMain` behavioral core), while platform targets roll out pragmatically without diluting mathematical depth:

- **`v6.x` — Desktop Application (Candidate — Linux, macOS, Windows)**: polish the existing JVM/Compose Desktop target into a first-class desktop app with full physical-keyboard math shortcuts, resizable multi-pane editor/steps/graph layout, high-DPI TeX rendering, and LaTeX/Markdown/SVG/PNG export.
- **`v7.0+` — iOS Application (Future Horizon)**: long-term native iOS app sharing the exact same Rust core and behavioral state (ProMotion 120 Hz pacing, native gestures and haptics, byte-for-byte identical solutions).
- **Perpetual Bleeding Edge**: in accordance with [PHILOSOPHY.md](PHILOSOPHY.md), every layer remains open to replacement whenever a demonstrably superior language, proof system, or design paradigm arrives.
