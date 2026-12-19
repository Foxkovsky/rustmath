# RustMath Roadmap: v3.0.0 → v4.0.0

## Vision & Objective

Through `v3.0.0` and subsequent symbolic-corpus hardening, RustMath achieved high solver breadth and independent step verification across 22 mathematical domains and 189 subtopics (see [TOPIC-COVERAGE.md](TOPIC-COVERAGE.md)).

The **`v4.0.0`** milestone shifts the focus from pure symbolic coverage to **end-to-end human usability, input fidelity, and pedagogical excellence** across **both Russian (`RU`) and English (`EN`)** locales:

1. **Lossless LaTeX Paste**: Copying textbook or web LaTeX into the editor produces the exact intended 2D AST and solver protocol, including regional notation (`tg`, `ctg`, `lg`, decimal comma, division colon, mixed fractions, systems, matrices, calculus operators).
2. **Ergonomic Touch-Keyboard Input**: Every curated problem across all 22 domains is 100% reachable using only the real three-sheet mobile keyboard (`123`, `ƒ`, `abc`, flick-up, long-press, and cursor controls) with bounded edit cost and zero cursor traps.
3. **Clear, Self-Contained Step Explanations**: Every transition on `StepsScreen` (vertical derivation spine, expanded before/after transition slides, diff highlights, inline calculations, sign charts, `Why?` theory sheets, `Explain how` drill-downs, alternative methods, and plots) is mathematically rigorous, free of logical leaps, free of raw plaintext or locale leaks, and naturally phrased in both `RU` and `EN`.
4. **Resilient Error & Recovery UX**: Incomplete input, ambiguous parameters (`NEEDS_ASSUMPTION`), action switches (`Solve` ↔ `Analyze function`), domain errors, and out-of-scope problems always guide the user cleanly without dead ends.

---

## End-to-End Verification Methodology

### v4.0.0 release results

The in-house review covered 136 regression cases and the separately frozen
40-case sample in both languages. The original, previously viewed holdout
added 80 regression runs outside the scores below.

| Check | Result |
|---|---|
| Valid problems | 316/316 verified responses across 22 domains |
| Recovery | 36/36 expected rejections and successful recovery probes |
| Keyboard compared with paste | 320/320 semantic matches, maximum 26 gestures (budget 30) |
| Visual checks | 180 conditional renders in the scored cohort; zero automated findings in all 432 runs |
| Stage D | 352 current records, no remaining P0/P1 findings in this review |
| Local verification | `make ci` (4,427 tests), `cargo test -p math-oracle`, 354 desktop tests, Kotlin modularity |
| Android | ARM64 and x86_64 release builds, version code 19; x86_64 emulator restored input and showed `2 + 3 · 4 → 2 + 12 → 14` |

The keyboard count includes all valid cases and both frozen rejection cases
in both languages. The 16 archived recovery scenarios use controller probes.
Stage D scores are internal judgments, not independent review. The lowest
domain mean was error recovery in both languages (RU 4.556, EN 4.565).

| Locale | C1 | C2 | C3 | C4 | C5 | C6 |
|---|---:|---:|---:|---:|---:|---:|
| RU | 5.000 | 4.790 | 4.858 | 4.261 | 4.972 | 4.415 |
| EN | 5.000 | 4.790 | 4.915 | 4.261 | 4.972 | 4.415 |

The offline archive retains `frozen-684ff20/first/` and `frozen-684ff20/stage-d.jsonl`
(review SHA-256 `3828b7aea9de8af2ce2410dec79b480f058e42027ef01d546cc1c3e623a391d7`).
Remaining suggestions include exposing intermediate polynomial quotients and
shortening repeated calculations in dense cards.

### Replaying the archived banks

With the scenario archive (`banks/` and `runs/`), an installed desktop bridge and
the classpath from `./gradlew :shared:exportAuditClasspath` in `app/`, run
`python app/scripts/check_bilingual.py ARCHIVE` from the repository root. Reports,
transcripts and selected renders go to `app/shared/build/bilingual/`.
The check requires both locales for each ID, no step lints, matching verified
problems, domain spans and answers for keyboard and paste (at most 30 gestures),
and the expected rejection code on each error case. Recovery replays target
selection, a mode change, supplying missing data or clearing and re-entering
input in the controller. The archived 40 cases have prior results and are
regressions; rerunning them cannot establish a fresh blind evaluation.

### Frozen release sample

`python app/scripts/check_bilingual.py FROZEN_JSONL` checks the pinned digest
before replaying the separate offline bank prepared at `684ff20`. It contains
38 problems across 22 domains and two recovery cases, with gestures and expected
mathematical outcomes fixed before execution. These are new in-house cases,
not an external evaluation. The runner compares input paths and rejection
codes; the mathematical notes and rubric still require review.

First run: 76 verified responses and four expected rejections, no step lints,
42 conditional renders, at most 22 gestures. The original comparator marked
all four rejections as mismatches because it required a proved answer. After
checking identical structural inputs and errors for rejected cases, 80/80
input pairs matched. The first run remains separate from subsequent replays.
Review found a one-step arithmetic explanation for a polynomial cancellation
despite the clean lint result.

### Stage D evidence and scoring

After both `check_bilingual.py` runs, generate a blank review file outside
the repository. Keep completed reviews separate from regenerated templates.

```sh
python app/scripts/release_rubric.py > "$NEW_REVIEW_FILE"
python app/scripts/release_rubric.py "$COMPLETED_REVIEW_FILE"
```

The 352 records cover 136 regression cases and 40 frozen cases, in RU and EN.
Inspect the matching transcript and any PNG in `app/shared/build/bilingual/`
(`frozen/` for the release sample). Enter six integer `scores` in C1–C6
order, an `observation` citing the specific step or recovery behavior,
and a recommendation (`surface`, `change`, `impact` and `effort`, the last
two rated `low`, `medium` or `high`). List unresolved P0/P1 issues in
`blockers`. For rejections assess the explanation and recovery path rather
than requiring a solution to an invalid problem.

The checker binds each review to the case, transcript and rendered image.
Missing, duplicate, stale and unscored records fail. C1 must be 5 and C2,
C3 and C5 at least 4 for each evaluation. The 4.5 mean is checked separately
for every domain and locale. Automated lints do not supply rubric scores.

### Release methodology

Every curated scenario in the `v4.0.0` audit matrix is verified through four mandatory stages in **100% `RU` and 100% `EN`**:

1. **Stage A — LaTeX Paste Fidelity**: Paste raw LaTeX through `TextToAstParser` + `SmartPasteNormalizer`, serialize via `ProtocolSerializer`, parse and solve via `math-ffi`, and assert canonical AST/answer equivalence.
2. **Stage B — Physical Keyboard Entry**: Clear the editor and type the same problem through a strict physical-keyboard session restricted strictly to gestures available on `MathKeyboardLayouts` (`SwitchTab`, visible `Tap`, `FlickUp`, `LongPress`, and control-row navigation). Record reachability, protocol match against Stage A, total keystrokes, tab switches, and cursor-navigation cost.
3. **Stage C — Headless Steps Screen Inspection & Automated Lints**: Drive `StepsScreen` view models (`StepSpineMapper`, `SpineWalkState`, `WhySheet`, drill-down targets, footer, and plots) to emit a deterministic full-screen transcript and run automated lints:
   - **Plaintext-leak lint**: detects raw formula syntax inside `TextSpanDto.Text` instead of `TextSpanDto.Math`.
   - **Locale-leak lint**: detects untranslated English strings in `RU` output (and vice versa).
   - **No-op step lint**: flags identical `before == after` steps lacking an explicit structural transformation.
   - **Dead-affordance lint**: flags empty `Why?` sheets or empty drill-down panels.
   - **Display-fallback lint**: flags missing `DisplayNodeDto` or missing `DiffRoleDto` highlights on algebraic rewrites.
   - **Conditional Skia visual render**: automatically renders headless `ImageComposeScene` PNG snapshots for high-risk visual layouts (multi-story fractions, matrices, sign charts, wide formulas, interactive plots, and spot-checked samples).
4. **Stage D — Structured Pedagogical & UX Rubric**: Evaluate every scenario's rendered steps transcript (plus any visual snapshots) on a 1–5 scale across six dimensions:
   - **C1. Mathematical Rigor & Completeness** (domain guards, extraneous roots, parameter case splits, exact answer) — `< 5` is a **P0** blocker.
   - **C2. Step Continuity (Zero Teleports)** (explicit substitutions and intermediate arithmetic) — `<= 3` is **P1**.
   - **C3. Language Clarity & Naturalness** (idiomatic `RU`/`EN` mathematical prose, clear motivation for each move) — `<= 3` is **P1**.
   - **C4. Depth of `Why?`, Drill-Downs & Methods** (substantive theory cards, distinct alternative methods) — `<= 3` is **P2**.
   - **C5. TeX Typography & Visual Presentation** (no plaintext leaks, clean sign normalization, legible diff emphasis, no layout clipping) — `<= 3` is **P1**.
   - **C6. Steps Screen UX & Cognitive Load** (balanced step granularity, clean spine-vs-drilldown split, informative solution footer) — `<= 3` is **P2**.
   - **Actionable UI/UX Recommendations**: Alongside numerical scores and defect tickets, every evaluation records concrete, surface-specific UI/UX enhancement proposals (`steps_spine`, `step_transition_card`, `why_sheet`, `drilldown_overlay`, `method_picker`, `solution_footer`, `plot_card`, `editor_canvas`, `keyboard_layout`, `error_recovery`) tagged by impact and effort — capturing high-value usability improvements even on mathematically passing solutions.

All defects and UI/UX recommendations are clustered by root cause and surface, prioritized by recurrence and impact/effort, fixed systemically, locked with permanent unit/snapshot/render regression tests, and re-verified before closing each wave.

---

## Curated Audit Matrix (120 Core + 16 Error/Recovery + 40 Holdout)

Every case is evaluated in **both `RU` and `EN` (100% bilingual coverage)**:

- **120 Core Scenarios** (`240` bilingual evaluations) spanning all 22 active domains across three difficulty tiers (*school/basic*, *exam/standard*, *university/edge case*).
- **16 Error & Recovery UX Scenarios** (`32` bilingual evaluations) covering partial expressions, invalid syntax, division by zero, `NEEDS_ASSUMPTION` variable selection, `Solve` ↔ `Analyze function` switching, and out-of-scope tasks.
- **40 Blind Holdout Scenarios** (`80` bilingual evaluations) reserved exclusively for the final `v4.0.0` release gate.

| Wave | Release | Domains Covered | Core Cases | Bilingual Evals |
|---|---|---|---:|---:|
| Prep | `v3.1.0` | Universal LaTeX Paste + Headless QA Harness + Bank Assembly | — | — |
| Wave 1 | `v3.2.0` | `arithmetic` (6), `number-theory` (3), `linear` (5), `quadratic` (6), `expressions`/`polynomials`/`radicals`/`literal` (6) | 26 | 52 |
| Wave 2 | `v3.3.0` | `equations` (10), `inequalities` (7), `systems` (6), `parametric` (5) | 28 | 56 |
| Wave 3 | `v3.4.0` | `trigonometry` (10), `functions & plotting` (6), `conics` (4) + **Error & Recovery UX (16)** | 20 (+16) | 40 (+32) |
| Wave 4 | `v3.5.0` | `limits` (5), `derivatives` (6), `integrals` (8), `area` (2), `odes` (5) | 26 | 52 |
| Wave 5 | `v3.6.0` | `matrices` (7), `vectors` (3), `complex` (4), `combinatorics` (3), `series` (3) | 20 | 40 |
| Polish | `v3.7.0` → `v3.9.0` | Cross-cutting keyboard ergonomics, typography, `Why?` coverage & `RU`/`EN` style unification | All 136 | 272 |
| Release | `v4.0.0` | Final blind holdout verification (`40` unseen scenarios across all domains) & release packaging | 40 holdout | 80 |
| **Total** | | **22 domains + Error/Recovery UX + Holdout** | **120 + 16 + 40** | **352** |

---

## Milestone Plan

### `v3.1.0` — Universal LaTeX Paste & Headless E2E QA Harness

**Scope**
- Upgrade `TextToAstParser` and `SmartPasteNormalizer` to support full textbook/web LaTeX import:
  - Standard & regional function commands: `\sin`, `\cos`, `\tan`, `\cot`, `\sec`, `\csc`, `\arcsin`, `\arccos`, `\arctan`, `\sinh`, `\cosh`, `\tanh`, `\ln`, `\log`, `\exp`, `\tg`, `\ctg`, `\arctg`, `\arcctg`, `\lg`, plus power-on-head forms (`\sin^2 x`, `\cos^3(2x)`) and explicit bases (`\log_2(x)`, `\log_{10}(x)`).
  - Calculus & discrete operators: `\lim_{x \to a}`, one-sided limits (`a^+`, `a^-`), `\sum_{i=1}^{n}`, `\int_a^b ... dx`, `\frac{d}{dx}`, `\frac{d^2}{dx^2}`, `\dfrac`, `\tfrac`.
  - Structured environments: `\begin{cases}...\end{cases}` (systems), `\begin{pmatrix/bmatrix/vmatrix}...\end{...}` (matrices & determinants), `\binom{n}{k}`, `\left|...\right|`, `\pm`, `\mp`, inline/display math wrappers (`$...$`, `$$...$$`, `\(...\)`, `\[...\]`), mixed fractions (`2\frac{1}{3}`), and regional separators (`2,5`, `:`).
- Add `StrictKeyboardSession` to the shared editor module: enforces active-tab visibility for every tap/flick/long-press and emits edit-cost metrics (`taps`, `tabSwitches`, `arrowMoves`, `reachable`, `protocolMatch`).
- Add a headless desktop CLI/test runner that compiles the native bridge once and executes batch scenarios (`paste`, `strict-keyboard`, `steps-transcript`, `auto-lints`, and conditional `ImageComposeScene` PNG capture) with fast per-scenario turnaround.
- Assemble and freeze the 120-scenario core bank + 16 error/recovery scenarios (and isolate the 40 holdout scenarios separately).

**Exit Gate (`v3.1.0`)**
- LaTeX paste round-trip passes on >= 98% of the 120-scenario bank with zero panics.
- Headless runner produces deterministic transcripts and automated lint reports in both `RU` and `EN`.
- `make ci` and `./gradlew :shared:desktopTest` pass cleanly.

---

### `v3.2.0` — Wave 1: Foundations, Number Theory & Core Algebra

**Scope**
- Execute full Stage A–D audit on all 26 Wave 1 scenarios (`52` `RU`/`EN` evaluations):
  - `arithmetic` (mixed fractions, nested fractions, decimals & `RU` commas, powers/roots, order of operations).
  - `number-theory` (GCD/LCM, prime factorization, modular arithmetic).
  - `linear` (one-step, distributive, fractional, variables on both sides, identity/contradiction).
  - `quadratic` (monic multi-method, irrational formula roots, double root, complex/no-real, unnormalized fractional).
  - `expressions` / `polynomials` / `radicals` / `literal` (expand, factor, rational simplification, radical rationalization, literal formula solving).
- Cluster findings by root cause and fix all P0/P1 defects in paste parsing, keyboard layout/cursor handling, `math-steps` intermediate substitutions, `Why?` cards, and `RU`/`EN` phrasing.
- Lock every fix with tracked regression tests (paste tests, strict-keyboard scenario tests, step snapshots).

**Exit Gate (`v3.2.0`)**
- `0 P0`, `0 P1` across all 52 Wave 1 evaluations.
- 100% physical-keyboard reachability; mean rubric score >= `4.3 / 5.0` per domain in both `RU` and `EN`.

---

### `v3.3.0` — Wave 2: Advanced Equations, Inequalities, Systems & Parameters

**Scope**
- Execute full Stage A–D audit on all 28 Wave 2 scenarios (`56` `RU`/`EN` evaluations):
  - `equations` (radical with extraneous root check, rational with domain exclusions, absolute value, exponential, logarithmic with ODZ, higher-degree polynomial, two-fraction).
  - `inequalities` (linear, quadratic, rational with sign chart, radical/absolute-value, compound).
  - `systems` (2×2 substitution/elimination, 3×3 linear, nonlinear, inconsistent/dependent).
  - `parametric` (linear/quadratic equations and inequalities triggering `NEEDS_ASSUMPTION` and `CaseSplit` drill-downs).
- Focus areas: keyboard usability for systems (`{ sys` + add-row), sign-chart visual clarity, extraneous-root and domain-guard pedagogy, and case-split readability.

**Exit Gate (`v3.3.0`)**
- `0 P0`, `0 P1` across all 56 Wave 2 evaluations.
- 100% physical-keyboard reachability for systems and inequalities; visual verification of sign charts and case-split drill-downs.

---

### `v3.4.0` — Wave 3: Trigonometry, Functions, Conics & Error/Recovery UX

**Scope**
- Execute full Stage A–D audit on 20 core scenarios (`40` evaluations) + **16 Error & Recovery UX scenarios (`32` evaluations)**:
  - `trigonometry` (exact values, identities, basic & quadratic trig equations, `RU` `tg`/`ctg`/`arctg` notation, periodic solution families `2\pi k`, inverse trig).
  - `functions & plotting` (domain, parity, intercepts, asymptotes, extrema, monotonicity, plot-to-steps synchronization).
  - `conics` (circle, parabola, ellipse, hyperbola standard-form analysis).
  - **Error & Recovery UX** (incomplete input, malformed syntax, division by zero, `NEEDS_ASSUMPTION` target-variable picker, action switching between `Solve` and `Analyze function` on failure, clean messaging for out-of-scope problems).
- Focus areas: consistent `RU` trigonometric notation across keyboard, editor, steps, and `Why?` cards; zero stuck UI states on action-mode errors.

**Exit Gate (`v3.4.0`)**
- `0 P0`, `0 P1` across all 72 Wave 3 evaluations.
- Zero dead-end error states; headless visual confirmation of plots and `RU`/`EN` trig typography.

---

### `v3.5.0` — Wave 4: Calculus & Differential Equations

**Scope**
- Execute full Stage A–D audit on all 26 Wave 4 scenarios (`52` `RU`/`EN` evaluations):
  - `limits` (`0/0`, `\infty/\infty`, L'Hôpital, one-sided, trigonometric/exponential equivalents).
  - `derivatives` (product/quotient, chain rule, implicit, higher-order, logarithmic, trig/inverse-trig).
  - `integrals` (direct, `u`-substitution, integration by parts, partial fractions, trig substitution, definite Newton–Leibniz, improper).
  - `area` (under curve, between two curves).
  - `odes` (separable including differential-form paste, linear 1st-order integrating factor, Bernoulli/exact, 2nd-order constant coefficients, initial-value problems).
- Focus areas: cognitive-load management on multi-stage derivations (clean main spine vs `Explain how` sub-proofs), explicit substitution variable definitions (`u = ...`, `du = ...`), and clear explanation of integration constants (`C_1`, `C_2`).

**Exit Gate (`v3.5.0`)**
- `0 P0`, `0 P1` across all 52 Wave 4 evaluations.
- All calculus templates (limits, definite/indefinite integrals, derivatives) 100% reachable with bounded navigation cost on the physical keyboard.

---

### `v3.6.0` — Wave 5: Higher Math (Matrices, Vectors, Complex, Combinatorics, Series)

**Scope**
- Execute full Stage A–D audit on all 20 Wave 5 scenarios (`40` `RU`/`EN` evaluations):
  - `matrices` (arithmetic, 2×2 & 3×3 determinant, inverse, Gaussian elimination / RREF, rank, eigenvalues & eigenvectors).
  - `vectors` (dot product, cross product, norm/angle/projection).
  - `complex` (arithmetic/division, polar/trigonometric form, De Moivre powers, roots of unity).
  - `combinatorics` (permutations, combinations `\binom{n}{k}`, binomial expansion).
  - `series` (arithmetic/geometric sums, convergence tests, Taylor/Maclaurin series).
- Focus areas: matrix cell navigation and resizing ergonomics on the mobile keyboard; Skia visual verification that wide matrices and multi-term series never clip or overlap.

**Exit Gate (`v3.6.0`)**
- `0 P0`, `0 P1` across all 40 Wave 5 evaluations.
- Visual Skia confirmation for all matrix and wide-formula layouts.

---

### `v3.7.0` → `v3.9.0` — Cross-Cutting UI/UX Enhancements, Keyboard, Typography & `Why?` Polish

The [release roadmap](../ROADMAP.md) defines the engineering gates. Audit rendered problem identity with structured transport in `v3.7.0`, keyboard and navigation behavior with deterministic replay in `v3.8.0`, and bilingual polish with differential testing in `v3.9.0`.

**Scope**
- Deliver prioritized cross-surface UI/UX recommendations gathered across Waves 1–5 (visual hierarchy, progressive disclosure between main spine and drill-downs, footer readability, microcopy clarity, and touch ergonomics) and resolve all remaining systemic P2/P3 defects:
  - Keyboard edit-cost optimizations and cursor-navigation edge cases.
  - Complete `Why?` theory-card coverage (eliminating missing formulas or generic descriptions).
  - Unified `RU`/`EN` mathematical style guide across `math-steps` and app UI strings.
  - Elimination of all remaining automated-linter warnings (plaintext leaks, locale leaks, display fallbacks, missing diff highlights) across the entire 136-scenario bank.
  - Smooth step expansion, scroll stability, and theme parity (Light & Dark).

**Exit Gate (`v3.9.0`)**
- Zero automated-linter warnings across all 272 bilingual evaluations (`136` scenarios × `RU`/`EN`).
- Full regression sweep of Waves 1–5 confirms zero backslides.

---

### `v4.0.0` — Blind Holdout Verification & Release

**Scope**
- Run the complete Stage A–D audit on the **40 unseen holdout scenarios** (`80` bilingual `RU`/`EN` evaluations) spanning all 22 domains plus error-recovery flows.
- Fix any residual blocker uncovered by holdout testing and lock it with regression tests.
- Run the full local verification suite:
  - `make ci` (`fmt`, `lint`, `modularity`, `test`, `matrix-check`)
  - `cargo test -p math-oracle` (SymPy differential suite)
  - Desktop JVM & headless Compose Skia visual regression suite (`./gradlew :shared:desktopTest`)
  - Mobile release builds and smoke verification
- Tag **`v4.0.0`**.

**Final Release Gate (`v4.0.0`)**
- **Correctness**: `0 P0`, `0 P1` across both the 136-scenario regression bank and the 40-scenario blind holdout (`RU` + `EN`).
- **LaTeX Paste**: accept at least `98%` of valid, unambiguous in-scope cases across both banks; require exact semantic equivalence for every accepted case and explicit disambiguation for ambiguous input.
- **Physical Keyboard**: `100%` reachability across all domains with verified edit-cost budgets.
- **Pedagogy & UX Quality**: mean rubric score >= `4.5 / 5.0` in every domain across both `RU` and `EN`, with zero plaintext, locale, or layout clipping defects.
- **CI & Hygiene**: 100% green `make ci`, desktop test suite, and release build verification.
