# RustMath roadmap

The first product on the new architecture checks mathematical reasoning over
the Model Context Protocol. The native Rust library and the tutoring
application use the same semantics. Development versions may change contracts
and temporarily suspend parts of the application. A transition must preserve
user data. See the [migration ledger](docs/known-gaps.md) for what works now.

## Release criteria

| Target | Evidence required before release |
| --- | --- |
| 5.0 alpha | Enforced crate boundaries, immutable expressions with occurrence spans, bounded contexts and one Rust LaTeX parser. Round-trip tests cover precedence, ambiguity and shared subexpressions. |
| 5.0 beta | A local `math-mcp` server can check supplied steps and chains, identify a lost root or a domain change, return a witness and replay independent evidence. Exercise real clients and resource limits. |
| 5.0 | Stable native Rust API, documented protocol capabilities and certificate formats, reproducible independent replay, explicit limitations, adversarial and performance results. |
| 5.1 | One complete Tutor topic uses the shared input, solver and evidence, includes localized explanations and visualization, and passes UI and accessibility checks. Start integration as soon as the server works. |
| 5.2 | Consolidate exact rational and polynomial operations, factorization, cancellation, substitution and univariate sign charts. Remove superseded consumers. |
| 5.3 | Real algebraic numbers with isolating intervals, multivariate elimination, systems and exact matrix operations with checkable residuals. |
| 5.4 | Explicit parameter cells, degenerate cases and quantifier coverage. Introduce real algebraic decomposition where the evidence can be checked. |
| 5.5 | Outward-rounded interval and ball arithmetic, certified error bounds and numerical solvers with stated convergence conditions. |
| 5.6 | Programmable contexts, delayed definitions, lexical scope, bounded recursion, pattern matching, conditional rewrites, lists and composition. Evaluate equality saturation on measured workloads. |
| 6.0 | Integrated programmable mathematics platform, Tutor and protocol products with documented coverage and resource profiles. |

These are acceptance criteria. Development of a later capability can start
earlier when it replaces a private implementation or enables a complete test.
See [CHANGELOG.md](CHANGELOG.md) for prior releases.

## First proof workflow

1. Parse LaTeX, identify targets, show the interpretation and bind assumptions.
2. Check identities and partial functions, including removable singularities.
3. Solve linear and quadratic equations over the reals. Expose candidates,
   exact witnesses, excluded points and completeness.
4. Distinguish equivalence from implication. Detect lost roots, validate
   reverse inclusion and require coverage of every case split.
5. Offer `parse`, `check_equivalence`, `verify_step`, `verify_chain` and
   `find_counterexample` on standard input and output. Extend the same
   operations with evaluation, simplification, transformation, solving,
   analysis, certificate verification and Lean export.
6. Add explicit context handles, snapshots and independent branches.
   Validate changes by replaying the dependent proof. Provide bounded
   jobs and optional Streamable HTTP separately from the local default.

## Moving the existing system

The historical implementation remains a source of mathematical algorithms,
fixtures and comparison data during transfer. The [architecture](docs/ARCHITECTURE.md)
defines dependency direction. For each family, record the old consumers, the
replacement and the remaining semantic gaps. Compare answers against original
LaTeX and independent expectations, then retire the old path after its last
caller moves. Do not extend release-specific dispatch.

The twenty planned problem collections are held-out measurements. Their
coverage is reported by domain, input quality, unsupported case, wrong answer
and explanation quality. No percentage of a collection is a release condition.
