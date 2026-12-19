# Parser, keyboard and semantic fuzzing

## Semantic campaigns

From the repository root, with the current release desktop bridge installed:

```sh
RUSTMATH_PRINT_TREES=2000000 cargo test --release -p math-core \
    --test parser_fuzz_regression canonical_printable_roundtrip -- --nocapture
(cd app && ./gradlew :shared:exportAuditClasspath)
uv run fuzz/differential.py --count 5000 > findings.jsonl
uv run fuzz/differential.py --start 9 --count 1
```

The first gate compares canonical expressions after printing and reparsing
polynomials with rational coefficients. The Python campaign accepts `--count 0`
for continuous execution. Each seed generates a problem and a mutation
(change one root or flip a sign). Each is solved three ways: a structural tree
and two paste spellings. The probe never receives expected answers.

The scope is real quadratics with integral roots (including multiplicity) and
exact sums/differences of rationals with positive denominators. SymPy and FLINT
independently compute the solution multiset or value. Arb checks polynomial
residuals and rational enclosures at 192 bits; it cannot establish completeness
on its own. A finite run exits nonzero for any disagreement, timeout or
inconclusive case. stdout is JSONL evidence, stderr contains counts.

During calibration seed 9 exposed a reference conversion issue:
`475/628 + 383/274 = 185337/86036`. Converting the answer to an Arb ball
before containment testing produced a wider enclosure. Comparing the exact
rational against the outward-rounded dyadic endpoints resolves this without
introducing a tolerance.

Dev-only harness. `fuzz/` is excluded from the workspace
(`exclude = ["fuzz"]` in the root `Cargo.toml`), so it never adds
dependencies to the library crates.

## Targets

| Target | Pipeline |
|---|---|
| `parse_protocol` | arbitrary bytes `-> parse_protocol`, depth-budget check |
| `protocol_to_expr` | `parse_protocol -> to_expr -> to_core_node`, node-budget and wire round-trip checks |
| `keyboard_lexer_infix` | braces, groups, keywords, huge digits, Unicode `-> parser + canon` |
| `display_roundtrip` | `parse_protocol -> to_expr -> Display`, bounded length and no `+ -` checks |

## Deterministic regression (CI)

```sh
cargo test -p math-core --test parser_fuzz_regression
```

Runs the pinned `>= 500`-input adversarial corpus
(`crates/math-core/tests/fixtures/parser_fuzz_corpus.txt`) plus
`100_000` deterministic SplitMix64 mutations with zero panics,
zero stack overflows, and zero budget bypasses.

## Release campaign (10,000,000 executions)

```sh
RUSTMATH_FUZZ_ITERS=2500000 cargo test --release -p math-core \
    --test parser_fuzz_regression -- --nocapture
```

Runs `2_500_000` mutations per target (`10_000_000` aggregate).

## LibFuzzer campaign

```sh
cargo install cargo-fuzz
cargo fuzz run parse_protocol
cargo fuzz run protocol_to_expr
cargo fuzz run keyboard_lexer_infix
cargo fuzz run display_roundtrip
```

Seed the corpus directory with the deterministic fixture for continuity
between the pinned regression and open-ended fuzzing.
