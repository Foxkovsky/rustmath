# Mathematical input

RustMath accepts a LaTeX math body. Matching outer `$…$`, `$$…$$`, `\(…\)`
and `\[…\]` are optional. Input is bounded UTF-8. Spans are half-open byte
ranges into the original input. There is no TeX macro expansion, host
execution, alternative string parser or public JSON expression syntax.

## Names and intent

| LaTeX | Interpretation |
| --- | --- |
| `xy` | Two variables multiplied in both modes |
| `\mathit{speed}` | One user symbol |
| `x_1`, `x_{12}`, `\alpha` | Indexed variables and Greek symbols |
| `\pi`, `\mathrm{e}` | Constants, distinct from a variable named `e` |
| `f(x)` | A user call in programmable mode. School mode requests clarification. |
| `\operatorname{f}(x)` | An explicit call in either mode |
| `f\cdot(x)` | A product in either mode |
| `\operatorname{apply}(f,x)` | An explicit application, also available for non-symbol heads |

Unknown control words are errors. An unknown user function remains a
symbolic application. Bare `sin(x)` is ambiguous. Use `\sin(x)` for the
trigonometric function. An inverse function such as `\arcsin(x)` differs
from the reciprocal `(\sin(x))^{-1}`. Use an explicit base with
`\log_{2}(x)` or write `\ln(x)`. Parenthesize multi-factor function
arguments, as in `\sin(2x)`.

## Precedence and domain

Powers bind more tightly than a leading minus. `-x^2` and `(-x)^2` have
different trees. Group multi-token exponents in braces. Prefer
`\frac{1}{2x}` or `\frac{1}{2}\cdot x` to the ambiguous `1/2x`.
Decimal literals denote exact decimal values. Fraction and root operations
stay in the graph even when their arguments can be reduced immediately.

For real comparisons `x^{2/6}` uses the reduced exponent `1/3`.
It can be negative, whereas `\sqrt[6]{x^2}` is always nonnegative.
Use a positive integral index for `\sqrt[n]{x}` and a constant rational
exponent for powers. Negative exponents require a nonzero base.
The [real power rules](CERTIFICATES.md#magnitudes-of-real-powers)
retain the domain of every inner expression. For example
`\frac{x-1}{\sqrt{x}-1}=\sqrt{x}+1` excludes `x = 1`. See
[arithmetic with square roots](RUST_API.md#arithmetic-with-square-roots)
for comparisons of sums, quotients and nested radicals.

For [logarithmic comparisons](RUST_API.md#logarithmic-comparisons)
group the base with braces. In `\log_{x+1}(2)` the variable occurs
in the base, so `x = 0` is excluded. In `\ln(x+1)` it occurs in the
argument, so the value at zero is defined and equals zero.

In school mode an unsigned positive integer followed by a proper positive
numeric fraction forms one mixed numeral. For example `-2\frac{1}{3}`
means `-(2+\frac{1}{3})`. Canonical LaTeX always spells out the addition.
Write `2\cdot\frac{1}{3}` for multiplication. Programmable mode requests
an explicit operation for adjacent whole and fractional numerals.
In either mode use an explicit operation for a zero whole part, a zero
numerator or an improper numeric fraction. Symbolic coefficients like
`2\frac{x}{3}` remain products. A digit serving as a TeX argument or
exponent is separate, as in `x^2\frac{1}{3}`.

For nested absolute values use `\left| … \right|` or `\lvert … \rvert`
to make the direction of each delimiter explicit. For example
`\left|x^2-3\left|x\right|+1\right|` has a product inside the outer
absolute value. A plain `|` after a factor closes a plain-bar group
at the same nesting level.

The parser accepts absolute values, indexed roots, comparisons, chains,
logical connectives, number sets, finite sets, matrices and systems in
`cases` environments. A comparison chain represents a conjunction of
adjacent comparisons. Matrix rows must have the same number of entries.

`\operatorname{require}(v,a,b)` keeps the value of `v` only where the
scalar arguments `a` and `b` are both defined. A single argument after `v`
also suffices. For example, `\operatorname{require}(1,\frac{1}{x})` is
undefined at zero. This notation preserves the domain of strict arguments
that disappear during expansion of a user definition. It does not add a
premise to the question.

## Programmable expressions

Examples of supported syntax include `x \mapsto x^2`,
`\operatorname{map}(f,\operatorname{list}(1,2))` and
`\operatorname{replace}(f(a,a),f(\square_u,\square_u),\square_u)`. The parser
recognizes these forms without executing them. Consult the operation
capabilities for evaluation support.

In programmable mode, a definition accepts a user name or a signature
such as `f(x,y)` with distinct parameters. The body is a separate LaTeX
expression. Arguments are evaluated in the calling environment before
simultaneous substitution.

| Input | Meaning |
| --- | --- |
| `\operatorname{diff}(f(t),t)` | Differentiate a rational value before substituting the actual parameter |
| `\operatorname{simplify}(t/t)` | Normalize a rational function and keep its original exclusions |
| `\operatorname{let}(a,2,a+1)` | Bind `a` only inside the last argument |
| `\operatorname{apply}(x\mapsto x^2,3)` | Apply a lexical closure |
| `\operatorname{map}(f,\operatorname{list}(1,2))` | Apply `f` to every element |
| `\operatorname{apply}(\operatorname{compose}(g,f),x)` | Compute `g(f(x))` |
| `\operatorname{if}(n=0,1,n\cdot f(n-1))` | Body of a delayed recursive factorial |

A branch requires a closed rational comparison. Only the chosen arm
executes. A lambda body waits for application. A list evaluates all
elements. When `g(t)` is the constant `1`, evaluating `g(1/x)` still excludes
zero. Expansion can introduce `\operatorname{require}` to carry this
restriction, including when a local binding discards the argument.
Recursion, including cycles between definitions, consumes the same
depth, work and storage budget as the rest of the query.

### Structural replacement

`\operatorname{replace}(x-x,\square_u-\square_u,0)` matches the two
occurrences of `x` with the same placeholder. The two sides of a rule
can also be grouped as `\operatorname{rule}(pattern,template)`.
Write `\square_u` on both sides to use a matched term. Every ordinary
symbol in a pattern or template is literal. Templates are quoted and
cannot call program instructions. The subject is evaluated first.

Matches are syntactic, top down and outermost. An equal subgraph is
processed once across all its occurrences. Heads are fixed. Matching
does not cross closures or introduce binders. A replaced term is never
examined again during that pass. Evaluation retains the original scalar
domain as an additional requirement. A new denominator may restrict the
result further. To check a claimed equality, compare the original and
the replacement with the strict goal. The replacement itself gives no
such evidence.

## Describing a selected root

`\operatorname{Root}\left(t^3 - 2,(1,2)\right)` describes a root by
its polynomial and a strict open interval. The two endpoints belong
inside one pair of parentheses. The parser preserves three operands
under a dedicated head, separate from the indexed radical `\sqrt[n]{x}`.
An operation accepting a point must check the polynomial and prove
uniqueness before relying on such a description. A parsed expression
alone makes no existence or uniqueness claim.

## Replay

The canonical printer uses explicit multiplication, grouped exponents and
unambiguous function calls. Printing then parsing must reproduce the same
structural expression, including the argument order. Whitespace, redundant
groups and equivalent typography can change. Keep the original source for
diagnostics and editing.

Run `cargo test -p math-parse` for generated and directed checks. To replay
an independent set of original LaTeX strings, set `RUSTMATH_LATEX_CORPUS`
to a NUL-separated UTF-8 file and run
`cargo test -p math-parse --test corpus -- --ignored --nocapture`.
The report separates accepted syntax from ambiguity and unsupported forms.
A structural round trip alone does not establish mathematical truth.
