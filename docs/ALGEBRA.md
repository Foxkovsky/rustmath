# Exact algebra

`math-algebra` is an internal producer of mathematical candidates. Its
algorithms operate on exact rationals with caller-supplied budgets. See the
[native API](RUST_API.md) for supported operations and the
[proof boundary](CERTIFICATES.md) for how a caller obtains a checked result.

## Real algebraic values

A value consists of a rational number or a square-free defining polynomial
and a strict rational isolator. Rational reconstruction uses the leading
coefficient bound after clearing denominators. A representation need not
be unique. [Comparison](CERTIFICATES.md#comparing-exact-real-values) and
sign evaluation use polynomial gcds and exact interval refinement.

## Column elimination

`ColumnBasis` accepts vectors over the rationals one at a time. It keeps
independent vectors in insertion order. For a dependent input it returns
the unique coefficients in the current basis. A failed operation leaves
the basis unchanged. This allows clients to stop at the first linear
relation between successive vectors without constructing a square matrix.

The implementation uses a column-wise version of fraction-free Gaussian
elimination. The [factorization with pivot permutations](https://arxiv.org/abs/1603.03565)
applies to rectangular matrices of deficient rank. A related
[analysis of common factors](https://link.springer.com/article/10.1007/s11786-020-00495-9)
discusses the choice of pivots. Here the order of the columns matters.
Only the pivot rows are chosen during elimination. Among nonzero residuals
the producer prefers a small bit length and breaks ties by row index.

Clear the denominators of each column with its own positive scale `sⱼ`.
Write `d₀ = 1` and `dₖ` for the signed pivot at elimination step `k`,
using one-based indices. Before the step the pending column is `v`.
Let `h` be its entry in the pivot row. For each active row `j` update

```text
vⱼ ← (dₖ vⱼ − Lⱼₖ h) / dₖ₋₁
```

The quantities in the numerator come from bordered minors. Division
must leave an integer, even when `h` vanishes. The implementation checks
this invariant. A zero residual yields a dependency by triangular back
substitution, with column scales removed at the end.

For accepted columns `I` and pivot rows `P`, both in acceptance order, the
stored triangular factors satisfy

```text
A[P,I] diag(sᵢ) = L D⁻¹ U
Dₖₖ = dₖ₋₁ dₖ
```

The returned minor factors have unit lower diagonal. Divide column `k`
of `L` by `dₖ` and entry `(k,j)` of `U` by `dₖ₋₁ sⱼ`. The strict lower
part and the upper triangle fit in one square array. Their product equals
the original rational minor, with no remaining column scale.

## Rectangular systems

`solve_linear` accepts a nonempty rectangular coefficient matrix and
a matching right-hand side. There is no fixed dimension cutoff. The work,
allocated bytes, bit size of intermediates and cancellation checks apply
throughout. One pivot search uses at most the height of the matrix.
For `m` equations, `n` unknowns and rank `r` the elimination uses
`O(m n (r+1))` rational operations. Their cost depends on coefficient size.

If the right-hand side lies in the column span, the proposed result
contains a particular solution, a direction per free variable and a
full-rank pivot minor. Each direction has one unit free coordinate
and zero in the others. If the right-hand side leaves a nonzero
residual, a backward pass over the stored lower factor constructs
a row functional `y` with `y A = 0` and `y b = 1`. Either result is
independently testable using matrix products alone.

`LinearSystem::read` extracts coefficient rows from an immutable graph.
Each scalar maps a constant and a sparse list of terms to a variable
order. Addition merges terms, scaling removes zeros, and the final
consumer of a subexpression can reuse its map. The original form of
each input is independently checked using dense coefficient vectors in
[the affine replay kernel](CERTIFICATES.md#version-2-affine-spaces).

## Row reduction and determinant

The same column stream gives the unique reduced row echelon form.
Map each independent column to the next unit vector. Each dependent
column has coordinates supported only on earlier pivots. These images
are attained by an invertible row operation, since one can extend the
selected columns to a basis. All remaining rows are zero. With an
augmented matrix the last column is a pivot exactly for an inconsistent
system.

For a square matrix a missing pivot means a zero determinant. Otherwise
the last fraction-free pivot gives the determinant of the scaled matrix
in pivot row order. Divide out every column scale and correct the sign
using the cycle parity of the row permutation. The empty determinant
is one. A resource error leaves the value unknown.

## Exact images in a quotient algebra

`Fraction::value_at` evaluates a partial rational function `A/B` at an
`ExactReal`. The excluded factors of the original expression and the
current denominator are tested at that value first. For example, a
removable hole at the chosen point still gives `None`.

An irrational input is specified by a square-free polynomial `p` and a
strict isolating interval. The polynomial may be reducible. At every root
of `F = p / gcd(p,B)` the denominator is invertible, and the selected
root remains a root of `F`. Compute the residue `T = A B⁻¹ mod F` using
extended Euclidean division in `Q[x]`.

Successive powers `1,T,T²,…` in the quotient give vectors of length
`deg F`. Their first dependence yields an annihilating polynomial `H`
for the image. See the incremental algorithm in
[Computing and Using Minimal Polynomials](https://arxiv.org/abs/1702.07262).
This polynomial may have roots from other components. Even a pair of
non-real conjugates can produce an additional real value. Isolate the
real roots of `H` and use the exact sign of `T-q` at the original root
to decide which side of a rational separator `q` contains the answer.

The [Lean model](../formal/lean/RationalImage.lean) proves denominator
clearing for any monic polynomial expressed in Horner form. It proves
that the cleared identity and the two correctly oriented inequalities
identify the isolated result. The model assumes the arithmetic identities
at the input and the uniqueness of the output root.
