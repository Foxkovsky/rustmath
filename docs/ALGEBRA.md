# Exact algebra

`math-algebra` is an internal producer of mathematical candidates. Its
algorithms operate on exact rationals with caller-supplied budgets. See the
[native API](RUST_API.md) for supported operations and the
[proof boundary](CERTIFICATES.md) for how a caller obtains a checked result.

## Real algebraic values

A value consists of a rational number or a square-free defining polynomial
and a strict rational isolator. Rational reconstruction uses integer grids derived
from the leading and trailing coefficients. A representation need not be
unique. [Comparison](CERTIFICATES.md#comparing-exact-real-values) and
sign evaluation use polynomial gcds and exact interval refinement.

## Isolating real roots

For each monic square-free input factor use a dyadic version of
[Fujiwara's bound (1916)](https://www.jstage.jst.go.jp/article/tmj1911/10/0/10_0_167/_pdf#page=1).
For a nonzero coefficient `c = N/D` at distance `k` below the lead, set
`E = bits(|N|) − bits(D) + 1`. Let `e` be the maximum of `ceil(E/k)`,
including negative exponents. At `|x| ≥ 2^(1+e)`, the absolute values of
the lower terms divided by the leading term sum to at most
`1/2 + 1/4 + … + 1/2^n < 1`. The maximum radius over the factors encloses
the entire basis strictly. The monomial case uses radius one if needed.

Sturm variations at non-root endpoints count the roots in each interval.
Reuse both endpoint counts when bisecting. Once the count is one, the
square-free basis changes sign at its only root. Sign bisection then
suffices to move both endpoints inward or find an exact root.

After testing zero, clear denominators and remove powers of `x`. Write
`B` for the positive integer leading coefficient and `C` for the absolute
constant term. Both `B r` and `−C/r` are integers at any nonzero rational
root `r`. On either side of zero both maps increase. A bound on the
reversed polynomial separates the interval from zero when necessary.
Use the reciprocal grid when bit lengths prove it has smaller width,
and evaluate only candidates strictly inside the isolator. The checker
counts roots independently of all producer search choices.

## Rationally related logarithms

To decide whether `ln A / ln B` is rational for positive rationals
other than one, invert the arguments below one and keep the sign.
If the ratio is `m/n` in lowest terms, the two magnitudes are
`h^m` and `h^n` for the same rational `h > 1`. Indeed
`A^n = B^m` and a Bézout identity for `m,n` express `h` as an
integer product of powers of `A,B`.

The producer runs the subtractive Euclidean algorithm on the
exponents implicitly, dividing the larger value by the smaller.
Each division of related inputs strictly decreases the bit length
of the larger numerator. Equality yields the exponent ratio from
the accumulated integer rows. Original numerator widths bound both
exponents. The checker uses [exact root extraction](CERTIFICATES.md#order-of-real-logarithms)
independently. Neither path factors the integer arguments.

## Complete linear splitting over a rational parameter

`split_linear_in_y` in `math-algebra` takes ascending coefficients of
`F(x,y)` in `y`, each in `Q[x]`. It looks for the exact identity

```text
F(x,y) = C(x) ∏ (vᵢ(x)y - uᵢ(x))^(mᵢ)
```

with coprime pairs and monic `vᵢ`. At a real root of `C` the entire
vertical line satisfies the polynomial. A zero of one `vᵢ` removes a
point from just that graph. A failed split leaves the real zero set
unresolved. For example, `y²=x` cannot split in this direction.

`extract_linear_in_y` also recovers the linear factors when part of
the polynomial remains nonlinear. The residual contains all polynomial
content and has no further linear factor in `y` over `Q(x)`. For the zero
input the residual is empty and the factor list is empty by convention.
The presence of a residual gives no general information on its real
points. For example, `y(y²−x)` has a horizontal line and a parabola.

Remove polynomial content by a coefficient GCD before search. Use the
exact discriminant for degree two. For higher degrees let `a` be the
leading coefficient in `y` of the primitive part `G`, and let `D=deg_x G`.
Choose an integer `s` with `a(s)≠0`. For a primitive factor `v y−u`,
write `G=(v y−u)H`. Since `a=v lc_y H`, the root `u/v` has a Taylor
expansion with rational coefficients at `x=s`.

1. With `t=x−s`, specialize at `t=0` and find every rational root of the
   resulting univariate polynomial. Only these roots can begin a
   rational branch. A remaining factor of positive degree already
   rules out a complete split.
2. For each root `r` of multiplicity `m` substitute `y=r+t z`. If the
   equation in `y−r` had coefficients `cᵢ(t)`, divide out exactly
   `t^δ` with `δ=min(i+ord_t cᵢ)` over the nonzero coefficients.
   The coefficient `cₘ(0)` is nonzero and `c₀(0)=0`, so `1≤δ≤m`.
   The next specialization is nonzero with degree at most `δ`. It
   contains every possible rational continuation with at least its
   actual multiplicity. For `y(y²−x)` at `s=0`, `m=3` and `δ=2`.
   The new equation `t z³−z=0` retains just one rational initial
   coefficient at `t=0`. Iterate through order `D` inclusive. The
   sum of multiplicities at a level stays at most `deg_y G`.
3. On a rational branch, `a y=u lc_y H` is polynomial of degree at most
   `D` by additivity of degree in `x` in `G=(v y−u)H`. Multiply the
   series by `a`, truncate that product modulo `t^(D+1)`, translate back,
   divide by `a` and reduce.
4. Divide the original coefficient array by each candidate until
   division fails or its local multiplicity is exhausted. A finite
   series can match a spurious factor. In `(y−x)(y³+y−x)` both branches
   through the origin agree through order two, yet only one copy of
   `y−x` divides. Only successful exact divisions change the residual.
   A complete split leaves the full `C` including its rational scale.

The series search uses only integral powers and rational coefficients.
[Newton polygons](https://www.math.ubc.ca/~cass/research/pdf/Newton.pdf)
discusses more general local branches, including fractional powers.
[Joint lifting and recombination](https://www.lix.polytechnique.fr/~lecerf/publications/Lecerf%3A2007%3Anrabpfbhl.pdf)
addresses irreducible factors of higher degree. The linear case here
needs no subset recombination. This computation proposes factors only.
Original domains and coverage require independent replay.

## Products in two orientations

`split_graphs` accepts either orientation in a single identity

```text
F(x,y) = C(x) ∏ (vᵢ(x)y − uᵢ(x))^(mᵢ) ∏ (pⱼ(y)x − qⱼ(y))^(nⱼ).
```

Extract all linear factors in `y`. Separate the content in `x` of the
remaining array before transposing it. A full split of the primitive
remainder in `x` must have constant content in `y`. Multiply that scalar
into `C`. This keeps vertical lines in `C` and assigns every bilinear
factor to the first group. For example, `(xy−1)(x−y²)` has the graphs
`y=1/x` and `x=y²`. The pole of the first graph leaves `(0,0)` on
the second. An extra `y²−2` would leave two horizontal lines requiring
a different argument.

The legacy planar optimizer accepts polynomial graphs in either direction
and rational vertical lines. It stores the chosen equality index and
one equation per distinct graph after the two witness coordinates.
The verifier independently checks the point against every original row,
then divides the chosen polynomial by each proposed factor as many times
as possible in sparse graded lexicographic order. Each factor must divide
at least once. A nonzero univariate remainder must have zero real roots
by Sturm's theorem. Each graph retains every other condition. The
verification path imports no search adapter.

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

## Polynomial matrices over a parameter

`polynomial_reduce` accepts any rectangular polynomial matrix with a
designated coefficient width. Extra columns are right-hand sides. Sweep
the coefficient columns in order, skipping those that have no remaining
pivot. After exchanging whole rows, update each entry strictly below and
to the right of pivot `k` by the
[fraction-free elimination recurrence](https://arxiv.org/abs/1603.03565)

```text
(pivot × entry[i,j] − entry[i,k] × entry[k,j]) / previous_pivot
```

Start the previous pivot at one. Check every polynomial division for
zero remainder. Let `I` be the selected original row indices in pivot
order, `J` the pivot columns, `M = A[I,J]`, and `D = det M` the final
pivot. The empty minor equals one. Back substitution in the upper
triangular block, with right-hand sides multiplied by `D`, produces
polynomials by the adjugate identity. In the first `r = |J|` rows the
result `[R | T]` satisfies

```text
M R = D A[I,:]     M T = D B[I,:]     R[:,J] = D Iᵣ
A[:,J] R = D A     E = D B[L,:] − A[L,J] T
```

Here `L` denotes the remaining rows in elimination order and `E` is
their block of residuals. Off the zeros of `D` this gives rank `r`,
an exact consistency test per right-hand side and all values of the
pivot variables in terms of the free columns. Zeros of intermediate
pivots impose no restriction on these final identities. At zeros of `D`
respecialize the **original** equations, even if all residuals vanish.

### Exact rank changes

`polynomial_rank` returns the generic rank and the monic gcd of all
maximal nonzero minors. A single such minor can have extra roots.
To find the gcd without listing minors, use
[weak Popov reduction](https://doi.org/10.1016/S0747-7171(02)00139-6).
If two rows attain their maximum degree in the same rightmost position,
subtract a monomial multiple of the shorter from the longer to cancel
that leading term. Each step strictly decreases the pair of degree and
position in the modified row. Nonzero rows with distinct final positions
are independent, as the largest leading pair in any polynomial combination
cannot cancel.

Each operation is invertible over `Q[t]` and preserves the ideal generated
by all minors of a fixed size. Remove zero rows, transpose and compress
again if needed. The determinant of the resulting square matrix generates
the ideal of maximal minors. Its monic associate vanishes precisely where
the rank drops. For instance `[t, t−1]` has rank one everywhere.

### Polynomial left multipliers

For a rectangular `A(t)` with full column rank over `Q(t)`,
`polynomial_left_inverse` produces a polynomial matrix `W` and a nonzero
monic polynomial `d` satisfying `W A = d I`. Specialization requires the
common domain of all original entries.

Clear denominators by a diagonal row scale `L`. Factor each column's
content to obtain `L A = P diag(c)`. For a tall matrix, compress `P` to
a square row basis `S P` as above. Invert this basis by reducing it
with an appended identity, giving `U S P = D I`. Apply the saved row
operations in reverse as column operations on `U` to obtain `U S` without
storing a square transformation of the original height. With `C` the
lcm of the column contents, return

```text
W = diag(C / c) U S L          d = C D
```

Divide the scale and **all** multiplier entries by their joint polynomial
gcd, then rescale them by the same rational constant. For `A x = b` every
solution satisfies `d x = W b`. At a zero of `d` a nonzero component of
`W b` rules out any solution. If all vanish, inspect the original
equations there. Canceling a factor of `d` and `W b` alone can lose an
entire line of solutions. A rank-deficient matrix over `Q(t)` yields no
left multiplier. It may still define a consistent system.

### Simultaneous linear equations on a graph

A prefix of a section may leave several coordinates `Y` to find
together. Collect rows `A(t)Y=b(t)` affine in the entire remaining
tuple. Coefficients and right sides are rational functions on the
prefix with their original holes. Sample the residuals at zero and the
coordinate unit vectors. Use `polynomial_left_inverse` to obtain
`W A = d I` and form `v = W b`. This requires full column rank
over `Q(t)`.

On `d ≠ 0` the only candidate is `Y=v/d`. Intersect with every
original row, including those outside the block. Before simplifying,
find the common real zeros of `d` and all of `v` on the domain of
the prefix and selected rows. At each such rational point specialize
the matrix and choose a free coordinate by exact row reduction. Fix
the earlier coordinates and solve the remaining block on that line.
The same construction can finish a branch of a split graph. An
inconsistent specialization can yield an empty chart.

For example, `t x + y = x + t y = 1` gives `d=t²−1` and both entries
of `v` equal `t−1`. At `t=−1` the system is inconsistent. At `t=1`
the ordinary formula extends to just one point on `x+y=1`. Including
the whole line is essential for questions such as `x=1`.

### Linear systems at algebraic parameters

`polynomial_fibers` specializes rectangular matrices at all roots of
a nonzero polynomial. It returns a disjoint list of monic square-free
factors. On each component the pivot positions, coefficient RREF and
consistency of each right-hand side are known exactly. Polynomial entries
represent values at the roots. No root isolation is required for this
operation. A real consumer can exclude components without real points.

The algorithm uses [dynamic evaluation](https://www.csd.uwo.ca/~mmorenom/Publications/JNCF05.pdf)
in the sense of [Della Dora, Dicrescenzo and Duval](https://membres-ljk.imag.fr/Dominique.Duval/Publications/publis.html).
Reduce entries modulo the square-free part `f` of the input. A pivot
`u` has an inverse exactly when `gcd(u, f) = 1`. Search all remaining
rows for such an entry. Skip a zero column. If only nonzero zero
divisors remain, split on a proper factor `g = gcd(u, f)` and its
coprime complement `f/g`. The earlier pivot identities hold modulo
either factor. Continue from the same column on both components.
Each split strictly decreases degree.

Once reduced, a right-hand side is consistent at the common zeros of
its residuals. Use their joint gcd with the current modulus to split
only where this truth value changes. A single vanishing residual cannot
establish consistency. The same extended Euclidean inverse is used
for [rational images](#exact-images-in-a-quotient-algebra) and for pivot
normalization. For example, on `t²−2=0` the inverse of `t+1` is `t−1`.
On `(t+1)(t²−2)=0` it is necessary to separate `t=−1`.

### Rectangular systems in the legacy engine

The one-parameter path now calls `polynomial_reduce` for the full
augmented matrix. A single pass supplies pivot columns, a denominator
and residual conditions for square, tall and wide systems. The earlier
per-column cofactor expansions, separate singular elimination and local
polynomial gcd are gone. Render pivot assignments with the same free
coordinate convention as rational row reduction.

Split on the final pivot and the gcd of nonzero residuals. Pass the
original rows to `polynomial_fibers` on these loci, including the
irrational points. Keep rational roots separate for numeric substitution
traces. For a higher degree cofactor the conditions are polynomial
equalities, with components lacking real roots discarded by Sturm.
The unrelated fallback for two linear equations and its special verifier
have been removed. The same specialization handles rank queries, starting
from the maximal determinantal divisor.

For example, write `p=a²−2` and `q=a³−2`. The equations `x+y=a`,
`p q (x−y)=p` usually give `x−y=1/q`. At the two zeros of `p`, only
the sum is fixed. At the real zero of `q`, the rows are inconsistent.
Cancelling `p` before constructing the exceptional set loses solutions.

The independent checker substitutes into every original row, then
proves independence of the assigned columns. This makes the assignment
unique for each free input. To prove inconsistency, find an order where
all coefficient minors vanish but augmented minors cannot vanish
simultaneously. Over one parameter, include the branch equations in
the gcd of these minors. For an upper bound each larger minor must
vanish modulo the equations. Distinct exceptional guards can be
grouped when their defining polynomials are pairwise coprime. The
complement needs every corresponding nonzero guard and each group
must still cover its remaining conditions. In several variables a
constant polynomial gcd does not exclude a common zero.

## Finite projection of plane systems

`project_y` takes any number of rows in `Q[t][y]` with coefficients
in ascending powers of `y`. It returns `None` for an infinite projection
onto `t` over the complex numbers. A finite projection has a monic
square-free `eliminant`, equal to one for the empty set. Each coprime
factor comes with the specialized monic gcd in `y`, or an empty list
when the entire vertical line is possible. For real problems intersect
both coordinates with the reals and retain every original restriction.

The starting point is the [shifted-row construction for several
univariate polynomials](https://www3.risc.jku.at/publications/download/risc_4337/Thms%20univariate_technical%20report_V2.pdf)
of Wiesinger-Widi. We use a bound that also handles vanishing leading
coefficients. Choose a row `F` of largest formal degree `d`. Let `p`
be the larger of one and the second degree. Use the coefficient rows
of `y^j F` for `0 ≤ j < p` and of `y^j G` for each other row `G` and
`0 ≤ j < d`. Order the `d+p` columns by descending powers of `y`.
When every equation involves only `t`, use a univariate gcd directly.

At a specialization where `F` has positive degree `e`, start with
a Bézout expression for the gcd. Reduce the multipliers of the other
rows modulo `F`. Their degrees are now below `e`. The corresponding
multiplier of `F` has degree below `p` by the degree bound on the sum.
If `F` vanishes entirely, use any surviving row instead. All remaining
degrees are at most `p ≤ d`. A nonzero constant already gives the
unit gcd. Thus the least-degree monic polynomial in the row space
is exactly the specialized gcd. The zero row space represents a
vertical line.

Over `Q(t)`, `F` has degree `d`. When the gcd is one, the same argument
applied to any target of degree below `d+p` gives a full row span.
Conversely a common factor prevents full rank and gives infinitely
many projected points.

Apply fraction-free elimination to all columns except the constant.
Write `a` for the leading minor of the chosen rows. Each remaining
constant is a maximal minor extending those rows. If their gcd is
zero the projection is infinite. Otherwise take its square-free
part `g`. A common point must lie over a root of `g`. Where `a ≠ 0`
and `g = 0` the rank is exactly `d+p−1`. The last pivot row `a y+c`
therefore gives the gcd after division by `a`. Compute the inverse
modulo `g/gcd(g,a)`. On `gcd(g,a)` use
[dynamic specialization](#linear-systems-at-algebraic-parameters)
on the original matrix. Discard components with a unit gcd. For
example `ty+1=ty+1+t³=0` has no finite point, whereas `ty²+y=ty²+y+t=0`
has `(0,0)` despite the same loss of leading coefficients.

### Separating linear coordinates

A finite set of points can have several ordinates over one abscissa.
`separate_plane` parametrizes the entire set using `t=x+s y` for an
integer `s`. This is the separating linear form idea used in [rational
univariate representations of plane systems](https://arxiv.org/abs/1303.5042).
Here the output includes polynomial identities for independent replay.

For each nonzero equation form `Hᵢ(t,y)=Fᵢ(t−s y,y)` by exact Taylor
expansion. Skip directions making any highest homogeneous part vanish
at `(−s,1)`. Every remaining row has a constant nonzero leading
coefficient in `y`. This rules out vertical components, so a rank
deficiency over `Q(t)` detects an infinite complex zero set. A finite
set excludes only finitely many more directions, at most one for
each pair of distinct points. Resource exhaustion aborts the search.

Carry an identity matrix alongside the shifted rows above. Choose a
nonzero residual constant row, retaining its Bézout coefficients.
With `S` the monic square-free part of that constant `R`, the two
witnesses have the following meanings. All coefficients are in `Q`.

```text
sum Aᵢ(t,y) Hᵢ(t,y) = R(t)
sum Bᵢ(t,y) Hᵢ(t,y) = (y-u(t))^D  modulo S(t),  D ≥ 1
```

Where the last linear pivot has invertible leading coefficient, it
already supplies the second witness after scaling. On each remaining
component take the monic gcd in `y`. A gcd of degree `m>0` must equal
`(y−u)^m` for a separating direction. Recover `u` from the coefficient
of `y^(m−1)` divided by `−m`, then test the full polynomial. A unit gcd
allows `m=0` and `u=0`. Raise the power to a common `D` by multiplying
the witnesses by `(y−u)^(D−m)` and join the components by the Chinese
remainder theorem. For example, `x²=y²=0` needs a square in the
lifting identity despite having a single point.

The first identity forces every point over a root of `S`. The second
forces its ordinate to equal `u`. A single residual row can have extra
zeros, especially for more than two equations. The monic eliminant
`G=gcd(S,H₁(t,u),…,Hₙ(t,u))` removes them. Each root of `G` lifts to
`(t−s u(t),u(t))` and the inverse expression `x+s y` ensures a bijection.
`G=1` describes the empty set. Multiplicities are discarded. Since the
coordinate map has rational coefficients, restriction to real roots
preserves exactly the real solutions.

### Real scales of binary forms

The legacy plane solver reduces `A(x,y)=c, B(x,y)=k` for two homogeneous
forms of the same degree `d` and `(c,k)≠(0,0)`. For `x≠0` put `t=y/x` and
`z=x^d`. Project the two rows `A(1,t)z−c` and `B(1,t)z−k`. Each surviving
direction determines one nonzero `z`. For `x=0` solve the two scalar
conditions on `y^d` from the coefficients of `y^d`. This axis can contain
all the solutions even when the projection polynomial is constant.

To take a real root in a quadratic field, extract principal square roots
until the remaining exponent `m` is odd. For an irrational value `q`,
any quadratic `r` with `r^m=q` must generate the field of `q`. Write `s`
for its conjugate and `p=rs`. Then `p^m=Norm(q)`. The rational trace
`u=r+s` is a root of `T_m(u)−Tr(q)` where `T_0=2`, `T_1=u` and
`T_j=u T_{j−1}−p T_{j−2}`. Recover the radical coefficient from
`u²−4p` and its sign from the order of the conjugates. Check the power
exactly. A positive even power admits both signs.

The independent checker chooses `c≠0` by interchanging rows when necessary.
It computes `D=k A(1,t)−c B(1,t)`. For nonzero `D`, delete the common
factor with `A(1,t)` from the square-free part of `D`. The result describes
exactly the finite slopes with a scale. Check the proposed slopes by
substitution and a Sturm count. Count real lifts by parity and the sign
of the scale, including the omitted axis. The submitted tuples must be
distinct, satisfy both original equations and exhaust this count.

### Signed monomial coordinates

For two rational equations with monomial denominators the legacy
engine first tries to compress both polynomial supports. Record which
of `x = 0` and `y = 0` were excluded before any cancellation. In
each residual subtract the minimum exponent on each excluded axis.
Keep the original exponents along every other axis. The gcd `k` of
the remaining exponents of `x` across both rows is the largest
common stride of the supports. Compute `l` for `y` in the same way.

The new variables are `u = x^(±k)` and `v = y^(±l)`. An inversion
is allowed only on an excluded axis. It replaces each exponent `e`
by `(max - e)/k` in its row, corresponding to multiplication by a
unit on that domain. Choose the orientation with least maximum total
degree, then least sum of total degrees and fewest inversions. For
example `x^7 + x^(-7) + y^5 = c` reduces to `u² + 1 + uv = cu`
with `u = x^7` and `v = y^5`. The transformed polynomial system
goes to the ordinary solver for a complete real proof.

The checker clears the original equations independently. It infers
the absolute exponents from the degree spans of the source and the
claimed reduction. For one simultaneous orientation it checks the
support bijection and each coefficient up to a nonzero row scalar.
The only permitted monomial shifts use excluded axes. For each
distinct real solution of the reduced system, multiply the two
coordinate counts. Zero has one preimage on an unrestricted axis
and none on a punctured axis. A nonzero value has one preimage for
odd degree. Even degree gives two for a positive value and none for
a negative one. The fibers are disjoint. The sum of their sizes,
exact substitution and distinctness establish completeness without
a second root extractor.

### Real fibers of two rational equations

The legacy route tries both coordinate orders under one projection
budget. Clearing a fraction retains every original pole. Equal
denominators need only one copy. At a real first coordinate the
specialized gcd `H(y)` has coefficients in `Q(√d)`. A zero polynomial
indicates a vertical component. A nonzero constant gives no points.

Write `H=A+√d B` with rational polynomials `A,B`. Remove their gcd
`G` and let `U=A/G`, `V=B/G`. Include all distinct real roots of `G`.
These can belong to unrelated quadratic fields. For the other roots
take the square-free part of `U²−dV²` before applying the legacy degree
bound. Coprimality rules out simultaneous zeros of `U,V`. Opposite
signs select exactly the original embedding. Deduplicate the union.
For a binomial the real scale algorithm also handles higher powers.

Evaluation at `y=a+b√k` uses Horner's rule on two coefficients. The
result has the form `u+v√d` with `u,v` in the field of `y`. When `v≠0`
it vanishes exactly when `u²=dv²` and the signs are opposite. This test
does not require adjoining both radicals to the expression language.

The checker clears the original equations independently. Exact row
subtractions reduce the degrees without changing any specialized
solution set. A Sylvester determinant computed by fraction-free
elimination can have degree higher than the claimed projection. Reduce
it by Horner's rule modulo the claim and strip their gcd repeatedly.
Every remaining factor must divide a power of the common leading
coefficient gcd. For these omitted directions, split by vanishing
coefficients until each specialized degree is fixed. A nonzero constant
row or a resultant coprime to that component excludes finite solutions.
Dropping all common leading zeros would miss valid points.

Over each admitted real first coordinate, compute the polynomial gcd
again and divide out all powers of every forbidden factor. A Sturm
sequence over the ordered quadratic field counts distinct real zeros
of the remainder. The submitted tuples must satisfy the original rows,
avoid every pole, be distinct and match the total count.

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
