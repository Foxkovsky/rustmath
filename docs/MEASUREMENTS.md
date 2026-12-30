# Migration measurements

This is a dated observation of the migration, with different scopes for
the native solver, editor and protocol service. No coverage percentage or
wall time is a release gate. New measurements should retain the original
questions, resource policies and unsuccessful outcomes.

## Two-sided bounds for exponential sums

Compared with `8376a33f`, [partial sums](CERTIFICATES.md#sums-of-positive-powers)
now prove strict signs away from any zeros as well. This replaces
separate searches for a dominating term among three powers at integer
shifts between −6 and 6. The generator and checker also handle
denominators already stored as polynomials in a single exponential.

On two generated series, certified constant-sign results rose from
64 to 1,872 out of 1,872. Independent bounds paired each negative
term with a positive neighbor on either side of the proposed level.
All 6,868 reported cells agreed. All 144 controls that change sign
were refused. For 1,728 quotients the new route certified all cases,
up from zero. The test checked 8,766 cells using ratios strictly
below one, denominator signs and the original excluded points.

The editor proved all 1,530 equations in two additional series, up
from 1,197. These included sums in either part of a fraction and
exponents with poles. On the fixed 7,941 requests all 1,111 native
certificates and all 6,822 verified editor answers were unchanged.

One specialized module was retired. Production `math-core` fell from
394,928 to 394,823 lines. The producer grew from 17,647 to 17,685
lines and the checker from 19,058 to 19,083, still with 23 packages
in its dependency closure. The release executable grew from
42,602,992 to 42,674,176 bytes. Its incremental build took 178 seconds.

## Translating sums of positive powers

Against `9f71a3b9`, two series of 936 generated equations and
inequalities gave 1,872 certified results, up from 74. The generator
built scaled sums of adjacent power differences with a shared zero.
A separate calculation used the sign of each difference and checked
all 6,826 reported cells, original holes and the preimages of that
zero. These included fractional levels, nonmonotone exponents and
reciprocals. All 144 controls with conflicting partial sums remained
unsupported. The [translation](CERTIFICATES.md#sums-of-positive-powers)
uses the existing list of levels.

On the fixed 7,941 requests all 1,111 native proofs were unchanged.
The editor kept 6,822 verified results. The only answer change was
`log_2(3^x − 8) = 2 − x`. It now proves that 2 is the only solution.
Previously it only established that 2 is a solution.

The checker grew from 19,005 to 19,058 production lines, retaining
23 packages in its dependency closure. The producer grew from
17,561 to 17,647 lines. The release command-line executable grew
from 42,578,952 to 42,602,992 bytes. Its incremental build took
131 seconds.

## Verifying proposed relations between powers

Compared with `afa9d18b`, removing the logarithm argument and base
searches cut `math-cert` from 19,143 to 19,005 production lines.
The checker still has 23 packages in its dependency closure.
The producer uses the degrees of reduced rational functions and fell
from 17,596 to 17,561 lines. One line in `math-core` passes through
the [untrusted proposals](CERTIFICATES.md#relations-between-powers).
The release command-line executable shrank from 42,654,560 to
42,578,952 bytes. The incremental build took 129 seconds.

Of 7,941 fixed requests, native certification rose from 1,110 to
1,111. The added equation `log_x |2x²−3| = 4 log_(|2x²−3|) x` has
roots `√(1/2)`, `√((3+√17)/4)` and `√3`. All previous statements
and conclusions were identical. One partition gained a cut in an
undefined region. Comparison on the union of both partitions agreed
at every point and on every open interval. The editor retained all
6,822 verified results with no answer changes.

Four interleaved release runs per version used the same 1,110 inputs
and separate budgets for solving and replay. The median totals on
this host were as follows.

| Measurement | Before | After |
|---|---:|---:|
| Solve including internal checking | 697 ms | 588 ms |
| Separate certificate replay | 460 ms | 380 ms |
| Charged solve operations | 8,624,741 | 6,384,151 |
| Charged solve bytes | 195,254,385 | 149,130,625 |
| Serialized proof bytes | 2,224,725 | 2,226,387 |

The byte budget accounts for cumulative charges. Peak resident
memory is measured separately. Two further sets of 1,008 comparisons with seeds 301230
and 301231 went from 919 and 918 certifications to 1,008 each.
Checks against the original powers covered 11,284 cells. A further
600 comparisons with positive and negative exponents on the base
retained all results, including the direction change at base one.

## Comparing finite sums in quotients and exponents

Compared with `9c9f38d4`, the native solver now certifies
`2^(x log_2(7)) 7^(x²+x) = 1` with the complete solution `{−2, 0}`.
On the 7,941 fixed requests the certified count rose from 1,109 to
1,110. All previous certificates retained their reports and aggregate
size (2,223,401 bytes). In the editor the same question moved from
a sound-only root list to a complete result. All 6,822 verified
requests remained verified.

Two additional series with seeds 301230 and 301231 varied the sign,
base, exponent, factor order, poles and cancellation. Each went
from 144 to 1,152 certified results. Direct checks of the original
expressions covered 8,672 cells across both series. A separate set
of 1,800 quotient combinations retained 700 previous results and
added 91. None of these counts asserts coverage of arbitrary quotients.

The release command-line executable grew by 8,840 bytes to 42,654,560
bytes, with an incremental build time of 156 seconds on this host.
Production sources grew by 67 lines in `math-algebra` and 64 lines
in `math-cert`. The checker has 19,143 lines and its dependency
closure still contains 23 packages. No new proof field was required.

## Retiring the nonlinear homogeneous exponential fallback

The shared real-order path now handles the supported nonlinear cases
of `P((a/b)^f(x))`. The older parser, sixth-root substitution, interval
solver and matching verifier for this case were removed. The affine
fallback remains available for symbolic logarithmic endpoints.

Compared with `0947e2a3`, `math-core/src` fell by 708 lines to 394,927
and the versioned module count fell from 572 to 570. The release
command-line executable shrank from 42,734,864 to 42,645,720 bytes.
The incremental build took 106 seconds. Compared with `c1277428`,
the two changes together removed 246 production lines and added
744 bytes to this executable. Neither change altered `math-cert`.

The 7,941 fixed requests retained their previous results. On two
additional sets with seeds 301230 and 301231, the status of every
request also matched. The first had 428 proved, 7 numeric and
39 unresolved. The second had 631 proved, 14 numeric and 62 unresolved.
The generator varied rational bases, repeated and negative roots,
polynomial and rational exponents and combinations of roots of
orders two, three and six. Independent preimages and sign probes
checked the reported sets on 5,540 points and open intervals. The
two earlier runs of 720 symbolic thresholds each still gave proved
answers throughout.

## Symbolic logarithmic thresholds in application traces

Against `c1277428`, the power-product reduction and two-base
change of variable retained all 6,822 verified results from 7,941
requests. The signed exponents are now checked as polynomial
identities. The fallback that rounded an exponential of floating
point logarithms to a nearby fraction was removed.

Two additional runs used seeds 301230 and 301231. Each generated
720 inequalities using translated powers through degree eight,
products, fractional exponents and signed logarithmic sums. The
first run went from 172 proved, 238 numeric and 310 unresolved to
720 proved. The second went from 178 proved, 236 numeric and 306
unresolved to 720 proved. An independent 84-digit calculation
checked the number, order, inclusion and values of endpoints and
tested the original signs at 6,778 and 6,752 probes respectively.
These comparisons are regression tests. Proof comes from the
exact checking of the proposed cut and its full preimage.

This step added a net 462 lines to `math-core/src`. The release
command-line executable on the same host grew from 42,644,976 to
42,734,864 bytes. Its incremental release build took 98 seconds.
The independent checker stayed at 19,079 lines and 23 packages.
Symbolic endpoints in these traces do not add a standalone proof
format or change the native certified count.

## Excluding unreachable thresholds between powers

Against `d6a236a1`, common handling of numerator, denominator and
radical cuts removed 17 producer lines. Combining the domain checks
for comparisons brought `math-cert/src` from 19,128 to 19,079 lines
including the new sign rule. The package closure stayed at 23.
The fixed set of 7,941 requests gained one certified solution, from
1,108 to 1,109. The previous statements and conclusions all matched.
Two absolute values received more cuts. Their truth and definedness
agreed on all 14 points and intervals of the combined partitions.

Runs with seeds 301230 and 301231 each generated 900 cases. Of these
810 gained certificates and 90 deliberately placed the exponent in
the unresolved interval and remained unsupported. All 4,590 reported
cells per run agreed with the independent signs. The reference used
`(u+1)²/(4u)` for odd powers `u=(x−a)^n`. Its values are at most zero
for negative `u` and at least one for positive `u`, with the endpoints
attained at `−1` and `1`. The tests included endpoint roots, repeated
factors, shifts, absolute values and the original hole at `x=a`.

## Common powers of quadratic bases

Replacing the small power scan and special handling of 2 and 3 with
bounded Euclidean descent removed six producer lines and twelve checker
lines against `3448a5b3`. The 7,941 fixed requests retained 1,108
certified answers with identical statements, conclusions and cell
reports. One certificate needed a further ratio in `scales`, adding
four bytes.

Two generated runs used seeds 301230 and 301231. Each constructed
672 comparisons from known integer powers of `c + √d`, including
reciprocals, affine and rational exponents, quotients and logarithms.
The reference compared the original powers using their chosen integer
exponents and evaluated the rational argument signs and holes. The
earlier solver certified 99 and 104 respectively. The new route
certified all 672 in each run, with all 2,184 cells per run matching.
Each run also included 84 controls with bases `2 + √2` and `1 + √2`.
Their norms have different absolute values, 2 and 1, ruling out
equality of any positive powers. All controls remained unsupported.

## Checking proposed quadratic constants

Against `8c3d1422`, removing field discovery and denesting from replay
reduced `math-cert/src` from 19,485 to 19,140 lines. The dependency
closure stayed at 23 packages. The producer grew from 17,477 to
17,552 lines. All 1,108 certified answers in the fixed set of 7,941
kept their statements, conclusions and full cell reports. Eleven proofs
added the new field. Their combined size grew from 21,392 to 22,314
bytes. Total proof size across the 1,108 grew by 0.04%.

Two targeted runs with seeds 301230 and 301231 each checked 720
equations and inequalities before and after the change. The reference
uses exact powers of `n + √(n² ± 1)` and its reciprocal, comparisons
by sign and squared magnitude, and explicit holes. Both runs retained
720 certificates. All 2,580 and 2,600 cells respectively agreed with
the reference. On these inputs proof data grew by about 6% and metered
work by about 16%. Total replay time per run rose from approximately
84–85 ms to 104–105 ms on the measurement host. These observations
include the extra algebraic identities and are workload dependent.

## Quadratic logarithmic coordinates in the trace solver

Relative to `e2f38a9c`, replacing two square patterns with product
composition added 24 production lines in `math-core`. The standalone
checker did not change. On 224 equations with irrational logarithmic
coordinates the previous trace solver verified none. The new solver
returned both symbolic roots in every case. The reference checks
the square and sign of each exponent as exact rationals.

Another 960 equations encode `(2 log_b(x) − p)^2 = D` through shifted
arguments, commensurate bases and permuted sides. The previous solver
returned 720 sets of singleton intervals and 240 empty sets. The new
answers retained these sets and recorded multiplicities, including 240
double roots. Seeds 301230 and 312030 vary the variable and orientation.
In the fixed set of 7,941 requests all 6,822 verified solution sets were
retained. Four now use complete lists of roots in place of singleton
intervals.

## Product equations in the trace solver

One prime-exponent reduction replaces separate homogeneous two-base
and single-prime routes. Relative to `6892d3b4`, `math-core/src` shrank
from 395,705 to 395,139 lines. This includes a net reduction of 249
lines in trace verification. The independent `math-cert` checker stayed
at 19,485 lines and 23 packages. Trace verification and standalone
certification are counted separately.

For `u = (x−z)^k−1`, six pairs of distinct bases, three shifts and
four multiplicities generated 432 rearrangements of `a^(u+1)=b^(u+1)`.
Another 54 equations used proportional exponents with weights 33 to
137. Against `41ec5e92`, complete answers with the expected root and
multiplicity rose from 288 to 486 out of 486. On a separate set of
741 product equations, one more answer verified, 39 gained completeness
and eight singleton intervals became equivalent complete root sets.
In the fixed set of 7,941 requests, all 6,822 verified answers retained
their solution sets. One gained completeness.

## Proportional radicals in exponents

Against `41ec5e92`, two runs with seeds 291231 and 301291 each covered
672 equations and inequalities. The first family expands
`(r^u−r^m)(r^u−r^n)` for `u=√(a(x−p))` and writes `2u` as
`√(4a(x−p))`, with optional shifts. The other compares products of
powers of 2 and 3 with rational levels, including cancelled factors.
Independent signs follow from comparing the radicand with squared
integer levels on the original domain. The number certified rose
from zero to 672 in each run. All 3,694 and 3,720 reported cells
respectively agreed, including the undefined cells. All 1,108
previously certified requests in the fixed set of 7,941 retained
their statements, answers and cell reports.

[Replay](CERTIFICATES.md#affine-relations-between-exponents) uses
the existing multiplier evidence. The checker grew by 17 lines to
19,485 and its dependency closure stayed at 23 packages. The
producer grew by 59 lines to 17,477.

## Ordered sums of powers

Against `b632d817`, [one change of variable](CERTIFICATES.md#sums-of-positive-powers)
now covers products, binary sums and longer sums. It replaces early
floor extraction from an exponent and the separate two-base polynomial
builder. The new sign rules increased `math-cert/src` by 105 lines to
19,468. The producer grew by 30 lines to 17,418. The transitive checker
closure stayed at 23 packages.

Of 7,941 unchanged requests, 1,108 obtained native certificates, up
from 1,106. All prior statements, domains and answers agreed. Three
of the common reports required fewer rational cuts, 11 instead of 18.
Across all common proofs, size went from 2,218,485 to 2,216,294 bytes
and metered work from 8,577,996 to 8,579,962 operations. The older
application route verified 6,822 requests, up from 6,821, with all
previous answers retained.

A permutation test expanded `b^f (1−q^f)^k` with `k` between 2 and 8.
The initial ordering produced 114 correct certified results out of
245 in the previous solver. All 245 now pass in that ordering and
three other shuffles. A separate generated suite included differences
of ordered powers, positive sums and polynomials with multiple roots.
For seed 291231 the certified count went from 188 to 692 out of 714.
All 3,426 reported cells agreed with the independent factored signs,
including poles, zero sets and repeated factors. The remaining 22
cases involve a logarithmic exponent simplified in only part of a sum.

## Proposing exponent multipliers

Starting at `668831a4` the producer proposes rational multipliers
between exponents. The checker derives the intercept and verifies the
identity on the original domain. Removing the duplicate slope solver
and the list of guesses reduced `math-cert/src` from 19,418 to 19,363
lines. The producer grew by 60 lines. The checker closure remained at
23 packages.

Across 7,941 unchanged requests all 1,106 certified statements, answers
and cell reports agreed. The 60 changed certificates grew from 84,505
to 85,551 bytes in total. Metered work across all native certificates
went from 8,566,803 to 8,577,996 operations.

Two generated runs compared `2^(m f) 3^(n f)` or an equivalent quotient
with `2^m 3^n`, with signed nonzero integers of magnitude up to 16. An
independent calculation used the exact ordering of `2^m 3^n` and 1 and
the signs of `f−1` in twelve families, including poles and cancelled
factors. The previous revision certified 561 and 545 of the 1,080
instances per run. All 2,160 instances now replayed, with 10,080 cell
verdicts checked and no changed answers on the intersection. Another
576 instances with different denominator exclusions and nonzero shifts
kept all their answers, including 144 products that became constant.
All 3,430 cell verdicts agreed. The application solver retained 6,821
verified answers across the 7,941 unchanged requests.

## Guarded fraction replay

After `f9db12a2` four families of polynomial fractions began sharing
one cancellation, arithmetic and guard policy. Three now also share
the same pass for domain and sign evaluation. Production Rust under
`math-cert/src` fell from 19,672 to 19,418 lines. The dependency
closure stayed at 23 packages. Across 7,941 unchanged requests all
1,106 native certificates were byte-identical. The application solver
kept all 6,821 verified results. The native requests' combined metered
work fell from 8,591,302 to 8,566,803 operations and estimated allocation
volume fell from 195,650,829 to 194,495,090 bytes.

Two generated runs of 3,024 instances each exercised cancellation,
reciprocals, products, zero and negative powers on seven kinds of
coordinates. An independent sign calculation tracked zeros with
multiplicity and excluded input points separately. Both implementations
certified every instance. All 33,670 cell verdicts agreed with the
calculation.

### Release builds during the evidence changes

The following Linux builds used the same release profile and lockfiles,
rebuilding local packages with cached dependencies. The bridge was
built first. Background load varied, so the times are individual
observations.

| Revision | Shared library bytes | Server bytes | Library build | Server build |
| --- | ---: | ---: | ---: | ---: |
| `ed63c666` | 23,886,632 | 10,680,592 | 329.4 s | 39.5 s |
| `f9db12a2` | 23,849,208 | 10,733,816 | 219.6 s | 16.1 s |
| `3448a5b3` | 23,813,376 | 10,749,752 | 176.5 s | 11.6 s |

## Checking supplied root coordinates

Starting at `d66876d5`, a shared root count and multiplicity check
replaced three searches in the real verifier. Production Rust lines
fell from 20,056 to 19,672 in `math-cert` and from 17,354 to 17,328
in `math-algebra`. The checker still has 23 packages in its dependency
closure. Across 7,941 unchanged inputs the native library kept all 1,106
certified answers with identical statements, conclusions and cell reports.
The application solver retained all 6,821 verified results on that set.
The 228 certificates carrying levels grew from 447,083 to 451,002 bytes
combined. Total metered work for the 1,106 requests rose from 8,583,777
to 8,591,302 operations.

A separate set used 296 logarithmic, 296 rational exponential and
468 quadratic exponential comparisons. Known factors, exact arithmetic
in quadratic fields, monotonicity and explicit poles gave an independent
check of 5,240 cell verdicts. The original implementation certified 832
cases. The new implementation certified all 1,060, with no changed
answers on their intersection. Filtering conjugate roots accounted for
216 gains. Another 12 required levels beyond six after base normalization.

## Checked projections of positive roots

Starting at `ed63c666`, real replay switched to explicit power images.
The producer constructs the projection and separates its positive roots.
The checker verifies divisibility, sign alternation and the global root
count. The independent resultant and isolation routines were deleted.
Production Rust lines under `math-cert/src` fell from 20,487 to 20,056
(602 deleted, 171 added). The dependency closure stayed at 23 packages.
The producer grew by 80 lines and the two adapters by 33. These counts
include comments and blank lines. They measure audit surface, without
establishing soundness or formal verification of the Rust implementation.

On 7,941 unchanged inputs the native library kept all 1,106 certified
answers and the application solver kept all 6,821 verified answers.
The two samples overlap. All native requests, conclusions and full
cell reports agreed. Apart from the envelope version, 67 certificates
changed. Their combined encoded size grew from 119,702 to 127,818 bytes.

An independent check generated 681 expanded and factored polynomials
in roots of orders 2 through 16 of linear and fractional-linear functions.
For each factor `t−c` it used the sign of `H(x)−c^k` on monotone branches
and direct positivity when the root is even and `c < 0`. All 5,489 cell
verdicts agreed, including poles, repeated roots and spurious images.
Both revisions certified every generated case.

## Original questions

At `497d6de7` the evaluation used the original LaTeX of 7,941 eligible
records from the existing three-bank archive. The full manifest has 8,526
entries. The historical exclusions consist of 469 out of scope, 115
ambiguous and one invalid record. These 585 were probed separately. Three
excluded formulas yielded a certified one-variable solution. They remain
outside the comparable sample since a formula alone may omit the task.

For the eligible records, use school interpretation and the recorded
target when present. Keep the requested operation fixed. There were 832
requests for a specific method, 96 remaining requests allowing complex
answers and 40 requests for another action. They were retained in the
denominator and excluded from the general real predicate probe.

| Outcome of `solve` | Records |
| --- | ---: |
| Complete certified real predicate | 485 |
| Wrong kind of input, including bare expressions | 2,494 |
| Unsupported mathematics or multiple free names | 2,264 |
| Ambiguous LaTeX | 753 |
| Rejected syntax | 649 |
| Unsupported notation | 328 |
| **Submitted** | **6,973** |

Of 940 records labeled equations, 293 yielded certified solutions. The
corresponding count for inequalities was 130 of 680. Use `Limits::BATCH`
with a ten-second timeout. Export each certificate, reconstruct a fresh
session, then replay against the original LaTeX with a new budget. All
485 passed. Median proof size was 1,409 bytes, p95 was 2,407 bytes.

A separate offline check used an independent grammar for the accepted
fragment, exact rational polynomials in SymPy 1.14 and independent parsing
of the displayed sets. Critical factors from the source include the original
denominators and radicands. Refine the partition with the supplied and
displayed endpoints. Compare signs on both tails, each interval and each
isolated point. Domain and truth agreed on 8,785 refined cells. Mutating
an endpoint bracket, inserting zero, removing a solution, omitting a hole,
altering a proof cell or supplying a false root isolator triggered failures.
The check covers the given expressions with the documented school
conventions. It does not reconstruct missing word-problem constraints.

After the editor fixes through `0635c435`, the same eligible archive
produced 6,740 solutions accepted by the **legacy** verifier and 529
step warnings. There were 480 cases checked by both routes. Their
solution sets agreed, including the localized editor output. Five
additional questions received complete new certificates. The older editor
had lost arithmetic grouping in 24 incorrect answers and treated an
overbar as a variable name in nine more. The latter now abstain on
unsupported symbolic conjugation. Keep these separate from the
[proof statuses](CERTIFICATES.md#results-and-coverage).

### Explicit systems in the same archive

A separate selection kept real `solve` entries in the systems section
with no specified method or single target. An independent grammar
accepted `cases` with at least two equations, at least two names from
`u, v, w, x, y, z`, rational constants, total affine products and divisions
by nonzero constants. This probe treats all those names as unknowns and
relies on the supplied system as the full question. It excludes general
parameter tasks and matrices of unspecified purpose.

Under this interpretation 152 distinct source systems outside the 485
univariate claims produced independently replayed certificates. An
independent rational reduction in SymPy checked the displayed LaTeX,
the solution dimensions and the free coordinates or the contradiction.
There were 145 points, four affine families and three empty sets.
All 145 unique points also matched the earlier protocol output.

## Native latency

Run on a quiet machine with the release profile.

```sh
cargo test --locked --release -p rustmath --test measurements -- --ignored --nocapture
```

The [test](../crates/rustmath/tests/measurements.rs) validates exact
solutions, deterministic evidence and fresh replay on each iteration.
Measurements at `a1f7b1a5` used x86-64 Linux, rustc 1.101.0, a single
process and eight warmup iterations per case. Times below are microseconds.
Solve includes search and independent checking. Encoding and replay of
the exported answer are measured separately.

| Case | Samples | Solve p50 / p95 | Encode p50 | Replay p50 / p95 | Proof bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| Quadratic | 1,000 | 50.4 / 81.5 | 7.9 | 50.7 / 81.7 | 1,228 |
| Rational cancellation with a hole | 1,000 | 36.6 / 38.4 | 6.0 | 44.2 / 46.4 | 945 |
| Principal root | 1,000 | 79.5 / 82.9 | 11.9 | 60.2 / 63.9 | 1,580 |
| Repeated subexpression | 100 | 66.4 / 69.8 | 4.6 | 51.9 / 53.7 | 703 |
| Seven rational roots | 100 | 800.1 / 816.3 | 24.2 | 208.7 / 214.9 | 3,117 |

## Exact rational systems

A separate release run on the same host used seed `0xB37712F3` with
250 pairs of small rectangular systems, plus three dense square ones
of sizes 32, 64 and 100. Each pair used the same rational coefficient
matrix and both a constructed and a random right-hand side. Every input
passed through the native batch profile as an augmented LaTeX matrix.
The 501 systems of width at most 32 were also written as equations.
Both forms produced the same displayed solutions.

All 503 certificates were serialized, decoded and checked again. SymPy
1.14 checked the displayed coordinates, the free block, the products
of the pivot factors or the contradiction. The small systems also
agreed with independent reduced row echelon forms. The set contained
38 points, 243 positive-dimensional solution spaces and 222 empty sets.

The dense 100 by 100 example took 617 ms for parsing, solving, independent
checking and presentation. Export took 1.3 ms for 650,672 bytes of JSON,
and a separate replay including decoding took 408 ms. The producing
request charged 7,433,971 operations and 171,555,437 bytes. These figures
describe one sample and depend strongly on coefficient sizes.

## Polynomial matrices over a parameter

An exact SymPy comparison over `Q[t]` used seed `0x4413D93` for 2,400
systems with one to seven rows and columns, and zero to three extra
right-hand sides. The set included 1,256 deficient matrices, 1,013
wide matrices and 1,250 cases with row permutations. Compare the selected
minor in pivot order, pivot columns and all 51,321 entries of the
[row identities](ALGEBRA.md#polynomial-matrices-over-a-parameter).
The rank divisor was checked against diagonal matrices mixed by elementary
polynomial row and column additions, or by enumerating maximal minors
with independent cofactor expansion. In 554 cases the selected minor
had higher degree than the divisor. All checks passed.

For `polynomial_left_inverse`, seed `0x1630C15` produced 1,600 matrices
with one to five columns and up to ten rows. Of these, 943 were tall,
1,071 used varying denominators and 273 lacked full column rank. For
346 unstructured cases use the determinant of the cleared matrix or
its Gram matrix. For the others use the known diagonal before polynomial
row and column mixing. Check the multiplier identity in 12,864 positions,
joint primitivity and the real zero sets after removing input poles by
square-free gcd and exact root counting. All matched, including 2,711
exceptional values counted across cases.

On the same release profile, replacing fraction-free Gauss–Jordan on
the Gram matrix with row compression and triangular solves changed the
95th percentile of construction time from 20.13 ms to 1.31 ms. Peak
charged bytes fell from 102,007,484 to 4,577,842. These are cumulative
budget charges, separate from resident memory. A further 36 matrices
of sizes up to 24 by 12 went from five budget failures to none, with
43,888,872 peak charged bytes. Another 45 cases used a unit triangular
matrix with `−(1+t)^k` directly above the diagonal, its tall extension by
dense polynomial multiples, or an identity with redundant dense rows.
Trying shorter rows first and checking columns for units cut 13 budget
failures to zero. The largest required inverse degree was 105.

### Specialization on algebraic loci

Seed `0x56A074A` produced 1,800 rectangular polynomial matrices with
zero to three extra columns. Each defining polynomial had one to four
distinct irreducible factors over the rationals, with multiplicities one
or two and total degree up to 24. A SymPy oracle eliminated **without
division** on each of 4,499 irreducible components. It compared pivot
positions and 6,786 consistency decisions, including 4,143 inconsistent
right-hand sides. The returned moduli multiplied to the original monic
square-free part. All 44,893 coefficient and consistent right-hand-side
identities held modulo their respective factors.

Dynamic evaluation used 2,840 components altogether. It kept the entire
locus together on 956 inputs. Release construction time was 2.08 ms
at the 95th percentile and at most 17.56 ms in this run. The largest
request charged 4,919,645 bytes.

### Finite projection in the plane

Two runs with seeds `0x7c64b82` and `0xc641709` used 1,200 systems each.
The second run changed the coefficient variable or reversed powers in
the other coordinate. The suites mix dense rational rows, vanishing
leading terms, common components, repeated roots, parameter-only
constraints and polynomial combinations. Compare the eliminant with
the square-free generator of the elimination ideal from a separate
lexicographic Gröbner basis in SymPy. Factor each reported modulus and
compute the specialized gcd by Euclidean division over each resulting
field. Every projection and all 2,074 local gcd checks agreed.
The 2,400 inputs included 478 infinite projections and 454 empty sets.
There were 322 vertical components. The largest eliminant degree was 26.

The first version computed the full determinantal divisor and reduced
the whole matrix at its roots. The second stopped at the penultimate
column, used its linear relation on the regular part and normalized
Euclidean remainders. Each time below covers the Rust projection only
in a release binary using the batch budget. Bytes denote charged work
space accumulated during the call. Peak resident memory is a different
measurement.

| Suite | Method | p95 | Slowest | Maximum bytes charged |
|---|---|---:|---:|---:|
| First | Full reduction | 14.391 ms | 1,628.960 ms | 291,516,072 |
| First | Penultimate column | 8.895 ms | 181.233 ms | 43,990,432 |
| Second | Full reduction | 16.268 ms | 765.990 ms | 193,791,168 |
| Second | Penultimate column | 8.824 ms | 76.907 ms | 22,665,744 |

### Separating coordinates in the plane

After `111c68ee`, two independent seeds (`0x7DFCA41`, `0x4562AC7`)
gave 1,200 systems each. They included rational coefficients, mixed
and redundant rows, shared components, grids and multiple points.
SymPy over the rationals determined dimension and the square-free
elimination polynomial by lexicographic Gröbner bases after the
reported linear change of coordinates. It separately expanded both
polynomial identities and substituted the proposed point into
every row modulo the eliminant. There were no mismatches.

| Sample | Infinite | Empty | Complex points | Nonzero shear | Power above one | Extra roots filtered |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| First | 318 | 232 | 1,886 | 794 | 161 | 213 |
| Second | 301 | 254 | 1,892 | 800 | 173 | 219 |

Points count distinct roots per system. All other columns count
systems. The 1,781 finite results gave 3,562 identity checks and
5,089 row substitutions. Maximum eliminant degree was 24. With
the batch budget and a release build, p95 construction time was
3.81 and 5.31 ms respectively, maxima 141 and 200 ms. Peak cumulative
allocation charges were 40,281,324 and 76,583,299 bytes. The timings
exclude input decoding, checking and conversion to real solution sets.

### Homogeneous plane systems

Three independent seeds `0x170DEC9`, `0x40B91A` and `0x17ED31` gave
350 trials each of symmetric cubics, quartic differences, paired
monomials, rational directions and quadratic directions. For the last
two groups, prescribe `X^d` and factors in `Y/X`, then mix both the
coordinates and the equations by invertible integer matrices. Invert
the coordinate matrix on the known points for the exact reference.
The final seed changes both the matrices and the possible radicals.
Each comparison checks the full set of ordered pairs, including empty
answers and duplicate rejection. Trials can repeat a system.

| Input group | Previous verified | Shared directions | Ordered pairs |
| --- | ---: | ---: | ---: |
| Development | 515/700 | 700/700 | 1,403 |
| Held out | 517/700 | 700/700 | 1,425 |
| Additional matrices | 250/350 | 350/350 | 698 |

A first cut lost two systems where all solutions have `x=0`. Both
now exercise a constant affine projection in the regression suite.
Truncating the proof after elimination used to admit a false empty
answer. A conclusion must establish the count, even if every submitted
point satisfies both equations. The legacy source tree, including
local unit tests, went from 415,294 to 414,493 lines. The independent
7,941-input comparison retained all 6,758 verified answers.

### Finite fibers in the legacy solver

The reference systems start from known real points, then apply an
invertible integer combination of both rows and permute the coordinates.
Tests alternate between inferred and explicit variables. Each comparison
requires equality of the entire set of ordered pairs in exact arithmetic
and no duplicates. Counts below are generated trials.

| Seed | Previous verified | Shared projection | Ordered pairs |
| --- | ---: | ---: | ---: |
| `0xD57A0F` | 250/450 | 450/450 | 1,219 |
| `0x5E051F` | 251/450 | 450/450 | 1,226 |
| `0x91E150` | 52/300 | 300/300 | 950 |

The first two seeds include degree drops with and without a surviving
point, independent quadratic fields, repeated factors, rectangular
grids, real and empty quadratic fibers, mixed fields in one fiber and
denominator exclusions. The third combines irrational leading loci,
empty projections, repeated poles, translated circles, independent
radicals and factors of higher multiplicity. Thirteen previous passes
were lost in the first prototype because a repeated denominator added
an excluded component to the checker. The final comparison has no
losses. The two newly accepted results from the 7,941-input comparison
also passed an independent lexicographic Gröbner calculation and exact
substitution of all ten points. The source count in `math-core/src`
fell from 414,493 to 414,351 lines.

## Real root isolation

Seed `0x15A5D3C` covered 1,356 lists of polynomials. These included
96 sparse binomials of degrees 4 through 48 with positive and negative
dyadic exponents, 60 clusters with repeated factors and spacings down
to `2^−256`, and 1,200 mixed inputs. SymPy checked the square-free basis,
root counts, exact rational roots and strict, separated isolators. The
run found 1,253 rational and 3,685 other real roots. A hundred lists
had none. The 95th percentile was 1,874 µs per list in a release build.

On a translated pair of parabolas, checking and repairing a cancellation
that lost two points used 185,849 charged operations, down from 2,270,601.
Cumulative allocation charges fell from 69,151,351 to 4,602,460 bytes.
The largest integer fell from 3,421 to 457 bits. The regression and
`x^24 = 2^−1511` now fit the interactive budget.

Rerunning the archive changed 60 of 485 proofs and 14 displayed
isolators. All 970 old and new proofs replayed. The 14 pairs of sets
agreed on all 450 cells of their joint refinements. Independent comparison
with the inputs agreed on 8,775 cells for the new outputs. The legacy
engine returned unchanged results on all 7,941 records.

### Counting with coprime factors

At `9e2e2e30` the producer built one Sturm sequence on the entire
square-free basis. When adding a polynomial it already knew the
factor coprime to the previous product. Counting by these factors
eliminates the large sequence. The sum of their variation drops
counts the same distinct roots. Replay reconstructs an independent
[count from the submitted definitions](CERTIFICATES.md#the-global-root-count).
The certificate format and arithmetic limits stayed fixed.

For two covers with product degrees 59 and 67, measuring the search
alone required a separate run with a larger allocation budget on
the old revision. The following numbers are cumulative allocation
charges in bytes, independent of physical memory use.

| Degree | Previous search | Factored search | Full solve including replay |
| ---: | ---: | ---: | ---: |
| 59 | 1,150,958,378 | 8,441,906 | 9,565,111 |
| 67 | 868,530,043 | 6,174,487 | 7,369,756 |

Both now fit the original batch budget. In a release run on the
7,941 historical inputs, the native library produced 759 certificates,
up from 757. Every earlier proof was byte-identical. An independent
check of the original LaTeX agreed on 18,453 refined cells and
detected all six changes. The 95th percentile among certified solves
went from 1,189 µs to 726 µs. The median allocation charge rose from
55,168 to 56,293 bytes. The two samples of certified inputs differ by
two cases. Timing includes local noise.

A separate run of the first 1,156 lists at seed `0x15A5D3C` confirmed
1,106 rational and 3,097 other real roots against SymPy. The test
suite also checks an interactive cover with 28 interleaved quadratics.

## Rational functions at algebraic points

Two generated comparisons used the release Rust library, independent
LaTeX readers and exact SymPy 1.14.0 arithmetic. These results describe
the specified test families. They are separate from book coverage.

- Seed `0x51350317` covered 480 images of roots of shifted `t^d − 2` for
  degrees 2 through 6, including extra factors, other poles and closely
  spaced images. A further 432 substitutions exercised strict powers,
  canceled denominators, reordered premises and missing values.
  All 912 cases agreed. There were 243 irrational results, 235 rational
  results, 218 undefined inputs and 216 outside the premises. Both the
  display label and the reusable descriptor were checked for each of the
  478 values. The oracle inverted the denominator modulo the selected
  irreducible factor and checked the result against the returned isolator.
  Replay rejected 3,060 changed requests, premises or outcomes.
- Seed `0x53207A1E` covered 168 combinations of fixed functions and
  restrictions plus 500 shifted rational functions. The latter include
  even and odd poles, removable stationary points, irrational poles,
  flat stationary inflections and higher-degree polynomial parts.
  The oracle differentiated independently and refined the input,
  output and witness boundaries onto one axis. All 668 tables and
  displayed sets agreed on 14,740 refined cells. They contained
  1,528 intervals of variation, 356 vertical asymptotes, 208 strict
  local minima, 189 strict local maxima and 122 isolated points.
  Replay rejected 3,338 alterations of cells or root coverage.

- Global bounds, shuffle seed `0x5D1A12FE`. For `u=x−d/x` with
  `d ∈ {1,2,3,5}`, each open half-axis has an explicit inverse branch
  `(u ± sqrt(u²+4d))/2`. Test `u`, `u²`, `1/u`, `1/(1+u²)`, `u+2/u`,
  `(u²−2)²` and `u/(1+u²)` on 14 restricted domains with two input forms,
  one with a canceled factor `x²−d`. An independent reader parses the
  original LaTeX and displayed answers. The oracle uses the images of
  elementary intervals cut at 0, ±1, ±√2 and ±2 and exact comparisons
  of signed squared values. SymPy isolates irreducible factors and
  resolves the original domains and all optimizing arguments. All 784
  requests agreed on 34,526 refined cells, with 92 empty domains, 328
  infinite bounds, 396 unattained and 660 attained finite bounds. Of
  the latter, 492 had multiple optimizers. The oracle checked 2,112
  displayed values and exact descriptors. Replay rejected all 4,008
  mutations of sharpness, finiteness, emptiness or root coverage.

## Nonlinear questions on affine sections

A separate Python oracle used seed `0x5DD13241` to send 1,950 questions
through the release stdio server. It parametrized two lines independently,
`(1+2u, 3-3u, 5u-2, 7)` and `(u, 1-u, 2+u)/100`, permuted the columns
in all 30 orders across both families and applied elementary row
operations and redundant equations. Adding one or two conditions produced
unique points and contradictions. The 90 systems exercised 270 solves,
480 sign or bound questions and 1,200 comparisons.

A separate LaTeX reader and SymPy 1.14 checked 1,410 displayed sets
on 13,050 refined cells, including holes, repeated roots, constant
coordinates and both signs of the projection slope. The oracle also
checked 1,230 full vectors and their algebraic coordinates. Every claim
replayed from its expanded fields. The server rejected all 9,690 changes
to the variable order, premises, system, question or direction.
The total of 13,590 requests includes the original calls, replays and
rejected mutations. This measures the generated families only.

## Rational graphs

The independent run used seed `0x5c63a4d9`, SymPy exact arithmetic and
the local stdio release. Row order and equality direction varied. The
first family used four positive rational pairs `a,m`, offsets `b`,
four choices of `h` and four coordinate orders.

- `y=b−mx` and `x=(b−y)/m` allow either variable as the parameter.
- `z=(x(b−y)−ma)/(x(b−y)+ma)` gives `z=(x²−a)/(x²+a)`.
- `w=z²(z−h)/(z−h)` leaves a hole at `z=h` even for queries about `x`.
- The independent inverse gives the range `[−1,1)` except `h`, with
  `x=±√(a(1+z)/(1−z))`. The two branches coincide at `z=−1`.
  Additional equations retained all four optimizers in tied cases,
  or forced an empty set.

For another family, `y=2x/(1+x²)` and `z=1−xy` with `y≥0` trace a
semicircle without `(y,z)=(0,−1)`. The oracle used the direction of
`(p,q)` and the two ends of the semicircle to bound `py+qz`. It also
deleted the stationary point using the original denominator `pz−qy`.
The checker had to distinguish attainment from an unchanged sharp bound.

All 2,146 queries and independent replays agreed, including 1,400
comparisons, 426 bounds and 320 solution sets. The run checked 2,686
displayed sets over 14,566 refined cells, 2,082 full point vectors and
714 counterexamples. All 19,314 changes to a request or proof were
rejected. The affine run above also repeated without discrepancies.
The permanent tests include competing definitions, malformed graphs,
a chain of 56 definitions with shared terms and a projected domain
where a denominator is identically zero.

## Joint elimination

A release run with seed `0x5949a557` and a separate SymPy reference
sampled 60 ordered tuples of distinct nonzero integers in `[-11,11]`.
With `L=(ux+v)/(x-p)` the two equations
`(x-h)(y-L)/(x-q)=0` and `(x-k)(y-L)/(x-q)=0` force `y=L`
even at `h` and `k`. Both poles stay excluded. The oracle checked
the two exceptional points, agreement with `L`, a removed point and
bounds of `(x-p)y` on intervals with and without their lower endpoint.
The transposed family `(x-h)(y-k)=(x-h)(y-u)=0` instead requires the
parameter `y`.

Another 25 pairs of integer parameters used `L=(x+1)/(x-d)`,
`Q=x+d+1` and rows `(xP(y-L)-H)/Q=0` and `((x-1)P(y-L)-H)/Q=0`.
Subtraction forces `P(y-L)=0` and then `H=0`. Choices of `P,H`
included shared irrational roots, empty intersections, repeated roots
and zeros only at the two excluded points. Each free vertical line
required a refusal to return a single graph.

All 570 checked questions replayed, with 705 full vectors, 840 displayed
sets and 3,102 refined cells. All 7,680 mutations were rejected. A further
135 requests with free fibers returned errors. Both prior projection runs
also repeated without discrepancies. These measurements apply to the
generated families, with no claim about arbitrary nonlinear systems.

## Disjoint charts at exceptional parameters

The three preceding release runs repeated with 2,146 explicit, 1,950
affine and 630 joint questions. The 60 formerly refused single rows
`(x-h)(y-L)/(x-q)=0` now include the entire vertical line at `h`. The
75 cases requiring an irrational split still returned errors. Replaying
the new 60 proofs after deleting their branches failed in every case.

A separate run with seed `0x5e97611` used 35 rational tuples in
`(x-p)^m (x-q)^n (y-ax-b)/(x-r)=0`. The reference projected out `p,q,r`
on the regular graph and kept two independent verticals. It compared
the printed sets on a SymPy-refined axis, checked exact vectors and tested
both directions of implications with holes. For bounds on
`(x²-h²)(y-x)=0` under `x²≤z` and `(y-x)²≤d`, the reference compared
`√z` with `h+√d`. It also checked the corresponding open limits.

Other families tied algebraic extrema on two different parameter axes,
deleted each optimizer separately and used three nested splits in four
variables. In total, all 647 new questions replayed across 2,021 charts.
Checks included 804 endpoint results and 472 exact vectors. All 9,058
mutations of the question or branch record were rejected. The permanent
tests exercise the same failure modes without an external reference.

## Bivariate linear factors

A release run with seed `0x5d1a7663` compared `split_linear_in_y` on
1,555 expanded inputs with independent factorization in `SymPy` over
`Q`. Random cases used products of up to five affine forms in `y` with
rational polynomial coefficients of degree up to two, extra powers
and polynomial content. Other cases included a nonlinear residual,
an additive perturbation, high contact and repeated poles.

Both sides found 1,044 complete splits and 511 residual cases. All
2,953 distinct factors agreed in monic-denominator form, with 3,288
factors counting multiplicity. Of the complete cases, 776 had nonconstant
vertical content. Median search time was 294 µs and the 95th percentile
was 6,855 µs on this run. Timings exclude transport and the reference.
Removing content before search reduced the work counter for
`x^120 (y-1) (y+2-x) y` from 330,825 to under 7,000 units. The regression
test allows headroom for accounting changes.

## Partial extraction of rational graphs

The same 1,555 inputs plus 1,033 further products exercised
`extract_linear_in_y`. The extension used seed `0xda74547`. Its
rational graph factors can pass through the same point as a branch of
`v²−u^(2j+1)`, `v²−u^(2j)(1+u)` or `v²−(1+u^j)` after translations
`u=x−s` and `v=y−P(x)`. The local rational coefficients of a root need
not extend to a rational function. Deterministic cases included
`(y−x)(y^(d+1)+y−x)` for `d=2,…,12`.

The independent factorization and the release build agreed on all
2,588 residual polynomials, 5,982 distinct factors and their 6,560
occurrences. There were 1,055 full splits, 1,356 partial splits and
177 cases with a nonlinear residual and no rational graph factor.
Median extraction time was 679 µs and the 95th percentile was 11,295 µs.
A separate regression exhausts the operation budget one unit before
completion and requires an explicit resource error.

## Products with both graph orientations

Seed `0x1b6807ca` produced 1,211 expanded polynomials with optional
powers, vertical lines, shared poles, added terms and nonlinear
residuals. Independent rational factorization in `SymPy` agreed on
all 965 complete products and 246 refusals. Of the complete products,
923 required both orientations. The 1,691 direct and 1,332 reverse
factors all matched, including their multiplicities and the residual
coefficient. The median time was 906 µs and the 95th percentile was
7,973 µs for the release build.

A second generator with seed `0x70d8e041` used
`(v−u²)^m(u−v²)^n=0` in `[0,1]²`. It applied affine translations
and independent positive scales `h,k`, permuted the bounds, moved
terms across the equality and expanded the products. On one arc
`u−v=u(1−u)`, on the other `u−v=−v(1−v)`. Hence the largest absolute
difference is `1/4` at `(1/2,1/4)` and `(1/4,1/2)`. The objective
`hk(u−v)` tests the sign and scale. Squaring it tests ties and the
effect of deleting one or both optimizers. Other cases included
removing the endpoints and adding horizontal or vertical components.

The legacy engine matched all 1,001 attained values and declined
all 429 unattained extrema. The earlier 2,028 planar cases also
passed. The 7,941 historical outcomes were unchanged, including
6,758 accepted by the legacy verifier.

## Questions on products of graphs

A release run with seed `0xe66106a` compared 54 products of two to four
affine graphs with one vertical component and an independent hole.
Each system was also expanded. The reference calculated the exact domain
of each graph by removing its intersections with earlier graphs. It
compared the printed sets on a SymPy-refined axis with 7,832 cells.
All 432 questions replayed and all 11,232 mutations failed.

A second run included 36 permutations of factors in a four-variable
system with 18 charts. With `s=x+y` the three equations were
`x(y-x-1)(y-x-2)=0`, `(s-3)(z-s)(z-s-1)=0` and `(s+z-9)w=0`,
on nonnegative coordinates bounded above by `(3,5,9,10)`. The maximum
of `s+z+w` was 19 at nine points. Excluding `s=4`, then `s=3`, left six
and then three maximizers. Excluding `s=9/2` as well gave a unique
maximum of 17. Another family checked ties at algebraic parameters,
poles on one graph and poles in the entire system. All 160 additional
questions replayed with 854 full vectors and 4,160 rejected mutations.

## Changing the parameter within a product

A release run with seed `0x923805A` checked 65 shifted and rescaled pairs
of parabolas. In normalized coordinates the locus was the union of
`v=u²` and `u=v²` in the unit square. Both components contain both
endpoints. The signed difference `u-v` ranges from `−1/4` to `1/4`,
attained on opposite graphs. The squared difference has two maximizers.
Deleting one or both optima and then the intersections tests attainment,
ties and open endpoints. The run checked 325 questions.

Another 144 questions used pairs of rational graphs `y=f_a(x)` and
`x=f_b(y)` on `[1,2]` with `f_a(t)=t+a(t−1)(2−t)/t` and `0<a,b<1`.
Differentiating `3−t−2/t` gives a maximum at `√2`. Thus `y−x` has extrema
`−b(3−2√2)` and `a(3−2√2)`. For `(x−y)/(x−1)` the limits `−a` and
`b/(1+b)` occur only in the excluded limit at `(1,1)`.
Together these families checked 938 charts, 712 bounds and 907 full
vectors. All 469 results replayed and all 18,291 mutations failed.

A separate run with seed `0x94D281A` varied all six coordinate orders and
shuffled equations and sides. For `F(a,b)=(b−a²)(a−b²)` and
`F(x,y)=F(y,z)=0`, fixing `y=t` allows independent choices for `x` and
`z` from `{t²}` and, for `t≥0`, `{±√t}`. At `t=1` the result has four
distinct points. At `t=4` it has nine. A second family first bound `z=x²`
and then exposed only reverse components. Initially, processing a second
split on an empty continuation rejected a valid proof in one variable
order. After closing those paths at the first split with no direct graph,
all 60 questions replayed with 276 charts, 216 vectors and 2,340 rejected
mutations.

## Reviewing derivations on sections

Seed `0x5E4ECA5` generated 48 translated pairs of parabolas
`(v−u²)(u−v²)=0` under `u>0` and 52 systems of the form
`x+y=1, (z−a)(z−b)(x−y)=0`. The checks exercised cancellation in both
directions, omitted cases, candidate filters, invalid division and domain
guards. The release server handled 380 steps, 312 chains and 104 rewrites.
It returned 400 checked edits and withheld 136 corrections as expected.

An independent check parsed the proposed formulas and used SymPy over
1,008 parameterizations to compare 15,736 cells. It also checked 600
algebraic and 460 other coordinate labels. All 2,756 individual claim
proofs replayed. Altering the coordinates, system, question or assumptions
caused all 11,024 changed requests to fail.

## Whole derivation replay

Replaying the 692 steps and chains from the section review and their
400 corrected submissions consumed 2,600 independent mathematical leaves.
All verdicts and proof details agreed. All 9,412 altered requests failed.
The median replay request was 5,552 bytes and p95 was 20,759 bytes.

Seed `0x40B413F` tested 765 additional graphs with correct final answers.
The cases used squaring with candidate filters, conditional division on
the coordinate axes and chained operations on intersecting parabolas.
They included missing branches, impossible exclusions and incorrect
named operations. The checker accepted the 255 valid graphs and rejected
the other 510. All 765 decisions replayed using 8,364 leaves. All 7,089
changes to the evidence, premises, coordinate order, graph or mode were
rejected. The largest replay request in this sample was 48,355 bytes.

### Guarded rewrite replay

Seed `0x5ED8D3A` gave 1,512 requests with cancellations at irrational
points, nested quotients, wrong values, missing guards and guards that
are themselves undefined at poles. All replays agreed, including 840
usable results and 560 refutations. Under premises forcing the source
to be undefined, 56 strict rewrites agreed on the empty domain and 56
derivative requests remained unknown. None exposed a value in those
112 cases. SymPy independently checked 560 normalized formulas and
derivatives and compared the retained domains on 3,024 cells.
All 14,784 changes to claims, guards and evidence were rejected.

## Rectangular systems in the legacy engine

Starting from `b333bd9c`, replacing repeated determinant expansion,
a separate singular solver and redundant verification paths reduced
`math-core/src` from 416,179 to 415,828 lines. The reference archive
retained all 7,941 outcomes, including 6,758 accepted by the historical
verifier. Those checks use the historical confidence policy.

An independent family started with a rectangular diagonal and exact
right-hand sides. Polynomial factors vanish at known parameter values.
Invertible row and column additions hide the diagonal. Shapes range from
two to four equations and two to four unknowns, with equal counts of
square, tall and wide systems. Seed `0x5C0C7DE` gave 237 verified answers
before migration and 720 after, out of 720. A second seed `0x2796C10`
with parameter-dependent row additions gave 347 before and 1,080 after,
out of 1,080. All earlier successes were retained.

Interpret every displayed answer over a rational function field in
SymPy. Collect all real zeros of guards, denominators, diagonal entries
and residual conditions. Check the unique active answer at each root
and symbolically elsewhere. Compare the number of free coordinates and
consistency with the known diagonal, then substitute all assignments back
into the mixed equations. Across both builds the comparison covered 6,690
cases and 16,357 row identities. This family deliberately uses rational
exceptional parameters.

### Parameter-dependent matrix rank

The legacy rank producer now computes the maximal determinantal
divisor through `math-algebra`. An input over a single parameter can
have constant rank despite having no single maximal minor that stays
nonzero. The independent proof still uses original minors. Combining
them by gcd over a single variable checks that they cannot all vanish
on the claimed branch. This removed 47 more production lines from
`math-core/src`, bringing the count to 415,781.

Seed `0x9374512` produced 480 matrices of sizes two through five with
known rank profiles. Constant and polynomial row and column additions
preserved the diagonal rank, including at repeated roots. A SymPy check
of each displayed branch used the union of the original exceptional set
and real roots of the reported conditions. The previous version returned
432 verified answers and included extra branches in 22 of them. The new
version returned 480, covering 1,167 cases with no extra branches. All
7,941 outcomes in the separate historical archive were unchanged.

### Algebraic exceptional parameters

The shared polynomial specialization replaces the dedicated two-equation
linear solver and its separate checker. This removed two versioned
modules. With the new proof checks included, `math-core/src` went
from 415,781 to 415,294 lines.

Two synthetic suites exercise rank changes and compatibility over
irrational parameters. Start from known polynomial diagonals, adjoin
zero rows or columns and apply invertible row and column additions.
In the systems suite, transform the right-hand side with the rows.
The held-out inputs add parameter-dependent row operations. These
suites deliberately concentrate on an old rejection condition. The
rates describe these generated families only.

| Family | Seed | Verified before | Verified after |
|---|---|---:|---:|
| Linear systems of sizes 2 through 4 | `0xe42f3db` | 5 / 900 | 900 / 900 |
| Linear systems, held out | `0xa182987` | 10 / 900 | 900 / 900 |
| Matrix ranks of sizes 2 through 5 | `0x214765` | 0 / 480 | 480 / 480 |
| Matrix ranks, held out | `0xa98cb7` | 0 / 480 | 480 / 480 |

Independently factor all reported guards, assignment denominators and
input diagonal and residual conditions over the rationals using SymPy.
Retain each irreducible factor with real roots. Require exactly one
applicable answer over the rational function field and on each such
factor. Use polynomial remainders for zero tests. Check rank and
consistency against the original diagonal. For a solution, require
the expected number of unrestricted coordinates and substitute the
displayed assignments back into every row. Across both builds this
covered 4,747 system cases, 10,975 row identities and 2,529 rank cases.

A separate regression family used `(ax+y)/c=r` and `ax/d−vy=s` with
four nonzero choices of `c`, seven of `d`, three of `v` and three
right-hand sides. For each of the 252 systems try explicit and inferred
unknowns. Previously one path scaled the row by a constant denominator
while the trace expected the original coefficients. Sharing coefficient
extraction brought the number of verified results from 252 to 504.
The same diagonal and substitution tests checked all displayed cases.

A dense five by five example failed trace replay when its determinant
was first expanded as an expression. Direct polynomial minors fixed
the rejection. For a separate timing check, take the first 96 matrices
from the rank suite in two batches of 48. With the same producer, the
debug batches fell from 24.90 s to 1.36 s in total, including process
start and verification. Every returned record matched. These are local
single-run times.

### Exact real roots in the legacy engine

Starting at `8c289961` a single checked integer root and its
rational extension replace local searches, approximations and
copies scattered across evaluation, factoring, series, equations
and inequalities. Replay takes integer floor roots of the absolute
numerator and denominator and raises both candidates back to the
requested power. The source count in `math-core/src` fell from
414,351 to 413,924 lines including tests in these modules.

Two samples of 600 problems (seeds `0x92CD42` and `0x9E07CB`)
used bases with 18 to 331 numerator bits before reduction. In each
sample 400 exact roots used degrees 3 to 9, 11 or 13 and 200 equations
had the form `x^(m/2) = a^m` for positive rational `a` and odd
`m` from 3 to 11. The reference was the original signed base for
direct roots and `a²` for the equations. Every direct root already
passed. Verified exact answers to the equations rose from 222 to
400 of 400. All 178 previous failures had `m = 9` or `11`. The
general substitution route recovered them without changing the
degree limits of the polynomial solver.

Single debug batches including process start and verification went
from 76.175 to 0.919 seconds and from 139.995 to 1.074 seconds.
These constructed inputs exercise expensive fallback paths. They
are not a general throughput estimate. Across the historical corpus
the legacy verification flag still passed for 6,760 of 7,941 problems
with no changed answers. These checks do not imply certification by
`math-cert`.

The separate native plane release at `8c289961` measured 7,899,416
bytes for the installed standard I/O executable and 8,634,328 bytes
with HTTP. That is an increase of 215,768 bytes since `0ba8be53`
for standard I/O and 205,952 bytes since `ab4839ef` for HTTP.
Neither executable links the legacy root implementation.

### Signed rational powers in the legacy engine

Starting from `ef7d0abf`, a single preimage handles isolated roots,
fractional powers with positive and negative exponents and reciprocal
levels. For a reduced nonzero exponent `m/n`, put `k = gcd(|m|,2)`.
After checking the range and accounting for reciprocals, take the
rational `(|m|/k)`-th root of the target `R` before raising it to `n`.
The checker reads the claimed constant `K` from the polynomial step at
zero and compares the exact rational roots of `K` and `R`. It checks
the whole equation and all real preimages separately. This avoids
expanding `R^n` or `P(x)^m` for large exponents.

Two sets of 600 problems (`0x7C11F9`, `0x5E71DC`) fixed the desired
levels of `x^j` or `(x-h)^2` first. Solving for the coefficients of
the base polynomial forced those levels at `z^n` and, for even `m`,
`-z^n`. Additional cases used unreachable targets and zero. The
reference compared the complete rational sets including cardinalities.
Verified matches went from 101 and 108 to 600 and 600. The new results
include 216 empty sets and 1,814 distinct roots counted per problem.

A second construction (`0xA32EDB`, `0xE2B012`) used 480 quadratic
bases, including reciprocal levels. For each returned root `x` an
independent symbolic check expanded `(A(x-h)^2+B)^2` and compared
it to a prescribed nonsquare rational. The two signs of `x-h` and
of the base identify every possible branch. All 480 matched, with
70 empty sets, 314 pairs and 96 sets of four roots. A separate
regression caught a spurious zero of the reciprocal of a negative
power during development.

The same 6,760 of 7,941 historical inputs passed legacy verification.
Five answer strings changed as perfect powers became rational literals.
Independent real root counts and 24 exact substitutions checked both
versions. Eight production files in `math-core/src` lost a net one
line. Single debug batches on the first two samples took 1.675 and
1.880 seconds before the change, mostly returning early, and 7.777
and 7.675 seconds after it. The earlier exact-root batches took 0.536
and 0.540 seconds with all 1,200 answers preserved.

### Signed monomial systems in the legacy engine

Two batches of 360 systems (`0x503A74` and `0x9E7117`) varied the
coordinate powers from 1 to 8. Each contained 30 cases for each
of twelve constructions. They included dense linear mixtures in
the two coordinates, one or two reciprocals, excluded zero values,
sums and products with repeated or conjugate coordinate values,
different common strides and mixed positive and negative powers.

For conjugates `z` and `z'` in a real quadratic field let `L` be
the least common multiple of the two absolute exponents. The sum
and product of `z^L` and `z'^L` are rational. Independent expansion
in SymPy supplied both permutations and every real lift from the
powers `L/k` and `L/l`, including the inverse cases. The mixed
Laurent construction fixed `x^k + x^(-k)` and the other coordinate
by a dense invertible system. Its two possible levels for `x^k`
are reciprocals. The comparison checked the full distinct set of
displayed pairs as well as the legacy verification flag.

| Batch | Before | After | Points after | Time before | Time after |
| --- | ---: | ---: | ---: | ---: | ---: |
| Development | 327 | 360 | 849 | 14.24 s | 6.05 s |
| Held out | 319 | 360 | 833 | 12.76 s | 6.21 s |

The earlier executable used `aa4740e4`. Each duration covers a
single local run of the debug solver, verification and independent
output comparison. These times describe only this sample. The 74
newly verified systems were split between conjugates and mixed
Laurent terms. The reduced-system step builder now serves the
polynomial, radical and transcendental paths.

### Real order in the legacy engine

Two batches of 720 inequalities each (`0x9a76bb` and `0x9e7119`)
used 24 families with known sign tables. Affine substitutions,
reversal of the two operands and four order relations varied the
answers. The reference transported the tables, including all
undefined entries, and compared the exact interval boundaries and
inclusivity. It included nested radicals, cancellation at holes,
absolute values and identities with restricted domains.

| Batch | Verified at `e9e0e98a` | After transfer | Debug batch time before and after |
|---|---:|---:|---:|
| First | 473 | 720 | 2.727 s to 4.602 s |
| Second | 489 | 720 | 2.697 s to 4.540 s |

All earlier successes were retained. These timings include the
extra completed answers and replay. They measure whole batches
and cannot isolate the cost of one comparison. On the separate
archive, 6,771 of 7,941 traces passed the legacy checks, up from
6,760. Two radical endpoints simplified and a trigonometric
interval union used the shorter period π. Two inputs with a
logarithmic substitution retained their answer and gained a
checked cover in the auxiliary variable. The archive count
includes numerical verdicts on other routes.

The transfer deleted three paired-radical solvers and their three
matching verifier modules. The legacy source tree went from 413,664
to 412,190 lines including the adapters and the lift.

### Logarithmic order in the legacy engine

Two batches of 640 inequalities (`0x7ab05` and `0xe71953`) used
32 sign tables with rational affine changes of variable and random
orientations. The checks compared every endpoint and its inclusion.
A wrong result here means an answer that passed the legacy checks
and disagreed with the analytic reference.

| Batch | Correct at `e2057c0b` | Wrong at `e2057c0b` | Correct after transfer | Debug batch time before and after |
|---|---:|---:|---:|---:|
| First | 400 | 3 | 640 | 3.637 s to 4.880 s |
| Second | 404 | 11 | 640 | 3.663 s to 4.838 s |

All 14 incorrect answers involved logarithmic quotients. For
example, cancelling `ln(u)/ln(u)` without retaining the divisor
admits `u = 1`. The two radical batches retained all 1,440 correct
results. On the separate archive, 6,774 of 7,941 questions passed
the legacy checks, up from 6,771, with all earlier answer strings
preserved. These counts include numerical verdicts on other routes.

The transfer removes four solver and checker modules for radicals
and the separate fixed-argument, fixed-level and common-base paths
for variable-base logarithms. Production Rust in `math-core` fell
from 412,190 to 410,419 lines.

### Real-order radical equations in the legacy engine

Two batches of 720 equations (`0xe076bb` and `0xe07119`) reused the
24 radical sign tables with equality selection, rational affine
changes of variable and random orientations. Two separate held-out
batches of 280 parametric equations (`0xe096bb` and `0xe09119`)
covered tangent squares, point-plus-ray unions, intervals with
interior or endpoint holes, nested conjugate sums, two-root and
four-root sums, reciprocal square roots, quadratic radical
substitutions and disconnected domains. A correct verdict requires
a complete proved set matching the analytic reference without
degrading to `sound_only`.

| Batch | Complete at `40f127c7` | `sound_only` at `40f127c7` | Complete after transfer | Wrong verified | Debug batch time before and after |
|---|---:|---:|---:|---:|---:|
| Core first (720) | 213 | 388 | 720 | 0 | 18.780 s to 12.292 s |
| Core second (720) | 212 | 388 | 720 | 0 | 18.612 s to 12.358 s |
| Held-out first (280) | 148 | 65 | 277 | 0 | 11.236 s to 8.075 s |
| Held-out second (280) | 148 | 66 | 276 | 0 | 11.766 s to 9.115 s |

The remaining 3 and 4 `sound_only` held-out cases are reciprocal
square-root equations whose eliminating polynomial is an unsplit
degree-4 product of two irreducible quadratics, outside the legacy
quadratic-surd boundary formatter. All 1,440 radical inequality
checks and all 1,280 logarithmic inequality checks remained green.

On the separate 7,941-problem archive, 6,782 questions passed the
legacy checks, up from 6,774 (+10 new proved equation solutions,
0 verification failures, 17 mathematically equivalent presentation
changes including 8 upgrades from `sound_only` to proved
`RealOrder`, and 2 dropped numerical-only radical inequalities whose
boundaries are degree-4 nested square roots unrepresentable in the
legacy quadratic-surd field).

The transfer removed `try_quad_rad_subst`, `try_nested_conj_sum`,
their paired verifiers, `try_single_sqrt_elim`,
`try_bilinear_two_sqrt`, `try_multi_sqrt_reduce` and three source
modules (`rad_eq_v43_routes.rs`, `rad_eq_v43_verify_routes.rs` and
`v43_lograd_rad_multi.rs`), while routing recursive radical
subproblems on substituted variables through the checked real-line
partition. Production Rust in `math-core` fell from 410,419 to
409,500 lines (−919) and versioned modules fell from 578 to 575.

Adding [same-base fractional powers](CERTIFICATES.md#same-base-fractional-powers)
to the native real-order layer resolved the remaining 3 and 4
`sound_only` reciprocal-root held-out cases (both held-out batches now
pass 280/280 with 0 `sound_only` and 0 wrong verified, debug batch times
8.075 s to 7.437 s and 9.115 s to 7.699 s) and retired
`try_affine_root_sub` from `v43_lograd_rad.rs`, bringing production Rust
in `math-core` from 409,500 to 409,414 lines.

Extending same-base alignment to integer powers `H₂ = c H₁^(±m)` and
adding `RealOrderProof::Filtered` (requiring a chain of verified
injective steps, three-valued domain checks and strict 1-to-1 ordered
discard matching) retired five further legacy modules
(`alg_eq_v43_rad.rs`, `radical_power_subst.rs`,
`radical_power_subst_verify.rs`, `single_sqrt_rat.rs`,
`single_sqrt_rat_verify.rs`) along with `ReciprocalRoot` and paired
verifiers. Production Rust in `math-core` fell from 409,414 to 407,315
lines (−2,099) and versioned modules fell from 575 to 574. On the
7,941-problem archive, legacy verified answers rose from 6,782 to 6,784
(+2, 0 lost, 0 verification failures), all eight parametric radical and
logarithmic batches remained 100% green, and native archive certificates
remained 852/7,941 (`math-cert`: 8,902 production lines in the same 23
transitive packages).

### Production size after the two parameter migrations

From `1c396ae3` to `64057a71` production Rust in `math-core` fell
from 416,179 to 415,294 lines. The versioned module count fell from
580 to 578. The rank and linear system routes now share polynomial
matrix algorithms. The same 6,758 of 7,941 historical questions still
passed the legacy verification flag. The three changed formula
presentations were equivalent over rational functions.

The following observations use locked release builds from separate
source archives on the same x86-64 Linux host with a shared dependency
cache. The bridge column measures the host shared library. It does
not measure an Android package or WebAssembly output.

| Revision | Bridge bytes | Bridge wall time | Standard I/O server bytes |
|---|---:|---:|---:|
| `1c396ae3` first run | 23,455,200 | 188.978 s | 7,509,096 |
| `1c396ae3` repeat | 23,463,200 | 176.654 s | 7,509,096 |
| `64057a71` | 23,475,432 | 183.237 s | 7,515,720 |
| `fbb78d54` | 23,429,488 | 175.297 s | 7,690,608 |
| `0ba8be53` | 23,434,608 | 176.479 s | 7,683,648 |
| `aa4740e4` | 23,429,360 | 174.680 s | 7,899,416 |
| `59f8b584` | 23,444,728 | 175.320 s | 7,953,200 |
| `e9e0e98a` | 23,513,880 | 175.557 s | 8,070,928 |
| `e2057c0b` | 23,419,208 | 175.344 s | 8,070,928 |

The bridge delta at `64057a71` from the repeat is +12,232 bytes
and +6.583 s. The two baselines differ by 8,000 bytes and 12.324 s,
so these runs alone cannot establish a build time trend. The server
grew by 6,624 bytes. Release builds took 6.660 s and 7.578 s on the
first two revisions, excluding a cached no-op repeat.

From `64057a71` to `fbb78d54` the bridge shrank by 45,944 bytes
and took 7.940 s less to build in this run. The server grew by
174,888 bytes and took 7.041 s to build. This interval includes
simultaneous linear equations on sections, plane projection and
the legacy direction migration. The standard I/O executable uses
the native library and has no dependency on the legacy engine.

At `0ba8be53` the bridge grew by 5,120 bytes and took 1.182 s more
to build. The standard I/O executable shrank by 6,960 bytes and took
6.903 s. This measurement includes the migration of the rational
plane solver. The executable did not yet use a separating coordinate.

At `aa4740e4` the bridge shrank by 5,248 bytes. The build took 1.799 s
less in this run. The server grew by 215,768 bytes and took 7.091 s
to build. This interval includes finite plane sections and both
legacy root migrations. The server size matches `8c289961`.

At `59f8b584` the bridge grew by 15,368 bytes and took 0.640 s more
to build. The standard I/O executable grew by 53,784 bytes and took
6.948 s. This interval includes native rational powers and the legacy
migration of monomial systems.

At `e9e0e98a` the bridge grew by 69,152 bytes and took 0.237 s more.
The standard I/O executable grew by 117,728 bytes and took 7.051 s.
This interval includes radical towers, the parser correction for
nested absolute values and factored Sturm chains.

At `e2057c0b` replacing the paired-radical routes reduced the bridge
by 94,672 bytes. The build took 0.213 s less. The standard I/O executable
was unchanged in size and took 7.425 s.

### Real powers and indexed roots in the native library

Starting from `aa4740e4` two groups of 350 comparisons used
`u = (t-a)/(t-p)` and `v = d(t-b)/(t-p)` for positive integral
`d > 1`. The seeds were `0xD12A7B` and `0x5D2864`. Each group
included 117 queries on `y = x²`. Other cases included deleted
factors, negative exponents, unreduced exponents, absolute values,
nested roots and equal exponents with numerator one million.

The possible boundaries in `t` were the zeros of the two arguments,
the pole, deleted points and the two linear equations `u = ±v`.
An independent check in SymPy 1.14 refined these boundaries with
all endpoints in the returned domain and solution set. Comparing
signs and magnitudes required only rational polynomial signs in
each of 16,656 cells. The previous executable declined all 700.
The new one solved and replayed all 700 and rejected 100 altered
reports or section coordinates. These comparisons target this
specific extension.

On the same historical input set as before, 486 of 7,941 queries
now have a native real certificate, up from 485. No former
certification was lost. Two solutions to absolute value inequalities
changed from quartic isolators to equivalent square roots. An
independent check read the original LaTeX and all 486 displayed
answers, including domains, and confirmed 8,798 cells. It detected
six deliberate alterations.

Two further groups of 350 (`0xAB15A9` and `0x52EE662`) compared a
signed power of `u` against a signed constant power or a different
power of `u`. The constant magnitude was `z^m` for an exponent
`m/n` on the left. The reference split at `|u| = z^n` or `|u| = 1`,
as well as zeros and exclusions. At `74c6829f`, three of the
700 reached operation or replay limits. Testing the original
fractions for equal or inverse magnitudes restored all three.
The resulting 700 solutions and certificates agreed on 12,730
independently checked cells. All 100 changes to reports or
coordinates were rejected. The earlier series of 700 and the
historical set of 7,941 retained their outcomes.

### Arithmetic with square roots in the native library

Two sets of 480 comparisons (`0xAA758` and `0x721B95`) covered 24
families of nested roots, absolute values, deleted factors and signed
quotients. The argument was affine in `x` or `x²`, including 384
queries on `y = x²`. Each family had a separate polynomial sign test
for its original domain and residual. At `423f9903` all 960 exceeded
the supported fragment. All 960 now solve and replay. Independent
checks agreed on 14,140 refined cells and detected 138 deliberate
changes to reports or coordinates.

On the same 7,941 historical inputs, native real certificates grew
from 486 to 757. All 486 previous statements, answers and proofs
were unchanged. Sharing generators with the same square and orientation
recovered seven cases in this run. Two further comparisons exhausted
the batch allocation budget.

A separate reader parsed the original inputs and checked the reported
domains, solutions and truth cells. For the new cases it introduced
one indeterminate per distinct radical and eliminated them by resultants.
For a continuous branch the first nonzero polynomial coefficient in
ascending value degree contains all transitions to or from zero.
The check isolated these cuts together with source restrictions and
output endpoints. Rational interval arithmetic distinguished strict
signs. To confirm zero within a small enclosure it bounded the first
nonvanishing coefficient away from the sum of all higher terms after
factoring out the lowest power. This exposed a parsing error in nested
sized absolute values before publication. After `4125720f` the check
agreed on all 757 answers over 17,987 refined cells and caught six
deliberate alterations. These are counts of native certificates. The
legacy solver uses different methods and verification criteria.

### Real logarithms in the native library

Two groups of 640 queries (`0x7ab05` and `0xe71953`) used 32 families
with analytic sign tables, random affine and quadratic substitutions,
operand reversal and all six order relations. Half used the graph
`y = x²`. All 1,280 were previously outside the native fragment.
The new library solved and replayed all 1,280. An independent reference
checked the domain and solution on 16,094 cells. Changes to 184 proofs
were rejected.

Another two groups of 360 used the same seeds with bases `s^p,s^q`
for signed nonzero exponents and six rational choices of `s`. Comparing
`log_(s^p)(z²)` with `log_(s^q)(v^(2q-p) z)` on `z > 0` has the sign
of `(s−1)(2q−p)pq(z−v^p)`. The solver returned 719 exact answers, all
confirmed on 8,997 cells. One degree-34 comparison on a graph reached
the operation limit. The checker rejected 104 altered proofs.

The separate native archive grew from 759 to 850 certificates on
7,941 inputs. The previous 759 proofs, answers and statements were
byte-identical. An independent reader parsed the original inputs
and factored the new comparisons over formal log symbols with SymPy
1.14. Exact algebraic sign tests on each linear factor confirmed all
2,967 cells for the 91 additions. The full audit confirmed 21,420
cells and detected six deliberate alterations.

### Same-base fractional powers in the native library

Checked arithmetic on rational functions of fractional powers of a
single rational base `H(x)` covers mixed indices, reciprocals,
Möbius and polynomial plain-term embeddings, branch-preserving holes,
zero-branch transitions, logarithmic operands and power-of-two promotion
to quadratic towers. On the 7,941 historical inputs, native real
certificates grew from 850 to 852 (+2 affine cube-root equations, 0
lost, 0 claim or answer changes, 0 replay or invariant failures; 32
existing proofs switched to equivalent same-base witnesses). End-to-end
`rustmath-mcp` checks confirmed certified solve and independent replay
across mixed-index, reciprocal, hole, negative-base and logarithmic
cases, and unit/integration suites reject missing eliminant factors and
tampered cell verdicts.

The isolated checker now contains 8,859 production Rust lines in the
same 23 transitive packages and passes `make replay-isolation` with 11
linear and 71 real-line tests.

### Finite intersections on a separating coordinate

After `0ba8be53` two sets of 120 systems (`0xC5C4952`, `0x5E492AC`)
used two independent linear coordinates with integer slopes. Each
coordinate satisfied a polynomial with two or three prescribed roots,
including repeats. The equation rows mixed both polynomials by an
invertible matrix, sometimes with redundant or additional equations.
Exact inversion, filtering and 2,036 substitutions gave 868 real
points across the 240 systems. The sample targets systems outside
the earlier graph planner. All 960 requests were unsupported by
the server from `ab4839ef`.

The same requests on the new implementation produced 480 solution
sets, including exclusions and extra premises, 240 sharp bound pairs
with all winners and 240 counterexamples. All 960 certificates
replayed. Independent checks of 2,320 original-coordinate vectors
and both bounds gave 5,120 matching scalar labels. All 2,400 altered
requests or certificates were rejected. In the full-set queries
61 projections used a nonzero shear and 24 needed a lifting power
above one. With proof detail over an already running standard I/O
connection, the two samples had p95 round-trip times of 8.60 and 9.62 ms.
These times include rendering the point vectors and exclude replay.

### Simultaneous linear equations on real sections

Two generated sets of 80 systems each used seeds `0x7eef002` and
`0xecaa944`. Start with `(t−aᵢ)((U X)ᵢ−fᵢ(t))=0` for two or three
distinct breaks, quadratic or lower `fᵢ` and an invertible triangular
matrix `U`. Mix the rows by a full column rank Vandermonde matrix,
sometimes with a redundant equation or a pole. The held-out set also
transposed the triangular change and reversed the mixing columns.

Determine points directly from the diagonal equations. For the bounds
checks constrain each residual `(U X)ᵢ−fᵢ(t)` to the unit interval
`[−1,1]` and optimize their weighted sum. A regular point has value
zero. At most one residual is free at any singular parameter. The last
one has the greatest weight and reaches both extrema. An independent
SymPy calculation checked 2,812 row substitutions. Across both sets
the server returned 320 certified solution sets, 160 certified ranges
and 160 disproofs. All 640 original proofs replayed. All 1,440 mutations
of the block, branch list or request were rejected.

## Parameter extrema in the legacy engine

Replacing four paths for quadratic constraints reduced `math-core` from
421,863 to 420,528 production lines and removed two versioned modules.
The same 7,941 internal inputs produced 6,752 `Verified` results, two
additional answers and one correction. No verified result was lost.
For the corrected problem the admissible parameters satisfy
`(a²−1)(a²−4) ≥ 0`. The objective `4−2(a−1)(a−2)` attains 4 at both
1 and 2. The old answer omitted 2. The three changes were checked
separately against the original questions.

A separate run with seed `0x1081ACD5` used twelve variants of
`L = 2u−3v−t = 0` and `(v−kt)² + t²−4 + (mu+nv)L = 0` with renamed
variables, shuffled rows and expanded terms. The explicit solutions are
`v = kt ± √(4−t²)` and `u = (3v+t)/2`. On these two branches the objective
`c+b((2u−3v)²−1)²+(v−kt)²+t²−4` reduces to `c+b(t²−1)²`.
An independent enumeration of the five points `−2,−1,0,1,2` and four
monotone intervals applied nine sets of constraints to each variant.
It checked minima, maxima and their complete optimizer sets. All 312
attained results agreed. The other 156 inputs, including 36 perturbations
that distinguish the two branches, produced no verified answer.

## Planar extrema

Against `68ecd912`, replacing separate polygon, strip, product and
sampled elimination paths reduced production `math-core` from 419,093 to
417,512 lines. The versioned module count fell from 593 to 586. Of the
same 7,941 historical inputs, 6,757 passed the legacy verifier. All 6,756
previously accepted answers survived. In the additional result the
objective is `|(2−c)(2b−b²)|/2` with `0≤c≤2` and `(2−c)(b−c)=0`.
When `c=2` the value is zero for every `b`. When `b=c` the derivative of
`c(2−c)²/2` is `(2−c)(2−3c)/2`. The maximum is `16/27` at `c=2/3`.

An independent rational oracle with seed `0xE2DAD083` generated 78
groups of 26 cases. Five families used invertible affine changes of
coordinates on rectangles and triangles. The others included unbounded
vertical components, strict endpoints, removed lines, flat restrictions,
ties across components, absolute values and quadratic sides. All 1,794
attained extrema agreed exactly. All 234 unbounded or unattained
requests for an extremum were declined.

Regression tests include a previously accepted upper bound for `y²`
on `(x−1)(y−x)=0` with `0≤x≤2`. On `x=1` the value is unbounded.
A separate mutation changes the attaining point while preserving a
correct value. For the 63 triangles `x,y≥0`, `kx+y≤h` with `1≤k≤7`,
`1≤h≤9`, the tests check equality in `4kxy≤(kx+y)²≤h²` and reject
both a wrong witness and a feasible point with a suboptimal value.

## Analytic extrema in the legacy engine

Against `3b07f8d0` the common binder, angle table and extremum
checks reduced production `math-core` from 417,512 to 416,147 lines.
The versioned module count fell from 586 to 580. Of 7,941 historical
inputs the legacy verifier accepted 6,758 answers. All 6,757 previous
results survived unchanged. The additional result is
`max(x/2+sin²(x)) = π/4+1` on `[−π/2,π/2]`. Both summands reach their
upper bounds at the right endpoint.

On `[10π,50π]` a grid of 41 equidistant samples of `sin²(x)` consists
entirely of zeros. The old check accepted zero as an upper bound.
Other regression tests cover omitted minimizers on a shifted interval
and on the real line, an optimizer outside the interval, a removed
point under a zero power, substitution of a different bound variable
and an unresolved parameter in a filter on the candidate roots.

For a linear drift plus a single harmonic the derivative has one
weak sign or two distinct stationary phases per turn. The checker
verifies the phase count and the integer range of each progression.
Objective values at successive occurrences of a phase form an
arithmetic progression. Its first and last terms suffice for the
value. With zero drift a request for all optimizers needs every
occurrence of a winning phase.

Independent checks used the following generated inputs.

- Seed `0x5ECAE3A1` gave 1,248 harmonic questions with translated
  intervals, changed frequency, phase and drift, and 468 radical
  questions. For `c√(u²+d)+bu` with `d>0` and `c>|b|` the minimum
  is `√(d(c²−b²))` at `u=−b√(d/(c²−b²))`. The oracle applied
  affine substitutions and sign reversal. All 1,716 answers agreed.
- Seed `0x1C03E88` gave 80 groups for `w/((bt−a)²+c)` where
  `t=(p/q)^x`, `0<p<q` and `a,b,c>0`. All 160 requested extrema and
  optimizers agreed with `w/c` and `log_(p/q)(a/b)`. In all 80
  variants with an extra quotient undefined at `bt=a` the engine
  declined to report an attained extremum.

## Exclusion and candidate coverage in the legacy engine

Against `e85931dc` the internal protocol rerun went from 6,752 to 6,755
accepted traces among the same 7,941 inputs. All earlier displayed values
survived. In 85 textual answers the only change was a narrower coverage
claim. Periodic results now expose that claim in the structured response
too. This comparison uses the archived protocol conversion, independently
of editor and native LaTeX measurements.

A separate audit read the proof output of 1,069 one-step traces selected
by method family or a real emptiness result. It found 81 numeric periodic
sets, 55 numeric root sets and 30 numeric tuple sets. All 166 carried
`sound_only`. Fifteen tuple checks previously marked as symbolic relied
on samples of integer parameters. Four numerical exclusions now have
exact witnesses from incompatible real domains or strict bounds.
One periodic result gained an exact proof through angle reduction.

The three additional candidate sets were checked separately.

- With `sin(t) = 1/√3`, the product `|sin(t) sin(3t)|` equals `5/9`.
  Both inverse branches give the same base-`9/5` logarithm, −1.
- The zero set of `(cos x − sin x + √2) √(−x² − 7x − 12)` includes
  the two endpoints −4 and −3 and the interior contact −5π/4.
- For `t = 3^(3^x)` the equation `t + 3/t = 4` gives 1 and 3. Only
  3 is attainable, at `x = 0`.

A generated replay run with seed `0x15aafc23` accepted all 516 valid
claims and rejected all 721 invalid ones, including perturbations smaller
than floating-point resolution. Independent substitution and log-chart
runs covered 792 and 960 generated problems respectively. The permanent
regression examples are in `math-core/tests/finite_sampling.rs`.
These numbers concern the legacy checker. Version 2 certificates have
a separate acceptance path.

A separate exact factor test generated products of affine expressions in
`x` and a strictly monotone logarithm or exponential (seed `0x34f9503e`).
Rational coordinates were chosen first. Orienting each pair of slopes
to agree on the graph gives a unique simple root for each factor. The
test expanded the products and retained the original factors only in
the oracle. All 512 correct claims passed, including repeated roots and
reordered lists. All 960 claims with a missing root, wrong multiplicity,
small perturbation or extra unaccounted factor failed.

The closed-angle check used exact symbolic references for sine, cosine,
tangent, cotangent, secant and cosecant at `aπ/n`, with `n` in 3, 4 and 6
and `−n ≤ a < 2n`. A rational target and the angle value determine the
right side of a linear equation. Zero slopes and literal zero angles were
excluded. All 336 finite nonzero slopes produced the correct single root
and all 48 poles were declined. The checker reads rational coefficients
of `π` independently of the solver. It examines every factor even when
an earlier one vanishes.

In the 7,941-question run the newly covered equation
`√(sin(3x)) tan(2x−π/6) = 0` has four families. The sine zeros exclude
the tangent poles, leaving `0` and `2π/3` modulo `π`. The tangent zeros
with nonnegative radicand have residues `π/12` and `19π/12` modulo `2π`.
Eight finite sets gained completeness without changing any listed root.
These include two renderings of the same logarithmic equation.

## Checker isolation

At `74e60777`, before separating historical replay, the `math-cert`
source tree had 15,465 lines. The release Rust library archive was
27,751,592 bytes on the measurement host. Immediately after separation
the corresponding measurements were 2,814 lines and 3,749,078 bytes.
The conservative dependency count including the checker itself dropped
from 26 packages to 23. The checker now uses the integer and base
libraries of Malachite directly. The historical crate contains a further
12,640 lines and imports the current arithmetic primitives.

These are compilation boundaries. They do not measure how many branches
a particular proof executes, the size of an installed application or a
complete end-to-end trust boundary. The parser, binding logic and linked
arithmetic dependencies have separate costs. All 233 named checker tests
across 43 integration targets matched before and after separation, with
zero ignored in either inventory. All passed, as did 28 tests in the
12 teaching suites which consume historical certificates.

After adding global bounds and affine section replay, the isolated
checker has 3,323 production Rust lines and 23 packages. The release
archive measured 4,706,900 bytes in the same profile. A fresh standalone
build ran 11 linear and 34 real-line tests. The historical verifier is
absent from that build.

Rational graph replay brought the count to 3,701 production Rust
lines with the same 23 packages. The release archive measured 5,190,370
bytes. The standalone build ran 11 linear and 39 real-line tests.

Joint elimination raised this to 4,002 production lines and 5,387,266
bytes. The same 23 packages sufficed. The standalone build ran 11
linear and 42 real-line tests.

Disjoint charts raised this to 4,309 production lines and 5,625,018
bytes. The standalone build ran 11 linear and 48 real-line tests,
with the same 23 packages.

Product checks brought independent replay to 4,665 production lines in
the same 23 packages. The release archive measured 6,258,938 bytes.
The standalone build ran 11 linear and 51 real-line tests.

Checking reverse graphs and their ownership conditions increased the
checker to 4,933 production lines. Its release archive measured 6,317,846
bytes. The standalone build ran 11 linear and 52 real-line tests, with
the same 23 packages.

Reproduce current counts using `make layers` and archive size with
`cargo build --release --locked -p math-cert` followed by the byte count
of `release/libmath_cert.rlib` under the Cargo target directory. Use the
same toolchain, profile and target for comparisons. `make replay-isolation`
exercises the current checker in a temporary workspace.

## Process and transport

The `497d6de7` stdio executable measured 4,736,120 bytes in release mode.
The client used one JSON-RPC call with the 2026-07-28 protocol metadata
and read the complete response, including structured and textual output.
The file cache stayed warm. A launch sample used a new process. Steady
samples used one open connection. Every reply was checked for the expected
status and mathematical result.

| Request | Launch through first reply p50 / p95, ms | Steady p50 / p95, µs |
| --- | ---: | ---: |
| Quadratic | 2.46 / 2.64 | 82 / 269 |
| Rational cancellation | 2.39 / 2.54 | 59 / 72 |
| Deliberately exhausted budget | — | 17 / 22 |
| Lost-root diagnosis with repair | — | 164 / 188 |
| Square followed by filtering | — | 549 / 616 |

Each launch series used 60 samples and each steady series used 500,
after discarding three warmups. The steady process reported a 4,980 KiB
resident high-water mark on Linux. Resource counters in the library
measure charged work and allocation estimates separately.

For historical context the `6a628c8a` internal executable measured
41,664,832 bytes. Its process-per-call median including exit was 14.24 ms
for the quadratic and 13.49 ms for the rational equation. That executable
included the wider topic catalog, a different input protocol, step
construction and a different verifier. A ratio between the two executable
sizes or latencies would conflate those changes.
