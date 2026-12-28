# RustMath architecture

This document defines the v5 boundaries. The [migration ledger](known-gaps.md)
tracks implementation status. See the [v4 reference](ARCHITECTURE-v4.md) when
porting an existing topic.

## One mathematical interpretation

A request names the operation, LaTeX source, interpretation mode, ordered
targets, base set, explicit assumptions and a resource policy. Expressions
enter through the Rust LaTeX parser. Protocol objects carry control fields
and evidence. A caller cannot supply an alternative expression tree in a
request. The public programming interface is a native Rust library. The
Model Context Protocol server is a separate local product.

The editor needs holes, cursor positions, selection anchors and partially
typed input. Keep that editable document separate from mathematical
expressions. Only complete input is eligible for evaluation. The internal
application bridge preserves the original LaTeX and translates diagnostics
and presentation data. Mathematical decisions stay in Rust.

## Dependency direction

| Module | Responsibility | Allowed local dependencies in the new path |
| --- | --- | --- |
| `math-kernel` | Immutable terms, symbols, occurrence locations, contexts and budgets | None |
| `math-parse` | LaTeX syntax, diagnostics, canonical printing | Kernel |
| `math-algebra` | Exact arithmetic, reductions, sets, root isolation and evidence construction | Kernel |
| `math-cert` | Independent replay of current claims, exact rationals and polynomial arithmetic | None |
| `math-cert-legacy` | Historical envelopes, topic routes and corresponding Lean export | Certificate primitives |
| `rustmath` | Public Rust operations, interpretation, binding evidence to the requested claim, sessions | Kernel, parser, algebra, certificate checker |
| `math-mcp` | Transport, tool discovery, validation and resource accounting | Rust API |
| `math-tutor` | Educational routes, explanations and graph specifications | Rust API |
| `math-steps` | Localized teaching content and presentation | Tutor, Rust API |
| `math-ffi` | Internal application transport | Tutor, steps, Rust API |
| `math-oracle` | Development-only differential tests | May call the public API from the harness |

During transfer, the application and development tools also depend on
`math-core`. No new library or protocol dependency may lead back to that
dispatcher. The old polynomial adapter may call `math-algebra` and
`math-kernel` for exact polynomial operations, elimination, and real
covers. The validator rebuilds the operands from the original question,
in the small program language of `math-cert`. It calls that checker
directly. The legacy verifier cannot import the search adapter, and
none of the new libraries depend on the legacy representation.

The current checker builds in a [standalone workspace](CERTIFICATES.md#checker-isolation).
Historical replay uses its exact arithmetic. Only development tests in
`math-steps` need the historical checker. No production dependency from
the Rust API, server, application or current checker leads to that library.
The native ordered-field proof generator stays in `rustmath`.
The checker cannot call the solver, parser, a presentation layer
or an oracle. A build dependency has the same review requirements as a
runtime dependency. Keep the independent side of an oracle separate from
the adapter that calls the code being tested.

## Values and occurrences

An immutable expression is an atom or a head with an ordered sequence of
arguments. Intern equal symbols and structurally equal nodes. A new head
need not edit a global list of topics, methods and answers. Polynomial
vectors, matrices and algebraic numbers are specialized values with explicit
conversion requirements. General expressions can remain unevaluated.

In `(x+1)^2+(x+1)^2` the two additions can denote one node. Their origins,
selection paths and step highlights are distinct. Store spans on an occurrence
tree beside the shared graph. Rewriting one occurrence rebuilds its ancestors.
An identifier is local to its owning graph. Do not serialize it as a durable
mathematical identity.

Structural identity is useful for caching. Mathematical equality also depends
on the interpretation, domain, assumptions and definition environment. Cache
only complete results with all of those inputs and the operation in the key.
Never reuse an interrupted answer or a certificate for a different claim.

## Context and resource ownership

A context captures definitions, assumptions, interpretation and a profile.
A snapshot remains stable when a branch adds a definition. Restore and fork
operate on explicit handles. A stateless call cannot inherit a previous
client's premises. Reject inconsistent assumptions before reporting a
universal result as useful. Definitions and rewrite rules require lexical
scope, capture avoidance and bounded recursion. They cannot invoke host code.

A request draws from one budget across parsing, normalization, search,
evidence and rendering. Account for time, work, depth, bytes, nodes, integer
bit growth and cancellation. Check before allocating large intermediates.
A request can lower the host limits. Session accounting also covers retained
state. Distinguish unsupported mathematics, malformed input, exhausted work
and cancellation. None grants proof authority.

An algorithm may require a univariate polynomial or rational coefficients.
Name that precondition in the capability record. A generic expression is
still well formed outside the algorithm's domain. Historic editor caps on
matrix size or polynomial degree are absent from this representation.

## From search to an answer

1. Preserve the source and expose the parsed interpretation, symbols and mode.
2. Collect the original domain before cancellation or substitution.
   A reciprocal requires its operand to be defined and nonzero.
3. Pick an operation by its mathematical hypotheses. An exact polynomial
   reduction records both its result and any exceptional points.
4. Bind the independent claim to the original request, including assumptions,
   direction and requested completeness. Replay the proposed evidence in
   `math-cert`. See the [certificate contract](CERTIFICATES.md).
5. Return the result with separate truth, reason, domain, coverage, open
   obligations and diagnostic fields. A client can request evidence without
   embedding it in every short response.
6. Tutor may choose a different derivation for clarity. Each presented change
   must follow from that derivation. A proof of the final identity alone
   cannot justify a misleading intermediate step.

For [questions on systems](RUST_API.md#projected-questions), binding
one more coordinate may create several rational graphs or leave a line
over an exceptional parameter. The library interpolates polynomial
coefficients and proposes factors in both orientations. A factor can
switch the free coordinate. All preceding definitions and exclusions
then follow the new parameter. The checker independently evaluates
the original syntax in a polynomial ring and proves the partition,
including intersections, poles and residual equations. Only then can it
combine decisions or extrema across the charts. This keeps factor search
outside the trusted code.

When neither axis separates the points of a finite plane system,
the planner can use a [linear combination](ALGEBRA.md#separating-linear-coordinates).
Polynomial identities let the checker prove the coordinate map
and exact support without reproducing the matrix elimination. The
ordinary real-line verifier then handles the projected question.

## Transport and testing

Standard input and output are the first local transport. An optional HTTP
server requires explicit startup. Each proof graph names earlier dependencies,
case hypotheses and a conclusion. Recheck dependents after edits. Keep
session handles explicit and separate from protocol connection state.

The CI policy checks layers, file cohesion, unwanted specialization, dependencies
of the checker, negative tests and independent oracles. Report build time,
binary size, memory, latency, replay cost and the remaining migration surface
together. Track teaching quality and mathematical correctness independently.
