# How RustMath makes decisions

A person reading a solution and a program composing two operations both need to
know what an expression means, where it is defined and what has been proved.
Preserve those facts even when a shorter answer looks obvious.

## Keep the question intact

Interpret the original LaTeX before doing algebra. Retain the source of each
occurrence, the base set, the ordered unknowns and the caller's assumptions.
Show the interpretation. Return ambiguity when the notation does not determine
a unique reading in the selected mode.

The expressions `x/x` and `1` agree wherever the first exists. As real partial
functions they differ at zero. Cancelling a factor can change the question.
Every comparison must say which notion of equality it uses. A solver may ask
for a premise. It cannot grant itself that premise.

## Generalize before expanding

State the mathematical preconditions of a method before implementing it.
Find all consumers of the same operation. Extract one implementation, move
the callers and delete the redundant paths. Keep independent proof replay
separate. Reuse root isolation, set operations, substitution, case partitions
and quantification across topics. A distinct algorithm needs a mathematical
reason or a measured resource advantage.

Books and user reports supply regression cases. A page, exercise identifier,
release number or particular tuple of coefficients cannot select a production
algorithm. For each new family, test a transformed input and a nearby example
that violates the hypotheses. Score unseen cases independently. A smaller
supported domain is acceptable when a counterexample invalidates an old claim.
Record the withdrawal and retain the failing case.

## Require evidence

Search proposes. A small independent checker replays a claim provided by its
caller and bounded evidence from an untrusted producer. Only a successful
replay in `math-cert` can yield `Certified`. Track proof of a statement,
validity of the stated reason, open conditions and coverage separately.
One counterexample suffices for disproof. Thousands of matching samples
cannot prove a universal claim.

A Rust replay, a theorem about a formal model and a checked correspondence
between them have different scopes. Publish their scopes and the limits of
numeric estimates. Unsupported cases and resource exhaustion must tell the
caller what remains unknown.

## Share semantics across products

The expression model is open to new heads and user definitions. Sessions
carry immutable contexts. Mathematical limits belong to documented algorithms.
Resource limits belong to explicit policies, including mobile profiles.
A smaller budget may yield less information. It must preserve every guarantee
attached to a successful result.

The Rust library, Model Context Protocol server and tutoring application
share mathematical operations. Tutor chooses an understandable route,
explains each transition in the supported languages and presents formulas
and diagrams accessibly. An operation can be available in the library while
its teaching material is unfinished. Document these capabilities separately.

## Make the cost visible

Measure clean and incremental builds, binary size, latency, peak memory,
the trusted dependency graph and the amount of evidence required for replay.
Keep modules cohesive. Review modules over 500 lines and document exceptions
for indivisible algorithms. Splitting a duplicated method across smaller
files does nothing to address its cost.

Preserve reproducible seeds, minimal counterexamples, checks on altered
evidence and independent oracles. Keep private datasets, machine configuration
and generated bulk output outside the repository. Prefer small fixtures that
explain the property being tested.
