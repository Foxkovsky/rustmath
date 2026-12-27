# Native Rust library

Use the `rustmath` workspace crate. The API is in development. All mathematical
text, including variable names and assumptions, uses the [LaTeX subset](LATEX.md).

```rust
use rustmath::{Goal, Query, Result, Session, Status};

fn check() -> Result<()> {
    let session = Session::default();
    let mut budget = session.budget();
    let claim = Query::compare(Goal::Solutions, "x^2=x", "x=1");
    let checked = session.run(claim, &mut budget)?;
    assert_eq!(checked.conclusion().status, Status::Disproved);
    assert_eq!(checked.conclusion().lost.as_deref(), Some(r"\{0\}"));

    let proof = checked.export(&mut budget)?;
    let again = session.verify_certificate(claim, &proof, &mut budget)?;
    assert_eq!(again, checked);

    let child = session.assuming(r"x\ne 0", &mut budget)?;
    assert_eq!(child.run(claim, &mut budget)?.conclusion().status, Status::Certified);
    Ok(())
}
```

## Choosing a question

| Request | Claim checked over real numbers |
| --- | --- |
| `session.solve(p, budget)` | All true points of a predicate, including isolated points |
| `Query::sign(x)` | Positive, zero and negative sets of a scalar, with its domain |
| `Goal::Strict` | Same domain and values, including undefinedness of predicates |
| `Goal::Common` | Same values on a nonempty overlap, with both domains reported |
| `Goal::Solutions` | Equal sets of true points of two predicates |
| `Goal::Implies` | Every solution on the left satisfies the right |

`Query::compare` takes a binary goal and both operands. `check_equivalence`
is shorthand for `Strict`. For predicates, `lost` and `extra` are the two
directed differences of their solution sets. An extra solution on the
right does not disprove a forward implication.

## Inspecting evidence

`Checked::statement` shows the parsed claim, including the target and
assumptions. `Checked::conclusion` reports the outcome and exact sets
restricted to those assumptions. `complete` describes the checked
partition. It can be true even when the claim is false. Inconsistent
assumptions and empty common domains give `Unknown` with a reason.
An error during parsing, search or replay produces no `Checked` value.

The output notation `\operatorname{Root}(P,(a,b))` denotes the unique
real root of `P` in the open interval `(a,b)`. It is a display form for
algebraic numbers. Use `Checked::certificate` for the ordered rational
points, isolators, cell states and exact counterexample location.
For storage use `Checked::export`. To [replay](CERTIFICATES.md) untrusted
evidence supply the expected LaTeX question independently to
`Session::verify_certificate`. The decoder rejects unknown fields,
duplicate keys and noncanonical coefficients.

## Resources and snapshots

Clone `Session` to fork it. `assuming` and `for_variable` return new
values. Save a snapshot by retaining the previous value. The default
interpretation is school mathematics. `Session::new` selects a mode and
budget profile. Without an explicit target, a single free name is
inferred across all inputs and premises. Constant questions default to `x`.

Use a fresh `session.budget()` per request or share one budget across a
larger operation. Retain `budget.cancellation()` to interrupt work from
another thread. `budget.usage()` exposes the counters. Large proofs need
enough input and output capacity for the complete envelope. The independent
checker also enforces its own [limits](CERTIFICATES.md).
