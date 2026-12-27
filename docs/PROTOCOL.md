# Local reasoning server

`rustmath-mcp` is the Model Context Protocol product. It uses standard
input and output. It does not open a network listener. Build from the
workspace with `cargo build --locked --release -p math-mcp` and configure
the client to launch the resulting `rustmath-mcp` executable without
arguments. When the binary is on the executable search path, clients that
use a command and argument list can use the following registration.

```json
{"command":"rustmath-mcp","args":[]}
```

The server implements [discovery](https://modelcontextprotocol.io/specification/2026-07-28/server/discover)
and [request metadata](https://modelcontextprotocol.io/specification/2026-07-28/basic/index)
for the 2026-07-28 revision. It also accepts
[initialization](https://modelcontextprotocol.io/specification/2025-11-25/basic/lifecycle)
for the 2025-11-25 and 2025-06-18 revisions. See the protocol specifications
for [stdio framing](https://modelcontextprotocol.io/specification/2026-07-28/basic/transports/stdio)
and [tools](https://modelcontextprotocol.io/specification/2026-07-28/server/tools).

## Calls

Start with `capabilities` for examples and live limits. Each formula is a
[LaTeX math body](LATEX.md). Escape backslashes once when writing JSON.
The following examples show the parameters of `tools/call`, excluding
any required protocol metadata.

```json
{
  "name": "verify_step",
  "arguments": {
    "left": "x^2=x", "right": "x=1", "goal": "solutions",
    "reason": {"rule": "divide", "divisor": "x"}
  }
}
```

The step loses zero. Both the proposition and the stated reason fail.
For a forward candidate step, verify the remaining direction before
accepting the answer.

```json
{
  "name": "verify_chain",
  "arguments": {
    "start": "\\sqrt{x+2}=x",
    "steps": [
      {"kind":"step","from":0,"to":"x+2=x^2","goal":"implies","reason":{"rule":"square"}},
      {"kind":"filter","from":1,"to":"x=2"}
    ]
  }
}
```

| Tool | Purpose |
| --- | --- |
| `parse` | Inspect the interpretation, canonical LaTeX and names in a formula |
| `check_equivalence`, `find_counterexample` | Check `strict`, `common`, `solutions` or `implies` and report an exact witness on failure |
| `verify_step` | Assess a proposition and its optional reason separately |
| `verify_chain` | Verify a proof graph, case coverage, filters and final answer |
| `solve` | Compute all true points of a real predicate |
| `analyze` | Determine the domain, zeros and signs of a scalar |
| `differentiate` | Compute or verify the derivative of a rational function with its original domain |
| `simplify`, `transform` | Generate or check a rational rewrite with domain restrictions |
| `verify_certificate` | Independently replay the supplied certificate against a separately specified question |
| `session` | Manage explicit, process-local contexts |

See the [native API](RUST_API.md) for proof semantics. Supply
`interpretation` (school or programmable), a LaTeX `variable` and
`assumptions` as needed. For a certificate pass `goal`, `left`, optional
`right` and `certificate`. Supply the original context.

For `differentiate`, pass `expression` alone to generate a derivative.
To check proposed work add `candidate` and optional `guards`. Asking for
`detail` equal to `proof` returns independent `domain_check` and
`value_check` evidence when a value can be certified. Supply the guards
as additional assumptions only for replay of the value check, after
verifying the domain check against the original premises.

```json
{
  "name": "differentiate",
  "arguments": {
    "expression": "\\frac{x^3}{x}", "candidate": "2x", "guards": ["x\\ne0"]
  }
}
```

## Reading responses

Tool results contain structured data and the same JSON as text.
A counterexample is a successful computation. The checked proposition
has status `disproved`. Check `accepted` before trusting a step or graph.
An invalid derivation can end in a correct answer. Inspect `claim_status`
and `reason_status` for steps, then `first_issue` and `endpoint` for chains.
Numbers in display formulas and counterexamples are exact.

`detail` selects `minimal`, `standard` (default), `detailed` or `proof`.
`include` can request `cells`, `certificate`, `steps`, `obligations` or
`usage`. Proof output includes individual [certificates](CERTIFICATES.md)
for checked comparisons. A graph is checked again by submitting the
complete graph. A certificate for the endpoint alone does not establish
the intermediate reasoning.

## Context and resource ownership

Calls without handles are independent. `session` accepts `action`.
Use `open` and retain the returned `session` handle. `assume` adds
premises to that context. Assumptions on a mathematical call apply only
to that call. `snapshot` returns an immutable `snapshot` handle. `fork`
copies either kind of handle. `restore` takes a target session and a
snapshot of the same family. `inspect` and `close` take one handle.
Restarting the process discards all contexts.

Each invocation can lower `timeout_ms` and `operations`. A session, its
snapshots and its forks share a work budget. The stdio reader limits
frames to 1 MiB and string IDs to 256 UTF-8 bytes. At most 65,536 opening
brackets, opening braces, commas and colons outside strings are allowed
per frame. The queue holds at most 16 raw frames. Responses are limited
to 4 MiB including the text copy. Select a smaller detail level for large
derivations.

A single worker processes requests in order. The reader accepts cancellation
during computation, including when the queue is full. A pending session
change commits only after successful bounded encoding and an atomic check
for cancellation. A cancelled or failed computation still consumes its call
and actual work. Cancelling a queued request before execution costs no work.


## Reviewing mistakes

For `verify_step` and `verify_chain`, `review` accepts `validate` (default),
`diagnose` and `repair`. The top-level verdict always concerns the original
submission. Diagnosis reports an issue, the failing node when applicable,
and a witness when available. Repair returns a separate proposal only on
failure. A proposal with `status` equal to `certified` includes its own
`verification`. A missing verified correction is `no_verified_repair`.

```json
{
  "name": "verify_step",
  "arguments": {
    "left": "x\\cdot(x-1)=0", "right": "x=1",
    "goal": "solutions", "review": "repair"
  }
}
```

Here the original still fails at zero. A corrected right side restores
the missing solution with a disjunction. For a guarded scalar replacement
use the returned `value` and `guards` together. For a corrected chain pass
`repair.chain` to `verify_chain` in the same context. See the [native
review contract](RUST_API.md#diagnose-a-submission-and-request-a-correction)
for the scope of each edit.
