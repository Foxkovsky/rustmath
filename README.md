# RustMath

RustMath is an offline symbolic mathematics project. The v5 work brings
together a native Rust library, a Model Context Protocol server for checking
mathematical reasoning, and a step-by-step tutor for Android and Desktop.

The first milestone is checking a proposed solution. For instance, dividing
`x² = x` by `x` leaves `x = 1` and loses the solution `x = 0`. A useful answer
identifies the lost root, explains the missing condition and provides evidence
that can be checked independently.

## Development status

The workspace is in transition. The existing application still uses the
earlier solver. The new products use LaTeX as their only mathematical input.
See the [capability ledger](docs/known-gaps.md) for what has moved and the
[roadmap](ROADMAP.md) for release criteria. Internal development executables
and the application bridge carry no public API guarantee.

- [Local reasoning server](docs/PROTOCOL.md)
- [Native Rust API](docs/RUST_API.md)
- [LaTeX syntax and interpretation](docs/LATEX.md)
- [Engineering principles](PHILOSOPHY.md)
- [Architecture and crate boundaries](docs/ARCHITECTURE.md)
- [Certificate semantics and trust boundary](docs/CERTIFICATES.md)
- [Migration measurements](docs/MEASUREMENTS.md)
- [Exact algebra](docs/ALGEBRA.md)
- [Release history](CHANGELOG.md)
- [Previous release checks](docs/ROADMAP-v4.md)

## Local development

Use `make help` to list checks. `make ci-v5` checks the new layers.
`make ci-legacy` checks the existing solver and application during transfer.
`make ci` runs the combined local quality gates.
`make oracle` exercises the separate offline differential harness.
`make ui-check` checks interface conventions and paired gallery images.
See [license decisions](docs/LICENSE-DECISION.md) for dependency policy.

## Tutor languages

The existing application has offline content in English, Russian, Spanish,
French, German, Arabic, Simplified Chinese and Brazilian Portuguese. Arabic
uses right-to-left navigation while mathematical expressions remain
left-to-right. The [scenario archive](docs/ROADMAP-v4.md#replaying-the-archived-banks)
describes the multilingual checks.

## License

[GNU General Public License v3.0 only](LICENSE).
