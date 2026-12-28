SHELL := /usr/bin/bash

V5_CRATES := math-tutor math-mcp rustmath math-algebra math-parse math-kernel math-cert
LEGACY_CRATES := math-cert-legacy math-core math-steps math-ffi seedgen
V5_ARGS := $(addprefix -p ,$(V5_CRATES))
LEGACY_ARGS := $(addprefix -p ,$(LEGACY_CRATES))

.NOTPARALLEL: ci ci-v5 ci-legacy
.PHONY: ci-v5 ci-legacy layers replay-isolation
.DEFAULT_GOAL := help
.PHONY: help fmt lint modularity ui-check test matrix-check oracle gap-finder bench deny ci kani seedgen seedgen-audit clean

help:
	@echo "make replay-isolation - build and test just the checker in a fresh offline workspace"
	@echo "make ci-v5      - check the library, independent replay and protocol layers"
	@echo "make ci-legacy  - check the application and existing solver during transfer"
	@echo "make layers     - check dependencies, replay footprint and source structure"
	@echo "make fmt        - check Rust formatting"
	@echo "make lint       - run cargo clippy with -D warnings"
	@echo "make modularity - check module cohesion and crate boundaries"
	@echo "make ui-check   - check UI tokens and paired light/dark screenshots"
	@echo "make test       - run workspace Rust tests (excluding Python math-oracle)"
	@echo "make matrix-check - verify the generated topic coverage document"
	@echo "make oracle     - run offline SymPy 1.14.0 differential tests (dev-only)"
	@echo "make gap-finder - run tiered differential SymPy gap explorer (pass ARGS=\"...\")"
	@echo "make bench      - execute latency benchmarks and peak RSS check"
	@echo "make deny       - check dependency licenses against deny.toml"
	@echo "make ci         - run full per-task local CI suite (fmt, lint, modularity, UI, test, matrix)"
	@echo "make kani       - run Kani bounded model checking on the math-core TCB"
	@echo "make seedgen       - run seedgen difficulty-ladder inspector (pass ARGS=\"...\")"
	@echo "make seedgen-audit - run release-mode seedgen coverage and 5k sweep audit"
	@echo "make clean      - remove build artifacts"

fmt:
	@if [ -f Cargo.toml ]; then \
		cargo fmt --all -- --check; \
	else \
		echo "[skip] Cargo.toml not yet initialized"; \
	fi

lint:
	@if [ -f Cargo.toml ]; then \
		cargo clippy --locked --workspace --features math-mcp/streamable-http --all-targets -- -D warnings; \
	else \
		echo "[skip] Cargo.toml not yet initialized"; \
	fi

layers:
	python3 tools/ci/test_layers.py
	python3 tools/ci/check_layers.py

replay-isolation: layers
	python3 tools/ci/check_replay_isolation.py

ci-v5: layers
	cargo fmt $(V5_ARGS) -- --check
	cargo clippy --locked $(V5_ARGS) --features math-mcp/streamable-http --all-targets -- -D warnings
	cargo test --locked $(V5_ARGS) --features math-mcp/streamable-http --no-fail-fast

ci-legacy: modularity ui-check matrix-check
	cargo fmt $(LEGACY_ARGS) -- --check
	cargo clippy --locked $(LEGACY_ARGS) --all-targets -- -D warnings
	cargo test --locked $(LEGACY_ARGS) --no-fail-fast

modularity:
	./tools/ci/check_modularity.sh

test:
	@if [ -f Cargo.toml ]; then \
		cargo test --locked --workspace --exclude math-oracle --features math-mcp/streamable-http --no-fail-fast; \
	else \
		echo "[skip] Cargo.toml not yet initialized"; \
	fi

matrix-check:
	@cargo run --locked -q -p seedgen -- --matrix --stage v2.0.0 --check-docs

oracle:
	@if [ -d crates/math-oracle ]; then \
		cargo test -p math-oracle -- --nocapture; \
	else \
		echo "[skip] crates/math-oracle not yet initialized"; \
	fi

gap-finder:
	@cargo run -q -p math-oracle --bin gap_finder -- $(ARGS)

bench:
	@if [ -d crates/math-core/benches ]; then \
		cargo bench -p math-core -- --quick; \
		cargo build --release -p math-core; \
		BIN="$${CARGO_TARGET_DIR:-target}/release/math-core"; \
		if command -v /usr/bin/time >/dev/null 2>&1; then \
			/usr/bin/time -v "$$BIN" solve '{x^2-5x+6=0}' --steps --json >/dev/null; \
		fi; \
	else \
		echo "[skip] math-core benchmarks not yet initialized"; \
	fi

deny:
	@if [ -f deny.toml ] && cargo deny --version >/dev/null 2>&1; then \
		cargo deny check; \
	else \
		echo "[skip] deny.toml or cargo-deny not yet available"; \
	fi

ui-check:
	cd app && ./gradlew :shared:checkUiTokens :shared:checkUiGoldens

ci: fmt lint modularity ui-check test matrix-check
	@echo "Local CI passed."

kani:
	@if cargo kani --version >/dev/null 2>&1; then \
		for target in \
			ord_int_leaves_satisfy_total_order_axioms \
			ord_rel_depth2_composites_satisfy_total_order_axioms \
			ord_limit_composites_satisfy_total_order_axioms \
			ord_rank_maps_all_nineteen_variants_injectively \
			ord_cross_rank_is_strictly_antisymmetric_and_transitive \
			parser_proofs domain_proofs verify_proofs compositional_m3_proofs v3_tcb_proofs; do \
			CARGO_INCREMENTAL=0 cargo kani -p math-core --lib --harness "$$target" || exit 1; \
		done; \
	else \
		echo "Error: cargo-kani is not installed (run: cargo install --locked kani-verifier && cargo kani setup)" >&2; \
		exit 1; \
	fi

seedgen:
	@cargo run -q -p seedgen -- $(ARGS)

seedgen-audit:
	@cargo run --release -p seedgen -- --coverage --samples 20 --diversity 50
	@cargo run --release -p seedgen -- --sweep 5000 --summary --only-interesting
	@cargo test --release -p seedgen --test seedgen_mutation_gate -- --nocapture
	@cargo test --release -p seedgen --test seedgen_smoke t7_m4_ladder_topic_and_digest_invariants -- --nocapture

clean:
	@if [ -f Cargo.toml ]; then cargo clean; fi
