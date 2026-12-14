//! Generative anti-black-box sweep across every active `seedgen` family (`T0..T8`).
//!
//! Replaces multi-megabyte static fixture dumps with deterministic in-memory checks
//! verifying that `eval_granularity::violations` finds zero collapsed calculation chains.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{MethodId, Opts, SymbolId};
use math_core::{parse_protocol, solve, to_expr_for_solve};
use seedgen::eval_granularity::violations;
use seedgen::export::{ExportCase, export_stratified_corpus};

fn build_opts(case: &ExportCase) -> Opts {
    let mut opts = Opts::new();
    if let Some(var) = &case.target_var {
        opts = opts.with_target_var(SymbolId::new(var));
    }
    if let Some(vars) = &case.system_vars {
        opts = opts.with_system_vars(vars.iter().map(SymbolId::new).collect());
    }
    if case.area_mode {
        opts = opts.with_area_mode(true);
    }
    if let Some(order) = case.deriv_order {
        opts = opts.with_deriv_order(order);
    }
    if case.allow_complex {
        opts = opts.with_allow_complex(true);
    }
    if let Some(mode) = case.analysis_mode {
        opts = opts.with_analysis_mode(mode);
    }
    if let Some(method) = case.forced_method.and_then(MethodId::from_str_name) {
        opts = opts.with_method(method);
    }
    opts
}

#[test]
fn seedgen_sweep_has_zero_collapsed_calculation_chains() {
    let corpus = export_stratified_corpus(4, None, None, None);
    assert!(
        corpus.cases.len() >= 300,
        "expected >= 300 stratified cases, got {}",
        corpus.cases.len()
    );
    let mut checked = 0usize;
    let mut failures = Vec::new();
    for case in &corpus.cases {
        let Ok(node) = parse_protocol(&case.input) else {
            continue;
        };
        let Ok(problem) = to_expr_for_solve(&node) else {
            continue;
        };
        let Ok(solution) = solve(&problem, &build_opts(case)) else {
            continue;
        };
        checked += 1;
        for issue in violations(&solution.steps) {
            failures.push(format!("{} (primary): {issue}", case.id));
        }
        for alt in &solution.alternatives {
            for issue in violations(&alt.steps) {
                failures.push(format!(
                    "{} (alt {}): {issue}",
                    case.id,
                    alt.method.as_str()
                ));
            }
        }
    }
    assert!(
        checked >= 300,
        "expected >= 300 solved cases in sweep, got {checked}"
    );
    assert!(
        failures.is_empty(),
        "anti-black-box sweep found {} collapsed chains:\n{}",
        failures.len(),
        failures
            .iter()
            .take(20)
            .cloned()
            .collect::<Vec<_>>()
            .join("\n")
    );
}
