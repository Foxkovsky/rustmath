//! Offline SymPy 1.14.0 differential gate for the curated M1 corpus.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod common;

use math_oracle::run_cases;

#[test]
fn m1_corpus_verifies_and_agrees_with_sympy() {
    let cases = common::curated_m1();
    let summary = run_cases(&cases).expect("oracle run should succeed");
    assert!(
        summary.total >= 30,
        "expected at least 30 curated M1 regression cases, got {}",
        summary.total
    );
    assert_eq!(summary.sympy_version, "1.14.0");
    assert!(
        summary.all_agreed(),
        "{} of {} cases disagreed: {:?}",
        summary.disagreements.len(),
        summary.total,
        summary.disagreements
    );
    println!(
        "oracle: {}/{} cases agree with SymPy {}",
        summary.agreed, summary.total, summary.sympy_version
    );
}
