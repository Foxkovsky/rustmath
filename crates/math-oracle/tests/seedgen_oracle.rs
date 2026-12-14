//! Offline SymPy 1.14.0 differential check for the stratified in-memory `seedgen` corpus.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod common;

use math_oracle::run_cases;

#[test]
fn seedgen_stratified_corpus_agrees_with_sympy() {
    let cases = common::seedgen_smoke();
    let summary = run_cases(&cases).expect("seedgen stratified oracle run should succeed");
    assert!(
        summary.total >= 150,
        "expected >= 150 stratified cases, got {}",
        summary.total
    );
    assert_eq!(summary.sympy_version, "1.14.0");
    for disagreement in &summary.disagreements {
        eprintln!("disagreement {}: {}", disagreement.id, disagreement.detail);
    }
    println!(
        "seedgen oracle: {}/{} cases agree with SymPy {}",
        summary.agreed, summary.total, summary.sympy_version
    );
    assert!(
        summary.agreed * 100 >= summary.total * 98,
        "{} of {} cases agreed, expected >= 98%",
        summary.agreed,
        summary.total
    );
    assert!(
        summary.disagreements.is_empty(),
        "expected zero unexplained disagreements, got {:?}",
        summary.disagreements
    );
}
