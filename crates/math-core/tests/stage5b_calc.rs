//! Stage 5B regression suite: series convergence extensions (`lower=0` factorial ratio,
//! alternating nth-term divergence, shifted exponential tail `1/(2^n-3)`, `n^n*e^(-n^2)`,
//! `n^3/(ln k)^n`), infinity limits (`n^10/2^n`, `tanh(n)`), and Leibniz removable `sin(t)/t`.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Confidence, ConvergenceVerdict, Expr, Opts, Solution};
use math_core::{parse_protocol, solve, to_expr_for_solve, verify};

fn solve_proto(proto: &str) -> Solution {
    let node = parse_protocol(proto).unwrap_or_else(|e| panic!("parse failed on {proto}: {e:?}"));
    let expr = to_expr_for_solve(&node).unwrap_or_else(|e| panic!("ast failed on {proto}: {e:?}"));
    let sol =
        solve(&expr, &Opts::new()).unwrap_or_else(|e| panic!("solve failed on {proto}: {e:?}"));
    let report = verify(&sol);
    assert!(report.passed(), "verify failed on {proto}: {report:?}");
    assert_eq!(sol.confidence, Confidence::Proved);
    sol
}

#[test]
fn stage5b_series_convergence_extensions() {
    // sch_37_35: sum_{n=1}^inf 1/(2^n - 3) -> converges
    let s1 = solve_proto("{sigma_def({n},{1},{\\infty},{frac({1},{2^n-3})})}");
    assert!(matches!(
        s1.answer,
        Answer::Series(ref sc) if sc.verdict == ConvergenceVerdict::ConvergesAbsolutely
    ));
    // sch_37_56: sum_{n=0}^inf (-1)^n (n+1)/(2n+1) -> diverges
    let s2 = solve_proto("{sigma_def({n},{0},{\\infty},{(-1)^n frac({n+1},{2n+1})})}");
    assert!(matches!(
        s2.answer,
        Answer::Series(ref sc) if sc.verdict == ConvergenceVerdict::Diverges
    ));
    // sch_37_71: sum_{n=0}^inf n! / (2n)! -> converges
    let s3 =
        solve_proto("{sigma_def({n},{0},{\\infty},{frac({factorial({n})},{factorial({(2n)})})})}");
    assert!(matches!(
        s3.answer,
        Answer::Series(ref sc) if sc.verdict == ConvergenceVerdict::ConvergesAbsolutely
    ));
    // sch_37_73: sum_{n=1}^inf n^n * e^(-n^2) -> converges
    let s4 = solve_proto("{sigma_def({n},{1},{\\infty},{n^n \\e^(-n^2)})}");
    assert!(matches!(
        s4.answer,
        Answer::Series(ref sc) if sc.verdict == ConvergenceVerdict::ConvergesAbsolutely
    ));
}

#[test]
fn stage5b_series_log_base_and_forged_rejection() {
    // sch_37_79: sum_{n=1}^inf n^3 / (ln 2)^n -> diverges (1/ln 2 > 1)
    let s1 = solve_proto("{sigma_def({n},{1},{\\infty},{frac({n^3},{(ln({2}))^n})})}");
    assert!(matches!(
        s1.answer,
        Answer::Series(ref sc) if sc.verdict == ConvergenceVerdict::Diverges
    ));
    // sch_37_80: sum_{n=1}^inf n^3 / (ln 3)^n -> converges (1/ln 3 < 1)
    let s2 = solve_proto("{sigma_def({n},{1},{\\infty},{frac({n^3},{(ln({3}))^n})})}");
    assert!(matches!(
        s2.answer,
        Answer::Series(ref sc) if sc.verdict == ConvergenceVerdict::ConvergesAbsolutely
    ));
    // Flipping verdict on sch_37_79 must fail verification.
    let mut forged = s1.clone();
    if let Answer::Series(ref mut sc) = forged.answer {
        sc.verdict = ConvergenceVerdict::ConvergesAbsolutely;
    }
    assert!(!verify(&forged).passed());
}

#[test]
fn stage5b_limits_and_leibniz_sinc() {
    // sch_36_35: lim_{n->+inf} n^10 / 2^n = 0
    let l1 = solve_proto("{lim({n},{\\infty},{frac({n^10},{2^n})})}");
    assert_eq!(l1.answer, Answer::Expr(Expr::int(0)));
    // sch_36_43: lim_{n->+inf} tanh(n) = 1
    let l2 = solve_proto("{lim({n},{\\infty},{tanh({n})})}");
    assert_eq!(l2.answer, Answer::Expr(Expr::int(1)));
    // dem_6_374: d/dx integral_0^x sin(t)/t dt = sin(x)/x
    let d1 =
        solve_proto("{derivation_diff({x},{integral_def({0},{x},{frac({sin({t})},{t})},{t})})}");
    assert!(matches!(d1.answer, Answer::Expr(_)));
    // Forging wrong limit for tanh(n) must fail verification.
    let mut forged = l2.clone();
    forged.answer = Answer::Expr(Expr::int(0));
    assert!(!verify(&forged).passed());
}
