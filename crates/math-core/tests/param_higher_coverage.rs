//! Regression and soundness tests for parametric higher-degree equations (`deg 3..=6`).
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, BaseSet, Confidence, Expr, Opts, SymbolId, to_expr};
use math_core::engine::solve;
use math_core::parser::parse_protocol;
use math_core::verify;

fn parse_p(proto: &str) -> Expr {
    let node =
        parse_protocol(proto).unwrap_or_else(|e| panic!("parse failed for `{proto}`: {e:?}"));
    to_expr(&node).unwrap_or_else(|e| panic!("convert failed for `{proto}`: {e:?}"))
}

fn assert_all_verified(cases: &[(&str, &str)]) {
    let mut failures = Vec::new();
    for &(proto, target) in cases {
        let expr = parse_p(proto);
        match solve(&expr, &Opts::new().with_target_var(SymbolId::new(target))) {
            Ok(sol) => {
                let rep = verify(&sol);
                if !rep.passed() || sol.confidence != Confidence::Proved {
                    failures.push(format!("{proto}: verify={rep:?} conf={:?}", sol.confidence));
                }
            }
            Err(e) => failures.push(format!("{proto}: solve_err={e:?}")),
        }
    }
    assert!(
        failures.is_empty(),
        "failures ({}):\n{}",
        failures.len(),
        failures.join("\n")
    );
}

#[test]
fn biquadratic_and_bicubic_parametric_equations() {
    let cases = [
        ("{x^4 - (a^2 + 3)*x^2 + 3*a^2 = 0}", "x"),
        ("{x^4 - (a^3 + 2)*x^2 + 2*a^3 = 0}", "x"),
        ("{x^6 + (a^3 - 8)*x^3 - 8*a^3 = 0}", "x"),
        ("{x^6 + (8*a^3 + 27)*x^3 + 216*a^3 = 0}", "x"),
        ("{x^4 - (3*a - 1)*x^2 + 2*a^2 - a = 0}", "x"),
    ];
    assert_all_verified(&cases);
}

#[test]
fn shifted_biquadratic_parametric_equations() {
    let cases = [
        ("{(x^2 - 2*x)^2 - (a + 2)*(x^2 - 2*x) + 3*a - 3 = 0}", "x"),
        ("{(x + 2)^2*(x^2 + 4*x + 5) = a*(a - 1)}", "x"),
    ];
    assert_all_verified(&cases);
}

#[test]
fn factored_cubic_parametric_equations() {
    let cases = [
        (
            "{x^3 - (a + b + c)*x^2 + (a*b + a*c + b*c)*x - a*b*c = 0}",
            "x",
        ),
        ("{x^3 - (2*a + 1)*x^2 + (a^2 + a)*x - (a^2 - a) = 0}", "x"),
        (
            "{u^3 - (2*a + 1)*u^2 + (a^2 + 2*a - b^2)*u + (b^2 - a^2) = 0}",
            "u",
        ),
        ("{x^3 - (p^2 - p + 7)*x - 3*(p^2 - p - 2) = 0}", "x"),
        (
            "{x^3 - (2*a + 1)*x^2 + (a^2 + 2*a - m)*x - (a^2 - m) = 0}",
            "x",
        ),
        ("{x^3 - 2*x^2 - (a^2 - a - 1)*x + (a^2 - a) = 0}", "x"),
        ("{x^3 - (3*a - 1)*x^2 + (2*a^2 - 3*a)*x + 2*a^2 = 0}", "x"),
        (
            "{z^3 - (2*p + 1)*z^2 + (p^2 + 2*p - q)*z - (p^2 - q) = 0}",
            "z",
        ),
        (
            "{2*a*x^3 - (2*a^2 + a + 2)*x^2 + (a^2 + 2*a + 1)*x - a = 0}",
            "x",
        ),
    ];
    assert_all_verified(&cases);
}

#[test]
fn rejects_tampered_higher_degree_parametric_answers() {
    // 1. Dropping one root from a factorable cubic must fail independent verification.
    let cubic = parse_p("{x^3 - 2*x^2 - (a^2 - a - 1)*x + (a^2 - a) = 0}");
    let mut solved = solve(&cubic, &Opts::new().with_target_var(SymbolId::new("x"))).unwrap();
    assert!(verify(&solved).passed());
    if let Answer::Conditional { ref mut branches } = solved.answer {
        for branch in branches {
            if let Answer::RootSet { ref mut roots, .. } = *branch.answer
                && roots.len() >= 2
            {
                roots.pop();
                break;
            }
        }
    }
    assert!(
        !verify(&solved).passed(),
        "dropping a root from a parametric cubic must be rejected by verify"
    );

    // 2. Forging NoSolution on a solvable branch of a parametric quartic must fail.
    let quartic = parse_p("{x^4 - (3*a - 1)*x^2 + 2*a^2 - a = 0}");
    let mut forged = solve(&quartic, &Opts::new().with_target_var(SymbolId::new("x"))).unwrap();
    assert!(verify(&forged).passed());
    if let Answer::Conditional { ref mut branches } = forged.answer {
        for branch in branches {
            if matches!(*branch.answer, Answer::RootSet { .. }) {
                *branch.answer = Answer::NoSolution {
                    base_set: BaseSet::Real,
                };
                break;
            }
        }
    }
    assert!(
        !verify(&forged).passed(),
        "forging NoSolution on a solvable parametric quartic branch must be rejected"
    );

    // 3. Duplicating an existing root entry without merging multiplicity must fail.
    let biquad = parse_p("{x^4 - (a^2 + 3)*x^2 + 3*a^2 = 0}");
    let mut dup = solve(&biquad, &Opts::new().with_target_var(SymbolId::new("x"))).unwrap();
    assert!(verify(&dup).passed());
    if let Answer::Conditional { ref mut branches } = dup.answer {
        for branch in branches {
            if let Answer::RootSet { ref mut roots, .. } = *branch.answer
                && let Some(first) = roots.first().cloned()
            {
                roots.push(first);
                break;
            }
        }
    }
    assert!(
        !verify(&dup).passed(),
        "duplicate root entry in a parametric quartic must be rejected"
    );
}
