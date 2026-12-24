//! Clean-room positive and adversarial negative regression tests for v4.3.0
//! school & competition algebra slices:
//! 1. Variable-base log/exp NoSolution verification fix
//! 2. Natural-log sums (with constant-domain hardening), two-sqrt vs constant,
//!    and quadratic/double-angle trig inequalities (term-order independent)
//! 3. Nested radical equations, recursive denesting, and fractional-exponent cube-root sums
//! 4. Parametric quadratic inequalities with parameter leading coefficient
//! 5. 3x3 pairwise-product and Vieta elementary-symmetric nonlinear systems (with completeness)
//! 6. Degree-4/6 palindromic and skew-palindromic reciprocal equations
//! 7. Competition elementary number theory: fast modular exponentiation & arithmetic

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::{
    Answer, BaseSet, Expr, MethodId, Opts, Solution, SymbolId, parse_protocol, solve_with_report,
    to_expr_for_solve, verify,
};

fn parse(proto: &str) -> Expr {
    let node = parse_protocol(proto).expect("valid protocol");
    to_expr_for_solve(&node).expect("valid expr")
}

fn solve_ok(proto: &str, opts: &Opts) -> Solution {
    let expr = parse(proto);
    let (solution, report) =
        solve_with_report(&expr, opts).unwrap_or_else(|e| panic!("failed to solve {proto}: {e:?}"));
    assert!(
        report.passed(),
        "verification failed for {proto}: {:?}",
        report.step_reports
    );
    solution
}

fn solve_var(proto: &str, var: &str) -> Solution {
    let opts = Opts::new().with_target_var(SymbolId::new(var));
    solve_ok(proto, &opts)
}

fn solve_vars(proto: &str, vars: &[&str]) -> Solution {
    let opts = Opts::new().with_system_vars(vars.iter().map(|v| SymbolId::new(*v)).collect());
    solve_ok(proto, &opts)
}

#[test]
fn varbase_no_solution_verified_and_false_empty_rejected() {
    let opts = Opts::new();
    for proto in ["{log({x}, {x + 2}) > 2}", "{log({x - 1}, {x + 5}) >= 1}"] {
        let sol = solve_ok(proto, &opts);
        assert!(matches!(
            sol.answer,
            Answer::NoSolution {
                base_set: BaseSet::Real
            }
        ));
    }
    // Adversarial: satisfiable log_{x}(x + 2) > 2 has solution (1, 2); forging NoSolution must fail.
    let mut forged = solve_ok("{log({x + 2}, {x}) > 2}", &opts);
    assert!(matches!(forged.answer, Answer::IntervalSet { .. }));
    forged.answer = Answer::NoSolution {
        base_set: BaseSet::Real,
    };
    let report = verify(&forged);
    assert!(
        !report.passed(),
        "forged NoSolution on satisfiable varbase inequality must be rejected"
    );
}

#[test]
fn competition_inequalities_ln_two_sqrt_and_quad_trig() {
    let opts = Opts::new();
    // Natural-log sums
    let ln_sol = solve_ok("{ln({x - 1}) + ln({x - 3}) <= ln({3})}", &opts);
    assert!(
        matches!(ln_sol.answer, Answer::IntervalSet { ref intervals, .. } if intervals.len() == 1)
    );
    let ln2 = solve_ok("{2*ln({x}) - ln({x + 2}) > 0}", &opts);
    assert!(
        matches!(ln2.answer, Answer::IntervalSet { ref intervals, .. } if intervals.len() == 1)
    );

    // Two-sqrt vs constant (positive, negative, sum, difference)
    for proto in [
        "{root2({x + 6}) - root2({x + 1}) > 1}",
        "{root2({x + 3}) + root2({x - 1}) > 4}",
        "{root2({x + 1}) - root2({x + 6}) < -1}",
        "{root2({2*x + 1}) + root2({x}) <= 3}",
    ] {
        let sol = solve_ok(proto, &opts);
        assert!(matches!(sol.answer, Answer::IntervalSet { .. }));
    }

    // Adversarial: constant non-positive log argument must fail closed.
    for bad_proto in ["{ln({x - 1}) + ln({-3}) <= 0}", "{ln({x}) + ln({0}) > 0}"] {
        let expr = parse(bad_proto);
        assert!(
            solve_with_report(&expr, &opts).is_err(),
            "undefined constant log {bad_proto} must fail closed"
        );
    }

    // Adversarial: mutating a verified ln-sum interval endpoint must fail verification.
    let mut forged = solve_ok("{ln({x - 1}) + ln({x - 3}) <= ln({3})}", &opts);
    forged.answer = Answer::NoSolution {
        base_set: BaseSet::Real,
    };
    assert!(!verify(&forged).passed());
}

#[test]
fn quad_and_double_angle_trig_inequalities_and_empty_checks() {
    let opts = Opts::new();
    let trig_punctured = solve_ok("{cos({2*x}) + sin({x}) > 0}", &opts);
    assert!(matches!(
        trig_punctured.answer,
        Answer::PeriodicIntervalSet { ref intervals, .. } if intervals.len() == 2
    ));
    for (proto, expected_len) in [
        ("{2*sin({x})^2 - sin({x}) - 1 <= 0}", 1),
        ("{sin({x}) + 2*sin({x})^2 - 1 <= 0}", 1),
        ("{2*sin({x})^2 - 3*sin({x}) + 1 <= 0}", 1),
        ("{2*cos({x})^2 - cos({x}) - 1 > 0}", 1),
        ("{cos({x}) + 2*cos({x})^2 - 1 > 0}", 1),
        ("{tan({x})^2 - 1 <= 0}", 1),
        ("{tan({x})^2 - 1 > 0}", 2),
    ] {
        let sol = solve_ok(proto, &opts);
        assert!(matches!(
            sol.answer,
            Answer::PeriodicIntervalSet { ref intervals, .. } if intervals.len() == expected_len
        ));
    }
    let impossible_trig = solve_ok("{sin({x})^2 - 4*sin({x}) + 4 <= 0}", &opts);
    assert!(matches!(
        impossible_trig.answer,
        Answer::NoSolution {
            base_set: BaseSet::Real
        }
    ));
    let mut forged_trig_empty = solve_ok("{2*sin({x})^2 - 3*sin({x}) + 1 <= 0}", &opts);
    forged_trig_empty.answer = Answer::NoSolution {
        base_set: BaseSet::Real,
    };
    assert!(!verify(&forged_trig_empty).passed());
}

#[test]
fn nested_radicals_denesting_and_fractional_cbrt() {
    let opts = Opts::new();
    // Compound nested-radical denesting
    let prod = solve_ok(
        "{root2({7 + 4*root2({3})}) * root2({7 - 4*root2({3})})}",
        &opts,
    );
    assert_eq!(prod.answer, Answer::Expr(Expr::int(1)));
    let sum = solve_ok(
        "{root2({3 + 2*root2({2})}) + root2({3 - 2*root2({2})})}",
        &opts,
    );
    assert!(matches!(sum.answer, Answer::Expr(_)));

    // Direct nested radical equations
    for (proto, expected_count) in [
        ("{root2({x + root2({x + 2})}) = 2}", 1),
        ("{root2({2*x + 2*root2({x^2 - 1})}) = 4}", 1),
        ("{root2({x + 5 + 4*root2({x + 1})}) = 3}", 1),
        (
            "{root2({x + 2*root2({x - 1})}) + root2({x - 2*root2({x - 1})}) = 4}",
            1,
        ),
        (
            "{root2({x + 3 - 4*root2({x - 1})}) + root2({x + 8 - 6*root2({x - 1})}) = 3}",
            2,
        ),
    ] {
        let sol = solve_ok(proto, &opts);
        assert!(matches!(
            sol.answer,
            Answer::RootSet { ref roots, .. } if roots.len() == expected_count
        ));
    }

    // Fail-closed: interval identity x in [1, 2] must NOT emit an incomplete finite root set.
    let expr = parse("{root2({x + 2*root2({x - 1})}) + root2({x - 2*root2({x - 1})}) = 2}");
    assert!(solve_with_report(&expr, &opts).is_err());

    // Fractional-exponent cube-root sums
    for proto in [
        "{(x + 1)^(1/3) + (x - 1)^(1/3) = (5*x)^(1/3)}",
        "{(2 - x)^(1/3) + (x - 1)^(1/3) = 1}",
        "{(x + 2)^(1/3) + (x - 6)^(1/3) = 2}",
    ] {
        let sol = solve_ok(proto, &opts);
        assert!(matches!(sol.answer, Answer::RootSet { ref roots, .. } if !roots.is_empty()));
    }

    // Adversarial: keeping extraneous root x = 7 for sqrt(x + sqrt(x + 2)) = 2 must fail verification.
    let mut forged = solve_ok("{root2({x + root2({x + 2})}) = 2}", &opts);
    if let Answer::RootSet { ref mut roots, .. } = forged.answer {
        let mut extraneous = roots[0].clone();
        extraneous.expr = Expr::int(7);
        roots.push(extraneous);
    }
    assert!(
        !verify(&forged).passed(),
        "extraneous root x = 7 must be rejected by independent verifier"
    );
}

#[test]
fn parametric_lead_quadratic_inequalities_and_branch_soundness() {
    for (proto, expected_branches) in [
        ("{a*x^2 - (a + 1)*x + 1 <= 0}", 5),
        ("{a*x^2 - (a + 1)*x + 1 > 0}", 5),
        ("{(a - 1)*x^2 - (2*a - 1)*x + a >= 0}", 3),
        ("{a*x^2 - 2*a*x + a <= 0}", 3),
        ("{a*x^2 - a < 0}", 3),
        ("{(a + 1)*x^2 - (a + 2)*x + 1 < 0}", 5),
    ] {
        let sol = solve_var(proto, "x");
        assert!(matches!(
            sol.answer,
            Answer::Conditional { ref branches } if branches.len() == expected_branches
        ));
    }

    // Adversarial: dropping any branch (including degenerate a = 0) breaks the partition.
    let mut forged = solve_var("{a*x^2 - (a + 1)*x + 1 <= 0}", "x");
    if let Answer::Conditional { ref mut branches } = forged.answer {
        branches.pop();
    }
    assert!(
        !verify(&forged).passed(),
        "incomplete parametric partition must fail verification"
    );
}

#[test]
fn nonlinear_3x3_pairwise_and_vieta_systems() {
    for (proto, expected_tuples) in [
        ("system({x*y = 6}, {y*z = 12}, {z*x = 8})", 2),
        ("system({x*y = 2}, {y*z = 4}, {z*x = 6})", 2),
        (
            "system({x + y + z = 6}, {x*y + y*z + z*x = 11}, {x*y*z = 6})",
            6,
        ),
        (
            "system({x + y + z = 4}, {x*y + y*z + z*x = 5}, {x*y*z = 2})",
            3,
        ),
        (
            "system({x + y + z = 3}, {x*y + y*z + z*x = 3}, {x*y*z = 1})",
            1,
        ),
    ] {
        let sol = solve_vars(proto, &["x", "y", "z"]);
        assert!(matches!(
            sol.answer,
            Answer::SolutionTuples { ref tuples, .. } if tuples.len() == expected_tuples
        ));
    }

    // 3x3 provably empty systems
    for proto in [
        "system({x*y = -6}, {y*z = 12}, {z*x = 8})",
        "system({x + y + z = 1}, {x*y + y*z + z*x = 1}, {x*y*z = 1})",
    ] {
        let sol = solve_vars(proto, &["x", "y", "z"]);
        assert!(matches!(
            sol.answer,
            Answer::NoSolution {
                base_set: BaseSet::Real
            }
        ));
    }

    // Adversarial: forging NoSolution on satisfiable 3x3 system must fail verification.
    let mut forged = solve_vars("system({x*y = 6}, {y*z = 12}, {z*x = 8})", &["x", "y", "z"]);
    forged.answer = Answer::NoSolution {
        base_set: BaseSet::Real,
    };
    assert!(!verify(&forged).passed());

    // Adversarial: dropping one tuple from 3x3 pairwise-product or Vieta must fail Completeness.
    for proto in [
        "system({x*y = 6}, {y*z = 12}, {z*x = 8})",
        "system({x + y + z = 6}, {x*y + y*z + z*x = 11}, {x*y*z = 6})",
    ] {
        let mut missing = solve_vars(proto, &["x", "y", "z"]);
        if let Answer::SolutionTuples { ref mut tuples, .. } = missing.answer {
            tuples.pop();
        }
        assert!(
            !verify(&missing).passed(),
            "incomplete 3x3 tuple set for {proto} must be rejected by independent verifier"
        );
    }
}

#[test]
fn reciprocal_high_degree_equations_and_modular_exponentiation() {
    let opts = Opts::new();
    // Palindromic degree-6: (x^2 - 3x + 1)(x^2 - 4x + 1)(x^2 + 3x + 1) = 0 -> 6 irrational roots
    let pal6 = solve_ok(
        "{x^6 - 4*x^5 - 6*x^4 + 28*x^3 - 6*x^2 - 4*x + 1 = 0}",
        &opts,
    );
    assert!(matches!(
        pal6.answer,
        Answer::RootSet { ref roots, .. } if roots.len() == 6
    ));
    // Skew-palindromic degree-6: (x^2 - 2x - 1)(x^2 - x - 1)(x^2 + 3x - 1) = 0 -> 6 irrational roots
    let skew6 = solve_ok("{x^6 - 10*x^4 + 6*x^3 + 10*x^2 - 1 = 0}", &opts);
    assert!(matches!(
        skew6.answer,
        Answer::RootSet { ref roots, .. } if roots.len() == 6
    ));
    // Fractional-t palindromic quartic factoring & solving:
    // 2x^4 - 5x^3 + 6x^2 - 5x + 2 = 2*(x - 1)^2*(x^2 - x/2 + 1)
    let factor_opts = Opts::new().with_method(MethodId::PolyFactoring);
    let pal4_factor = solve_ok("{2*x^4 - 5*x^3 + 6*x^2 - 5*x + 2}", &factor_opts);
    assert!(matches!(pal4_factor.answer, Answer::Expr(_)));
    let pal4_eq = solve_ok("{2*x^4 - 11*x^3 + 19*x^2 - 11*x + 2 = 0}", &opts);
    assert!(matches!(
        pal4_eq.answer,
        Answer::RootSet { ref roots, .. } if roots.len() == 4
    ));

    // Competition modular exponentiation & modular sums (large exponents beyond direct Int::pow)
    for (proto, expected) in [
        ("{mod({3^2025},{13})}", 1i64),
        ("{mod({2^1000 + 3^1000},{7})}", 6),
        ("{mod({7^100},{100})}", 1),
        ("{mod({(-2)^1001},{5})}", 3),
        ("{mod({7^50},{-3})}", -2),
    ] {
        let sol = solve_ok(proto, &opts);
        assert_eq!(sol.answer, Answer::Expr(Expr::int(expected)), "{proto}");
    }

    // Adversarial: forging remainder on mod(3^2025, 13) must fail verification.
    let mut forged = solve_ok("{mod({3^2025},{13})}", &opts);
    forged.answer = Answer::Expr(Expr::int(2));
    if let Some(last) = forged.steps.last_mut() {
        last.after = Expr::int(2);
    }
    assert!(!verify(&forged).passed());

    // Undefined modular powers must never produce a verified integer remainder.
    for bad in [
        "{mod({0^0},{7})}",
        "{mod({2^(-1)},{7})}",
        "{mod({3^2025},{0})}",
    ] {
        let res = solve_with_report(&parse(bad), &opts);
        assert!(
            !res.is_ok_and(
                |(sol, rep)| matches!(sol.answer, Answer::Expr(Expr::Int(_))) && rep.passed()
            ),
            "{bad}"
        );
    }
}
