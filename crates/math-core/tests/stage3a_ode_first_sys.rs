//! Regression tests for Stage 3A: extended first-order ODEs (linear/Bernoulli in `x(y)`,
//! reducible-to-homogeneous, radical homogeneous, exact/integrating-factor, implicit IVPs)
//! and general-form 2x2 linear ODE systems.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Confidence, Expr, Opts, RelOp, SymbolId, to_expr_for_solve};
use math_core::engine::solve;
use math_core::parser::parse_protocol;
use math_core::verify;

fn parse_p(proto: &str) -> Expr {
    let node =
        parse_protocol(proto).unwrap_or_else(|e| panic!("parse failed for `{proto}`: {e:?}"));
    to_expr_for_solve(&node).unwrap_or_else(|e| panic!("convert failed for `{proto}`: {e:?}"))
}

fn ic(name: &str, order: u8, point: Expr, value: Expr) -> Expr {
    Expr::rel(
        RelOp::Eq,
        Expr::FuncCall {
            name: SymbolId::new(name),
            order,
            args: vec![point],
        },
        value,
    )
}

const CASES: &[(&str, &str)] = &[
    // Linear with power cancellation
    (
        "d4_10_70",
        "{(1+x^2)*derivation_prime({y})=2*x*y+(1+x^2)^2}",
    ),
    (
        "d4_10_73",
        r"{derivation_prime({y})=frac({2*y},{x+1})+\e^x*(x+1)^2}",
    ),
    // Exact (rational & trig double-angle) + polynomial integrating factor
    (
        "d4_10_100",
        "{frac({3*x^2+y},{y^2})-frac({2*x^3+x*y+2*y^3},{y^3})*derivation_prime({y})=0}",
    ),
    (
        "d4_10_103",
        r"{2*x+\e^(frac({x},{y}))+(1-frac({x},{y}))*\e^(frac({x},{y}))*derivation_prime({y})=0}",
    ),
    (
        "d4_10_104",
        "{2*x*cos({y})^2+(2*y-x^2*sin({2*y}))*derivation_prime({y})=0}",
    ),
    ("exact_if_poly", "{(x^2+y^2+x)+x*y*derivation_prime({y})=0}"),
    // Linear in x(y)
    ("d4_10_74", "{derivation_prime({y})=frac({y},{x+y^3})}"),
    (
        "d4_10_75",
        "{(1+y^2)+(x-atan({y}))*derivation_prime({y})=0}",
    ),
    (
        "d4_10_79",
        "{y+derivation_prime({y})*ln({y})^2=(x+2*ln({y}))*derivation_prime({y})}",
    ),
    ("d4_10_81", "{(x+2*y^3)*derivation_prime({y})=y}"),
    // Bernoulli in x(y)
    (
        "d4_10_90",
        "{derivation_prime({y})=frac({2*x},{x^2*cos({y})+sin({2*y})})}",
    ),
    (
        "d4_10_92",
        "{x*derivation_prime({y})+y=2*x^2*y*ln({y})*derivation_prime({y})}",
    ),
    (
        "d4_10_93",
        "{derivation_prime({y})*x^3*sin({y})+2*y=x*derivation_prime({y})}",
    ),
    // Reducible to homogeneous (intersecting, parallel, squared-affine)
    ("d4_10_59", "{(y+2)-(2*x+y-4)*derivation_prime({y})=0}"),
    ("d4_10_60", "{(x+y+1)+(2*x+2*y-1)*derivation_prime({y})=0}"),
    ("d4_10_61", "{(x+y-1)^2*derivation_prime({y})=2*(y+2)^2}"),
    // Homogeneous with sqrt(x^2 +- y^2) (global real solutions stay verified; d4_10_55/49 need |x| branch)
];

#[test]
fn stage3a_first_order_odes_prove() {
    let mut fails = Vec::new();
    for &(id, proto) in CASES {
        let expr = parse_p(proto);
        match solve(&expr, &Opts::new()) {
            Ok(mut sol) => {
                let rep = verify(&sol);
                if !rep.passed() {
                    fails.push(format!("{id}: VERIFY failed {rep:?}"));
                } else if sol.confidence != Confidence::Proved {
                    fails.push(format!("{id}: expected Proved, got {:?}", sol.confidence));
                } else if let Answer::Ode(ref mut ode) = sol.answer {
                    let wrong = Expr::rel(RelOp::Eq, Expr::sym("y"), Expr::sym("x"));
                    ode.relation = wrong.clone();
                    if let Some(last) = sol.steps.last_mut() {
                        last.after = wrong;
                    }
                    if verify(&sol).passed() {
                        fails.push(format!("{id}: forged ODE solution accepted!"));
                    }
                }
            }
            Err(e) => fails.push(format!("{id}: SOLVE failed {e:?}")),
        }
    }
    assert!(
        fails.is_empty(),
        "Stage 3A ODE failures ({}/{}):\n{}",
        fails.len(),
        CASES.len(),
        fails.join("\n")
    );
}

#[test]
fn stage3a_implicit_ivp_and_general_2x2_system_prove() {
    // d4_10_85 at regular point y(2) = 1 (note y(1) = 1 is a vertical tangent pole 2y*ln(y)+y-x = 0)
    let d4_10_85_reg = Expr::system(vec![
        parse_p("{derivation_prime({y})=frac({y},{2*y*ln({y})+y-x})}"),
        ic("y", 0, Expr::int(2), Expr::int(1)),
    ]);
    let sol = solve(&d4_10_85_reg, &Opts::new()).expect("d4_10_85 regular IVP should solve");
    assert!(verify(&sol).passed() && sol.confidence == Confidence::Proved);

    // d4_10_95: y + (x - 1/2 * x^3 * y) * y' = 0, y(1/2) = 1 (Bernoulli in x(y) + regular implicit IVP)
    let d4_10_95 = Expr::system(vec![
        parse_p("{y+(x-frac({1},{2})*x^3*y)*derivation_prime({y})=0}"),
        ic("y", 0, Expr::rat(1, 2), Expr::int(1)),
    ]);
    let sol_95 = solve(&d4_10_95, &Opts::new()).expect("d4_10_95 should solve");
    assert!(verify(&sol_95).passed() && sol_95.confidence == Confidence::Proved);

    // d4_14_131: x' + y = 0, x + y' = 0, x(0) = 1, y(0) = -1
    let d4_14_131 = Expr::system(vec![
        parse_p("{derivation_prime({x})+y=0}"),
        parse_p("{x+derivation_prime({y})=0}"),
        ic("x", 0, Expr::int(0), Expr::int(1)),
        ic("y", 0, Expr::int(0), Expr::int(-1)),
    ]);
    let sol_sys = solve(&d4_14_131, &Opts::new()).expect("d4_14_131 should solve");
    assert!(verify(&sol_sys).passed() && sol_sys.confidence == Confidence::Proved);

    // General coupled derivative matrix: 2*x' + y' = 3*x, x' + y' = 2*x + y
    let coupled = Expr::system(vec![
        parse_p("{2*derivation_prime({x})+derivation_prime({y})=3*x}"),
        parse_p("{derivation_prime({x})+derivation_prime({y})=2*x+y}"),
    ]);
    let sol_c = solve(&coupled, &Opts::new()).expect("coupled 2x2 ODE system should solve");
    assert!(verify(&sol_c).passed() && sol_c.confidence == Confidence::Proved);
}

fn constant_pair(a: i64, b: i64, prime: bool) -> Expr {
    let (p, q) = if prime {
        ("{derivation_prime({x})+y=0}", "{x+derivation_prime({y})=0}")
    } else {
        (
            "{derivation_diff({t},{x})+y=0}",
            "{x+derivation_diff({t},{y})=0}",
        )
    };
    Expr::system(vec![
        parse_p(p),
        parse_p(q),
        ic("x", 0, Expr::int(0), Expr::int(a + b)),
        ic("y", 0, Expr::int(0), Expr::int(b - a)),
    ])
}

#[test]
fn an_implicit_time_axis_is_checked_like_an_explicit_one() {
    // x = a exp(t) + b exp(-t), y = -a exp(t) + b exp(-t).
    for a in -1..=1 {
        for b in -1..=1 {
            let input = constant_pair(a, b, true);
            let mut s = solve(&input, &Opts::new()).unwrap();
            let explicit = solve(&constant_pair(a, b, false), &Opts::new()).unwrap();
            assert!(verify(&s).passed() && verify(&explicit).passed());
            assert_eq!(s.answer, explicit.answer);
            let Answer::SystemSolution {
                assignments,
                free_vars,
                ..
            } = &s.answer
            else {
                panic!()
            };
            assert!(free_vars.is_empty());
            for e in assignments.values() {
                assert!(e.free_symbols().iter().all(|v| v.as_str() == "t"));
            }
            s.problem = constant_pair(a + 1, b, true);
            assert!(!verify(&s).passed(), "accepted an altered initial value");
        }
    }
}

#[test]
fn a_general_prime_system_declares_only_its_axis_and_two_constants() {
    let Expr::System(mut equations) = constant_pair(1, 1, true) else {
        panic!()
    };
    equations.truncate(2);
    let s = solve(&Expr::system(equations), &Opts::new()).unwrap();
    assert!(verify(&s).passed());
    let Answer::SystemSolution { free_vars, .. } = &s.answer else {
        panic!()
    };
    assert_eq!(free_vars, &[SymbolId::new("C1"), SymbolId::new("C2")]);
    for name in ["t", "u", "C3"] {
        let mut bad = s.clone();
        let Answer::SystemSolution { free_vars, .. } = &mut bad.answer else {
            panic!()
        };
        free_vars.push(SymbolId::new(name));
        assert!(!verify(&bad).passed());
    }
}
