//! Regression and TCB verification tests for extended indefinite, definite, and
//! improper integrals.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Confidence, Expr, Opts, to_expr};
use math_core::engine::solve;
use math_core::parser::parse_protocol;
use math_core::verify;

fn parse_p(proto: &str) -> Expr {
    let node =
        parse_protocol(proto).unwrap_or_else(|e| panic!("parse failed for `{proto}`: {e:?}"));
    to_expr(&node).unwrap_or_else(|e| panic!("convert failed for `{proto}`: {e:?}"))
}

fn check_batch(cases: &[&str]) {
    let mut failures = Vec::new();
    for &proto in cases {
        let expr = parse_p(proto);
        match solve(&expr, &Opts::new()) {
            Ok(sol) => {
                let rep = verify(&sol);
                if !rep.passed() || sol.confidence != Confidence::Proved {
                    failures.push(format!(
                        "{proto}: verify={rep:?} conf={:?} ans={:?}",
                        sol.confidence, sol.answer
                    ));
                }
            }
            Err(e) => failures.push(format!("{proto}: solve_err={e:?}")),
        }
    }
    assert!(
        failures.is_empty(),
        "failures ({}/{}):\n{}",
        failures.len(),
        cases.len(),
        failures.join("\n")
    );
}

#[test]
fn demidovich_quad_rad_and_def_integrals() {
    let cases = [
        // dem_6_115, 123, 248, 256, 263, 266, 268, 277, 283
        "{integral({frac({1},{x root2({4-x^2})})},{x})}",
        "{integral({frac({1},{x root2({x^2+1})})},{x})}",
        "{integral({frac({root2({x^2-1})},{x})},{x})}",
        "{integral({frac({1},{x root2({x^2+8x+1})})},{x})}",
        "{integral({frac({root2({x^2-1})},{x^2})},{x})}",
        "{integral({frac({root2({x^2+5})},{x^2})},{x})}",
        "{integral({frac({1},{root2({(x^2+9)^3})})},{x})}",
        "{integral({frac({1},{x root2({x^2+8x+4})})},{x})}",
        "{integral({frac({1},{root2({(x^2+4)^3})})},{x})}",
        // dem_6_382, 388, 392, 395, 404, 437, 453
        "{integral_def({0},{sinh({1})},{root2({x^2+1})},{x})}",
        "{integral_def({2},{frac({4},{root2({3})})},{frac({root2({x^2-4})},{x})},{x})}",
        "{integral_def({frac({1},{4})},{1},{frac({1},{x root2({1+4x^2})})},{x})}",
        "{integral_def({0},{3},{x^2 root2({9-x^2})},{x})}",
        "{integral_def({2},{2 root2({3})},{frac({root2({x^2+4})},{x^2})},{x})}",
        "{integral_def({frac({1},{3})},{frac({2},{3})},{frac({1},{x root2({9x^2-1})})},{x})}",
        "{integral_def({\\e},{\\e^2},{ln({x})},{x})}",
        // dem_6_413, 416, 420
        "{integral_def({\\e},{+\\infty},{frac({1},{x^2+6x+11})},{x})}",
        "{integral_def({1},{+\\infty},{frac({1+2x},{x^2 (1+x)})},{x})}",
        "{integral_def({0},{+\\infty},{frac({x},{x^3+8})},{x})}",
    ];
    check_batch(&cases);
}

#[test]
fn demidovich_exp_trig_hyp_integrals() {
    let cases = [
        // dem_6_93, 94, 117, 119, 122, 165, 306, 309, 394
        "{integral({frac({\\e^x},{root2({\\e^(2x)+4})})},{x})}",
        "{integral({frac({1},{2^x+1})},{x})}",
        "{integral({frac({\\e^(2x)},{\\e^x+1})},{x})}",
        "{integral({frac({\\e^(3x)},{root2({1-\\e^x})})},{x})}",
        "{integral({frac({1},{root2({3+\\e^x})})},{x})}",
        "{integral({frac({3^x},{3^(2x)-4*3^x+3})},{x})}",
        "{integral({frac({\\e^x},{\\e^(2x)+4 \\e^x-5})},{x})}",
        "{integral({root2({\\e^x-1})},{x})}",
        "{integral_def({ln({2})},{ln({6})},{frac({\\e^x root2({\\e^x-2})},{\\e^x+2})},{x})}",
        // dem_6_27, 30, 106, 107, 220, 221, 223, 226, 227, 286, 290
        "{integral({frac({cos({2x})},{(cos({x}))^2 (sin({x}))^2})},{x})}",
        "{integral({frac({1},{cos({2x})+(sin({x}))^2})},{x})}",
        "{integral({frac({sin({2x})},{root2({3-(cos({x}))^2})})},{x})}",
        "{integral({frac({sin({2x})},{root2({(cos({x}))^4+3})})},{x})}",
        "{integral({frac({sin({x})},{1+sin({x})})},{x})}",
        "{integral({frac({1},{4 (sin({x}))^2-7 (cos({x}))^2})},{x})}",
        "{integral({frac({sin({2x})},{1+4 (cos({x}))^2})},{x})}",
        "{integral({frac({1+cot({x})},{1-cot({x})})},{x})}",
        "{integral({frac({1},{(sin({x}))^2+8 sin({x}) cos({x})+12 (cos({x}))^2})},{x})}",
        "{integral({frac({sin({x})},{1-sin({x})})},{x})}",
        "{integral({frac({1},{3-4 (sin({x}))^2})},{x})}",
        // dem_6_231, 232, 233, 234, 237, 298, 299, 300
        "{integral({(cosh({x}))^4},{x})}",
        "{integral({frac({1},{(sinh({x}))^2 (cosh({x}))^2})},{x})}",
        "{integral({frac({1},{(sinh({x}))^2-4 (cosh({x}))^2})},{x})}",
        "{integral({frac({1},{cosh({x})-1})},{x})}",
        "{integral({(tanh({x}))^4},{x})}",
        "{integral({frac({1},{sinh({x}) cosh({x})})},{x})}",
        "{integral({frac({1},{(sinh({x}))^2+(cosh({x}))^2})},{x})}",
        "{integral({(tanh({x}))^5},{x})}",
    ];
    check_batch(&cases);
}

#[test]
fn demidovich_int_tamper_rejected() {
    let cases = [
        "{integral({frac({1},{x root2({4-x^2})})},{x})}",
        "{integral_def({ln({2})},{ln({6})},{frac({\\e^x root2({\\e^x-2})},{\\e^x+2})},{x})}",
        "{integral_def({\\e},{+\\infty},{frac({1},{x^2+6x+11})},{x})}",
        "{integral_def({0},{+\\infty},{frac({x},{x^3+8})},{x})}",
    ];
    for proto in cases {
        let expr = parse_p(proto);
        let mut sol = solve(&expr, &Opts::new()).expect("baseline must solve");
        assert!(verify(&sol).passed(), "baseline must verify for {proto}");
        let last = sol.steps.last_mut().expect("non-empty steps");
        last.after = Expr::add(vec![last.after.clone(), Expr::int(1)]);
        if let math_core::ast::Answer::Expr(ref mut v) = sol.answer {
            *v = Expr::add(vec![v.clone(), Expr::int(1)]);
        } else if let math_core::ast::Answer::Antiderivative {
            expr: ref mut e, ..
        } = sol.answer
        {
            *e = Expr::mul(vec![Expr::int(2), e.clone()]);
            last.after = e.clone();
        }
        assert!(
            !verify(&sol).passed(),
            "tampered integral solution MUST be rejected for {proto}"
        );
    }
}
