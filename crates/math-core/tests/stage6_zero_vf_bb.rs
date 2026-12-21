//! Stage 6 regression gate: zero VerificationFailed and zero shallow black-box steps
//! across all 6 textbook evaluation discoveries.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Expr, MethodId, Opts, Unsupported};
use math_core::{parse_protocol, solve, to_expr_for_solve, verify};

fn parse_p(proto: &str) -> Expr {
    let node = parse_protocol(proto).unwrap_or_else(|e| panic!("parse failed on {proto}: {e:?}"));
    to_expr_for_solve(&node).unwrap_or_else(|e| panic!("ast failed on {proto}: {e:?}"))
}

#[test]
fn resolved_vf_cases_solve_and_verify_cleanly() {
    let cases = [
        // sk_1_349: sqrt((x^2-3)^2 + 12x^2)/x^2 + sqrt((x+2)^2 - 8x)
        "{frac({root2({(x^2-3)^2+12x^2})},{x^2})+root2({(x+2)^2-8x})}",
        // sk_8_209: {sqrt(x-1) >= sqrt(x^2-9x+20), sqrt(x-1) <= sqrt(x^2-13)}
        "{system({>=({root2({x-1})},{root2({x^2-9x+20})})},{<=({root2({x-1})},{root2({x^2-13})})})}",
        // gal_4_23_b & gal_4_23_g: nested perfect-square radicals
        "{root2({10a+23+root2({a^4+4a^2+4})})}",
        "{root2({20a+92+root2({a^4+16a^2+64})})}",
    ];
    for proto in cases {
        let expr = parse_p(proto);
        let sol = solve(&expr, &Opts::new())
            .unwrap_or_else(|e| panic!("expected verified solve on {proto}, got {e:?}"));
        let rep = verify(&sol);
        assert!(rep.passed(), "verify failed on {proto}: {rep:?}");
    }
}

#[test]
fn out_of_scope_vf_guards_never_emit_verification_failed() {
    let cases: &[(&str, Opts)] = &[
        // d4_10_330: nested derivation2_prime(derivation2_prime(y))
        (
            "{derivation2_prime({derivation2_prime({y})})-derivation2_prime({y})=0}",
            Opts::new(),
        ),
        // d4_9_129: symbolic spherical/cylindrical sqrt(z)
        (
            "{integral_def({-R},{R},{integral_def({-root2({R^2-x^2})},{root2({R^2-x^2})},{integral_def({0},{root2({R^2-x^2-y^2})},{root2({z})},{z})},{y})},{x})}",
            Opts::new(),
        ),
        // prosk_1386: matrix QR with nested radical entries
        (
            "{mat({mat_row({1},{3},{1+frac({5},{26}) root2({78})})},{mat_row({2},{4},{2+frac({5},{13}) root2({78})})},{mat_row({3},{0},{3+frac({10},{13}) root2({78})})},{mat_row({2},{4},{2+frac({5},{13}) root2({78})})},{mat_row({1},{3},{1+frac({5},{26}) root2({78})})})}",
            Opts::new().with_method(MethodId::MatrixQr),
        ),
    ];
    for (proto, opts) in cases {
        let expr = parse_p(proto);
        match solve(&expr, opts) {
            Ok(sol) => assert!(verify(&sol).passed(), "verify failed on {proto}"),
            Err(Unsupported::VerificationFailed { rule, failure }) => {
                panic!("VF on {proto}: rule={} failure={failure:?}", rule.as_str());
            }
            Err(_) => {}
        }
    }
}

#[test]
fn numeric_integrals_and_first_order_odes_carry_step_details() {
    // dem_6_368: numeric definite integral carries Calculations detail
    let num_int = parse_p("{integral_def({-1},{1},{root({3},{8+x^3})},{x})}");
    let s1 = solve(&num_int, &Opts::new()).unwrap();
    assert!(verify(&s1).passed());
    assert!(s1.steps.iter().any(|s| s.detail.is_some()));

    // d4_10_74: linear-in-x first-order ODE carries Calculations detail
    let ode1 = parse_p("{derivation_prime({y})=frac({y},{x+y^3})}");
    let s2 = solve(&ode1, &Opts::new()).unwrap();
    assert!(verify(&s2).passed());
    assert!(s2.steps.len() > 1 || s2.steps.iter().any(|s| s.detail.is_some()));

    // d4_10_95: implicit IVP carries Calculations detail
    let ode2 = parse_p(
        "{system({=({y+(x-frac({1},{2}) x^3 y)*derivation_prime({y})},{0})},{=({function({y},{frac({1},{2})})},{1})})}",
    );
    let s3 = solve(&ode2, &Opts::new()).unwrap();
    assert!(verify(&s3).passed());
    assert!(s3.steps.len() > 1 || s3.steps.iter().any(|s| s.detail.is_some()));
}
