//! Regression tests for audit findings: zero internal render errors, zero
//! black-box collapses, and zero verification regressions across newly added
//! equation, inequality, and integral solvers.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Expr, Opts, StepDetail, to_expr};
use math_core::engine::solve;
use math_core::parser::parse_protocol;
use math_core::verify;

fn parse_p(proto: &str) -> Expr {
    let node =
        parse_protocol(proto).unwrap_or_else(|e| panic!("parse failed for `{proto}`: {e:?}"));
    to_expr(&node).unwrap_or_else(|e| panic!("convert failed for `{proto}`: {e:?}"))
}

#[test]
fn exp_log_ext_rules_solve_and_verify() {
    let cases = [
        "{log({log({x},{10})},{10})+log({log({x^3},{10})-2},{10})=0}",
        "{log({x^2+1},{10})=2 (log({x^2+1},{10}))^(-1)-1}",
        "{log({9-2^x},{2})=10^(log({3-x},{10}))}",
        "{5^(2(log({2},{5})+x))-2=5^(x+log({2},{5}))}",
        "{4^(log({x},{2}))+x^2=8}",
        "{x^(log({x^2-1},{x^2}))=5}",
        "{3^(2+log({25},{9}))=5*9^(frac({2},{x}))}",
        "{log({10^(log({x^2-21},{10}))},{10})-2=log({x},{10})-log({25},{10})}",
        "{log({3^x-8},{3})=2-x}",
        "{log({3^(x^2-13x+28)+frac({2},{9})},{3})=log({0.2},{5})}",
        "{(log({(x-1)^2},{10}))^4+(log({(x-1)^3},{10}))^2=25}",
    ];
    for proto in cases {
        let expr = parse_p(proto);
        let sol = solve(&expr, &Opts::new()).unwrap_or_else(|e| panic!("{proto}: {e:?}"));
        let rep = verify(&sol);
        assert!(rep.passed(), "{proto}: {rep:?}");
        for s in &sol.steps {
            assert!(
                !matches!(
                    s.rule.as_str(),
                    "log_atom_subst" | "exp_log_cancel" | "log_eq_lift"
                ),
                "{proto}: unregistered rule {}",
                s.rule.as_str()
            );
        }
    }
}

#[test]
fn poly_log_x_inequalities_have_sign_chart_and_steps() {
    let cases = [
        "{5*0.2^(log({x},{10}))>0.04^((log({x},{10}))^2)}",
        "{root2({x^(log({root2({x})},{2}))})>2}",
        "{2^((log({x},{2})-1)^2)<=1}",
        "{(frac({1},{5}))^(log({x},{frac({1},{2})})^2)>=frac({1},{5})}",
    ];
    for proto in cases {
        let expr = parse_p(proto);
        let sol = solve(&expr, &Opts::new()).unwrap_or_else(|e| panic!("{proto}: {e:?}"));
        let rep = verify(&sol);
        assert!(rep.passed(), "{proto}: {rep:?}");
        assert!(sol.steps.len() >= 2, "{proto}");
        let mut missing = sol.clone();
        let last = missing.steps.last_mut().unwrap();
        assert!(
            matches!(last.detail, Some(StepDetail::SignChart { .. })),
            "{proto}"
        );
        last.detail = None;
        assert!(
            !verify(&missing).passed(),
            "accepted a missing chart for {proto}"
        );
        let mut altered = sol;
        let Some(StepDetail::SignChart {
            points, intervals, ..
        }) = altered.steps.last_mut().unwrap().detail.as_mut()
        else {
            panic!("missing chart for {proto}")
        };
        assert!(points[0].is_pole && !points[0].included, "{proto}");
        assert_eq!(points[0].value, Expr::int(0), "{proto}");
        intervals[1].selected = !intervals[1].selected;
        assert!(
            !verify(&altered).passed(),
            "accepted an altered sign for {proto}"
        );
    }
}

#[test]
fn audit_vf_regressions_fixed_or_clean_out_of_scope() {
    let must_solve = [
        ("{root2({(a-3)^2}) (a)>=(3)}", None),
        ("{root2({m^2-2m+1}) (m)<=(1)}", None),
        ("{root2({9m^2-6m+1}) (m)<(frac({1},{3}))}", None),
        ("{frac({x^2-(a+1) x+2a-2},{3x^2-7x+2})=0}", Some("x")),
        ("{frac({x^2-(3b-1) x+2b^2-2b},{x^2-7x+6})=0}", Some("x")),
        ("{frac({x^2+(1-4b) x+3b^2-b},{2x^2+3x-5})=0}", Some("x")),
        ("{3 (sin({2x}))^2+7 cos({2x})-3=0}", None),
        ("{cos({2x})=1-sin({2x})}", None),
        (
            "{frac({root2({x+2})},{abs({x})})+frac({abs({x})},{root2({x+2})})=frac({4},{3}) root2({3})}",
            None,
        ),
    ];
    for (proto, target) in must_solve {
        let expr = parse_p(proto);
        let opts = match target {
            Some(t) => Opts::new().with_target_var(math_core::ast::SymbolId::new(t)),
            None => Opts::new(),
        };
        let sol = solve(&expr, &opts).unwrap_or_else(|e| panic!("{proto}: {e:?}"));
        let rep = verify(&sol);
        assert!(rep.passed(), "{proto}: {rep:?}");
    }
    let no_vf = [
        "{integral({root2({\\e^x})},{x})}",
        "{(b^(frac({log({a},{100})},{log({a},{10})}))*a^(frac({log({b},{100})},{log({b},{10})})))^(2 log({a+b},{a b}))}",
    ];
    for proto in no_vf {
        let expr = parse_p(proto);
        match solve(&expr, &Opts::new()) {
            Ok(sol) => {
                let rep = verify(&sol);
                assert!(rep.passed(), "{proto}: verify failed {rep:?}");
            }
            Err(math_core::ast::Unsupported::VerificationFailed { rule, failure }) => {
                panic!("{proto}: VF {rule:?} {failure:?}");
            }
            Err(_) => {}
        }
    }
}
