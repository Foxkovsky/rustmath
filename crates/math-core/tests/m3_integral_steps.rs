//! Multi-step reasoning for indefinite-integral kernels outside the table path.
//!
//! Every case must solve, verify, expose at least one genuine intermediate step
//! and avoid repeating the same rule for consecutive steps.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Expr, MethodId, Opts};
use math_core::display_ast::expr_to_display;
use math_core::{parse_protocol, solve, to_expr, verify};

fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

/// Solves `input`, asserts full verification and returns the step rules in order.
fn rules(input: &str) -> Vec<String> {
    let solution = solve(&expr(input), &Opts::new()).unwrap();
    let report = verify(&solution);
    assert!(report.passed(), "{input}: {:?}", report.cross_step_failures);
    assert!(
        solution.steps.len() >= 2,
        "{input}: collapsed to {} step(s)",
        solution.steps.len()
    );
    for step in &solution.steps {
        assert_ne!(
            expr_to_display(&step.before),
            expr_to_display(&step.after),
            "{input}: display no-op on {}",
            step.rule
        );
    }
    let rules: Vec<String> = solution
        .steps
        .iter()
        .map(|step| step.rule.as_str().to_string())
        .collect();
    for pair in rules.windows(2) {
        assert_ne!(pair[0], pair[1], "{input}: duplicate consecutive rule");
    }
    rules
}

#[test]
fn expanded_integrands_split_after_expansion() {
    for input in [
        "{integral({frac({x^3+5*x^2-1},{x})},{x})}",
        "{integral({(x+a)*(x+b)},{x})}",
    ] {
        assert_eq!(
            rules(input),
            ["integrate_expand", "integrate_linearity", "integrate_table"],
            "{input}"
        );
    }
}

#[test]
fn weierstrass_cases_show_half_angle_rewrite() {
    for input in [
        "{integral({frac({1},{3*cos({x})+2})},{x})}",
        "{integral({frac({1},{2+cos({x})})},{x})}",
    ] {
        assert_eq!(
            rules(input),
            ["integrate_trig_rewrite", "integrate_substitution"],
            "{input}"
        );
    }
}

#[test]
fn rationalizing_root_cases_show_forward_substitution() {
    for input in [
        "{integral({frac({1},{x+root2({x})})},{x})}",
        "{integral({frac({x+2},{root2({x+1})+1})},{x})}",
        "{integral({frac({1},{(x+1)*(root2({x})+1)})+frac({root2({x})},{(x+1)*(root2({x})+1)})},{x})}",
        "{integral({frac({x-1},{(x+1)*(root2({x})-1)})-frac({root2({x})},{x+1})},{x})}",
    ] {
        assert_eq!(
            rules(input),
            ["integrate_subst_forward", "integrate_substitution"],
            "{input}"
        );
    }
}

#[test]
fn quadratic_radicals_show_shift_or_ostrogradsky_step() {
    for (input, first) in [
        (
            "{integral({frac({1},{root2({8*x-x^2})})},{x})}",
            "integrate_subst_forward",
        ),
        (
            "{integral({frac({1},{root2({5-3*x^2})})},{x})}",
            "integrate_subst_forward",
        ),
        (
            "{integral({root2({x^2+4*x+5})},{x})}",
            "integrate_subst_forward",
        ),
        (
            "{integral({frac({x+4},{root2({2-x-x^2})})},{x})}",
            "integrate_ostrogradsky",
        ),
    ] {
        assert_eq!(rules(input), [first, "integrate_substitution"], "{input}");
    }
}

#[test]
fn even_trig_powers_show_power_reduction() {
    for input in [
        "{integral({sin({x})^2*cos({x})^2},{x})}",
        "{integral({sin({2*x})^6},{x})}",
        "{integral({sin({3*x})^6},{x})}",
        "{integral({cos({2*x})^10},{x})}",
        "{integral({cos({3*x})^8},{x})}",
        "{integral({sin({2*x})^2*cos({2*x})^8},{x})}",
        "{integral({sin({x/2})^10},{x})}",
        "{integral({sin({4*x})^6},{x})}",
        "{integral({cos({4*x})^6},{x})}",
        "{integral({sin({x/3})^6},{x})}",
        "{integral({sin({4*x})^4*cos({4*x})^4},{x})}",
        "{integral({sin({4*x})^4*cos({4*x})^6},{x})}",
        "{integral({tan({4*x})^2*cos({4*x})^4},{x})}",
        "{integral({tan({x/3})^2*cos({x/3})^4},{x})}",
        "{integral({tan({2*x})^4*cos({2*x})^10},{x})}",
        "{integral({(sin({4*x})*cos({4*x}))^2},{x})}",
        "{integral({(sin({4*x})*cos({4*x}))^4},{x})}",
    ] {
        assert_eq!(
            rules(input),
            ["integrate_trig_rewrite", "integrate_substitution"],
            "{input}"
        );
    }
    assert_eq!(
        rules("{integral({1-2*sin({x/2})^2},{x})}"),
        ["integrate_linearity", "integrate_by_parts"]
    );
}

#[test]
fn sums_split_before_the_final_method() {
    assert_eq!(
        rules("{integral({asin({x})+acos({x})},{x})}"),
        ["integrate_linearity", "integrate_by_parts"]
    );
    assert_eq!(
        rules("{integral({frac({(root2({x})+1)^3},{x*root2({x})})},{x})}"),
        ["integrate_subst_forward", "integrate_substitution"]
    );
    for (input, last) in [
        (
            "{integral({root2({x})+frac({1},{root2({4*x-x^2})})},{x})}",
            "integrate_substitution",
        ),
        ("{integral({root2({x})+tan({2*x})},{x})}", "integrate_table"),
        (
            "{integral({root2({x})+x*exp({x^2})},{x})}",
            "integrate_substitution",
        ),
    ] {
        assert_eq!(rules(input), ["integrate_linearity", last], "{input}");
    }
    let sub_opts = Opts::new().with_method(MethodId::IntegralSubstitution);
    let tan_sub = solve(&expr("{integral({root2({x})+tan({2*x})},{x})}"), &sub_opts).unwrap();
    assert!(verify(&tan_sub).passed());
    assert_eq!(tan_sub.steps[0].rule.as_str(), "integrate_linearity");
}

#[test]
fn exact_ostrogradsky_and_clean_quadratic_splits_have_no_degenerate_steps() {
    for input in [
        "{integral({frac({2*x^2+1},{root2({x^2+1})})},{x})}",
        "{integral({frac({2*x^2+x+1},{root2({x^2+1})})},{x})}",
    ] {
        let solution = solve(&expr(input), &Opts::new()).unwrap();
        assert!(verify(&solution).passed(), "{input}");
        for step in &solution.steps {
            assert_ne!(
                expr_to_display(&step.before),
                expr_to_display(&step.after),
                "{input}: display no-op on {}",
                step.rule
            );
        }
    }
    for input in [
        "{integral({frac({x+1},{x^2+4})},{x})}",
        "{integral({frac({2*x+3},{x^2+2*x+5})},{x})}",
    ] {
        assert_eq!(
            rules(input),
            ["integrate_partial_decomp", "integrate_partial_fractions"],
            "{input}"
        );
    }
    let pf_opts = Opts::new().with_method(MethodId::IntegralPartialFractions);
    let exact_log = solve(
        &expr("{integral({frac({2*x+2},{x^2+2*x+5})},{x})}"),
        &pf_opts,
    )
    .unwrap();
    assert!(verify(&exact_log).passed());
}

#[test]
fn irreducible_quadratics_show_derivative_split() {
    for input in [
        "{integral({frac({x},{x^2-3*x+3})},{x})}",
        "{integral({frac({4*x-3},{x^2-2*x+6})},{x})}",
    ] {
        assert_eq!(
            rules(input),
            ["integrate_partial_decomp", "integrate_partial_fractions"],
            "{input}"
        );
    }
}
