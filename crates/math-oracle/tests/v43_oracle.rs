//! Offline SymPy 1.14.0 differential oracle gate for v4.3.0 competition algebra routes:
//! - Variable-base log inequalities (including provably empty sets)
//! - Natural-log sums, two-sqrt vs constant, and quadratic/double-angle trig inequalities
//! - Nested radical equations, compound denesting, and fractional-exponent cube-root sums
//! - Parametric quadratic inequalities specialized across critical & interior branches
//! - 3x3 pairwise-product and Vieta elementary-symmetric nonlinear systems
//! - Degree-4/6 palindromic and skew-palindromic reciprocal equations
//! - Large-exponent modular arithmetic.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_oracle::{CorpusCase, run_cases};

const PLAIN_CASES: &[(&str, &str, &str)] = &[
    ("v43_vb_1", "varbase_ineq", "{log({x}, {x + 2}) > 2}"),
    ("v43_vb_2", "varbase_ineq", "{log({x - 1}, {x + 5}) >= 1}"),
    ("v43_vb_3", "varbase_ineq", "{log({x + 2}, {x}) > 2}"),
    (
        "v43_ln_1",
        "log_sum_ineq",
        "{ln({x - 1}) + ln({x - 3}) <= ln({3})}",
    ),
    ("v43_ln_2", "log_sum_ineq", "{2*ln({x}) - ln({x + 2}) > 0}"),
    ("v43_ln_3", "log_sum_ineq", "{ln({x}) < ln({1/(2 - x)})}"),
    ("v43_ln_4", "log_sum_ineq", "{ln({x}) > ln({1/(2 - x)})}"),
    (
        "v43_rad_1",
        "two_sqrt_ineq",
        "{root2({x + 6}) - root2({x + 1}) > 1}",
    ),
    (
        "v43_rad_2",
        "two_sqrt_ineq",
        "{root2({x + 3}) + root2({x - 1}) > 4}",
    ),
    (
        "v43_rad_3",
        "two_sqrt_ineq",
        "{root2({2*x + 1}) + root2({x}) <= 3}",
    ),
    ("v43_trig_1", "trig_ineq", "{cos({2*x}) + sin({x}) > 0}"),
    (
        "v43_trig_2",
        "trig_ineq",
        "{2*sin({x})^2 - sin({x}) - 1 <= 0}",
    ),
    (
        "v43_trig_3",
        "trig_ineq",
        "{cos({x}) + 2*cos({x})^2 - 1 > 0}",
    ),
    (
        "v43_trig_4",
        "trig_ineq",
        "{2*sin({x})^2 - 3*sin({x}) + 1 <= 0}",
    ),
    ("v43_trig_5", "trig_ineq", "{tan({x})^2 - 1 <= 0}"),
    (
        "v43_trig_6",
        "trig_ineq",
        "{sin({x})^2 - 4*sin({x}) + 4 <= 0}",
    ),
    ("v43_trig_7", "trig_ineq", "{cos({2*x}) + sin({x}) > 2}"),
    (
        "v43_trig_8",
        "trig_ineq",
        "{2*cos({x})^2 + sin({x}) - 4 >= 0}",
    ),
    (
        "v43_denest_1",
        "nested_radical",
        "{root2({7 + 4*root2({3})}) * root2({7 - 4*root2({3})})}",
    ),
    (
        "v43_denest_2",
        "nested_radical",
        "{root2({3 + 2*root2({2})}) + root2({3 - 2*root2({2})})}",
    ),
    (
        "v43_nrad_1",
        "nested_radical",
        "{root2({x + root2({x + 2})}) = 2}",
    ),
    (
        "v43_nrad_2",
        "nested_radical",
        "{root2({2*x + 2*root2({x^2 - 1})}) = 4}",
    ),
    (
        "v43_nrad_3",
        "nested_radical",
        "{root2({x + 2*root2({x - 1})}) + root2({x - 2*root2({x - 1})}) = 4}",
    ),
    (
        "v43_cbrt_1",
        "frac_cbrt",
        "{(2 - x)^(1/3) + (x - 1)^(1/3) = 1}",
    ),
    (
        "v43_cbrt_2",
        "frac_cbrt",
        "{(x + 2)^(1/3) + (x - 6)^(1/3) = 2}",
    ),
    // Parametric lead-coeff quadratic inequality specialized across all 5 branches of a*x^2-(a+1)*x+1<=0
    (
        "v43_param_neg",
        "param_ineq",
        "{(-2)*x^2 - (-1)*x + 1 <= 0}",
    ),
    ("v43_param_deg0", "param_ineq", "{0*x^2 - 1*x + 1 <= 0}"),
    (
        "v43_param_mid",
        "param_ineq",
        "{(1/2)*x^2 - (3/2)*x + 1 <= 0}",
    ),
    ("v43_param_dbl", "param_ineq", "{x^2 - 2*x + 1 <= 0}"),
    ("v43_param_gt1", "param_ineq", "{2*x^2 - 3*x + 1 <= 0}"),
    (
        "v43_recip_1",
        "reciprocal_poly",
        "{x^6 - 4*x^5 - 6*x^4 + 28*x^3 - 6*x^2 - 4*x + 1 = 0}",
    ),
    (
        "v43_recip_2",
        "reciprocal_poly",
        "{x^6 - 10*x^4 + 6*x^3 + 10*x^2 - 1 = 0}",
    ),
    (
        "v43_recip_3",
        "reciprocal_poly",
        "{2*x^4 - 11*x^3 + 19*x^2 - 11*x + 2 = 0}",
    ),
    ("v43_mod_1", "number_theory", "{mod({3^2025},{13})}"),
    ("v43_mod_2", "number_theory", "{mod({2^1000 + 3^1000},{7})}"),
    ("v43_mod_3", "number_theory", "{mod({7^100},{100})}"),
    ("v43_mod_4", "number_theory", "{mod({(-2)^1001},{5})}"),
];

const SYS_CASES: &[(&str, &str, &str, &[&str])] = &[
    (
        "v43_sys_1",
        "nonlinear_3x3",
        "system({x*y = 6}, {y*z = 12}, {z*x = 8})",
        &["x", "y", "z"],
    ),
    (
        "v43_sys_2",
        "nonlinear_3x3",
        "system({x + y + z = 6}, {x*y + y*z + z*x = 11}, {x*y*z = 6})",
        &["x", "y", "z"],
    ),
    (
        "v43_sys_3",
        "nonlinear_3x3",
        "system({x + y + z = 3}, {x*y + y*z + z*x = 3}, {x*y*z = 1})",
        &["x", "y", "z"],
    ),
    (
        "v43_sys_4",
        "nonlinear_3x3",
        "system({x*y = -6}, {y*z = 12}, {z*x = 8})",
        &["x", "y", "z"],
    ),
];

fn make_case(id: &str, topic: &str, input: &str, system_vars: Option<&[&str]>) -> CorpusCase {
    CorpusCase {
        id: id.to_owned(),
        topic: topic.to_owned(),
        input: input.to_owned(),
        target_var: None,
        system_vars: system_vars.map(|vs| vs.iter().map(|v| (*v).to_owned()).collect()),
        area_mode: false,
        deriv_order: None,
        allow_complex: false,
        analysis_mode: None,
        method: None,
    }
}

#[test]
fn v43_competition_algebra_agrees_with_sympy() {
    let mut cases = Vec::with_capacity(PLAIN_CASES.len() + SYS_CASES.len());
    for &(id, topic, input) in PLAIN_CASES {
        cases.push(make_case(id, topic, input, None));
    }
    for &(id, topic, input, vars) in SYS_CASES {
        cases.push(make_case(id, topic, input, Some(vars)));
    }
    let summary = run_cases(&cases).expect("v4.3 SymPy oracle run should succeed");
    assert_eq!(summary.sympy_version, "1.14.0");
    for d in &summary.disagreements {
        eprintln!("disagreement {}: {}", d.id, d.detail);
    }
    println!(
        "v4.3 oracle: {}/{} cases agree with SymPy {}",
        summary.agreed, summary.total, summary.sympy_version
    );
    assert!(
        summary.all_agreed(),
        "v4.3 oracle: {}/{} agreed; disagreements: {:?}",
        summary.agreed,
        summary.total,
        summary.disagreements
    );
}
