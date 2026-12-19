//! Granular M3/M4 calculus, matrix, complex and vector calculation chains.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    AnalysisMode, Answer, CalcKind, Confidence, Expr, MathConst, MethodId, Opts, Solution, Step,
    StepDetail, SymbolId,
};
use math_core::{parse_protocol, solve, to_expr, verify};

fn expression(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn solved(input: &str, opts: &Opts) -> Solution {
    let solution = solve(&expression(input), opts).unwrap();
    assert!(verify(&solution).passed(), "{input}");
    assert_eq!(solution.confidence, Confidence::Proved, "{input}");
    solution
}

fn step_by_rule<'a>(solution: &'a Solution, rule: &str) -> &'a Step {
    solution
        .steps
        .iter()
        .find(|step| step.rule.as_str() == rule)
        .unwrap_or_else(|| panic!("missing rule {rule}"))
}

fn lines(step: &Step) -> &[math_core::ast::CalcLine] {
    match &step.detail {
        Some(StepDetail::Calculations(lines)) => lines,
        other => panic!("missing calculations on {}: {other:?}", step.rule),
    }
}

fn expr_chain(step: &Step) -> &[Expr] {
    lines(step)
        .iter()
        .find(|line| matches!(line.kind, CalcKind::ExprChain))
        .map(|line| line.chain.as_slice())
        .unwrap_or_else(|| panic!("missing expression chain on {}", step.rule))
}

fn contains(chain: &[Expr], needle: &str) -> bool {
    chain.iter().any(|expr| expr.to_string().contains(needle))
}

#[test]
fn ftc_definite_integral_shows_endpoint_arithmetic() {
    let solution = solved("{integral_def({0},{1},{x^2},{x})}", &Opts::new());
    let chain = expr_chain(step_by_rule(&solution, "integrate_definite"));
    assert!(chain.len() >= 4, "collapsed FTC chain: {chain:?}");
    assert_eq!(chain.last(), Some(&Expr::rat(1, 3)));
    assert!(contains(chain, "1^3"));
    assert!(contains(chain, "0^3"));
}

#[test]
fn direct_limit_shows_substitution_and_arithmetic() {
    let solution = solved("{lim({x},{3},{x^2+2*x-1})}", &Opts::new());
    let step = step_by_rule(&solution, "limit_direct");
    let chain = lines(step)
        .iter()
        .find(|line| matches!(line.kind, CalcKind::Limit { .. }))
        .map(|line| line.chain.as_slice())
        .expect("limit chain");
    assert!(chain.len() >= 4, "collapsed limit chain: {chain:?}");
    assert_eq!(chain.last(), Some(&Expr::int(14)));
    assert!(contains(chain, "3^2"));
    assert!(contains(chain, "9 + 6"));
}

#[test]
fn two_by_two_determinant_shows_cofactor_arithmetic() {
    let solution = solved(
        "{det({mat({mat_row({1},{2})},{mat_row({3},{4})})})}",
        &Opts::new(),
    );
    let step = step_by_rule(&solution, "matrix_det_eval");
    let line = lines(step)
        .iter()
        .find(|line| matches!(line.kind, CalcKind::Det))
        .expect("determinant line");
    assert!(
        line.chain.len() >= 2,
        "collapsed determinant: {:?}",
        line.chain
    );
    assert_eq!(line.chain.last(), Some(&Expr::int(-2)));
    assert!(contains(&line.chain, "*"));
}

#[test]
fn three_by_three_determinant_shows_cofactor_expansion() {
    let solution = solved(
        "{det({mat({mat_row({1},{2},{3})},{mat_row({4},{5},{6})},{mat_row({7},{8},{10})})})}",
        &Opts::new(),
    );
    let line = lines(step_by_rule(&solution, "matrix_det_eval"))
        .iter()
        .find(|line| matches!(line.kind, CalcKind::Det))
        .expect("determinant line");
    assert!(
        line.chain.len() >= 3,
        "collapsed determinant: {:?}",
        line.chain
    );
    assert_eq!(line.chain.last(), Some(&Expr::int(-3)));
}

#[test]
fn complex_polar_modulus_shows_squares_and_root() {
    let opts = Opts::new().with_analysis_mode(AnalysisMode::ComplexPolar);
    let solution = solved("{3+3*imag({})}", &opts);
    let step = solution
        .steps
        .iter()
        .find(|step| step.rule.as_str() == "complex_polar_form")
        .expect("polar step");
    let chain = expr_chain(step);
    assert!(chain.len() >= 4, "collapsed modulus chain: {chain:?}");
    assert_eq!(
        chain.last(),
        Some(&Expr::mul(vec![
            Expr::int(3),
            Expr::func(math_core::ast::FuncKind::Sqrt, vec![Expr::int(2)]),
        ]))
    );
    assert!(contains(chain, "3^2"));
    assert!(contains(chain, "9 + 9"));
}

#[test]
fn complex_product_shows_imaginary_square() {
    let solution = solved("{(1+2*imag({}))*(3-imag({}))}", &Opts::new());
    let step = step_by_rule(&solution, "complex_substitute_i_sq");
    let square = Expr::pow(Expr::constant(MathConst::I), Expr::int(2));
    assert!(
        lines(step)
            .iter()
            .any(|line| line.chain.first() == Some(&square)),
        "missing i^2 chain on {}",
        step.rule
    );
}

#[test]
fn complex_quadratic_has_textbook_steps_and_completing_square_alternative() {
    let opts = Opts::new().with_allow_complex(true);
    let general = solved("{x^2+2*x=-5}", &opts);
    assert!(
        general
            .steps
            .iter()
            .any(|s| s.rule.as_str() == "quad_identify_coeffs")
    );
    assert!(
        general
            .steps
            .iter()
            .any(|s| s.rule.as_str() == "quad_discriminant_complex")
    );
    let formula = step_by_rule(&general, "complex_quad_formula");
    assert_eq!(lines(formula).len(), 3);
    assert!(
        general
            .alternatives
            .iter()
            .any(|alt| alt.method == MethodId::QuadraticCompletingSquare),
        "expected completing-the-square alternative in C"
    );

    let pure = solved("{x^2+4=0}", &opts);
    assert!(
        pure.steps
            .iter()
            .any(|s| s.rule.as_str() == "move_const_right")
    );
    let pure_sqrt = step_by_rule(&pure, "complex_quad_pure_sqrt");
    assert_eq!(lines(pure_sqrt).len(), 3);

    let power = solved("{(1+imag({}))^4}", &Opts::new());
    assert!(
        power
            .steps
            .iter()
            .any(|s| s.rule.as_str() == "complex_power_split")
    );
    assert!(
        power
            .steps
            .iter()
            .any(|s| s.rule.as_str() == "complex_substitute_i_sq")
    );
}

fn pi_frac(numer: i64, denom: i64) -> Expr {
    Expr::mul(vec![Expr::rat(numer, denom), Expr::constant(MathConst::Pi)])
}

fn line_with_lhs(step: &Step, name: &str) -> math_core::ast::CalcLine {
    lines(step)
        .iter()
        .find(|line| line.lhs == Some(Expr::Symbol(SymbolId::new(name))))
        .unwrap_or_else(|| panic!("missing line {name} on {}", step.rule))
        .clone()
}

#[test]
fn trig_exact_sum_substitutes_table_values_before_arithmetic() {
    let solution = solved("{sin({pi/6})+cos({pi/3})}", &Opts::new());
    let substituted = step_by_rule(&solution, "trig_eval_special_angles");
    assert_eq!(
        substituted.after,
        Expr::add(vec![Expr::rat(1, 2), Expr::rat(1, 2)])
    );
    let combined = step_by_rule(&solution, "kernel_trig_evaluate");
    assert_eq!(combined.after, Expr::int(1));
    assert_eq!(solution.answer, Answer::Expr(Expr::int(1)));
}

#[test]
fn inverse_trig_sum_substitutes_principal_values_before_arithmetic() {
    let solution = solved("{asin({frac({root2({3})},{2})})+atan({1})}", &Opts::new());
    let substituted = step_by_rule(&solution, "trig_eval_special_angles");
    assert_eq!(
        substituted.after,
        Expr::add(vec![pi_frac(1, 3), pi_frac(1, 4)])
    );
    assert_eq!(
        step_by_rule(&solution, "kernel_trig_evaluate").after,
        pi_frac(7, 12)
    );
}

#[test]
fn principal_angles_keep_the_inverse_call_and_use_the_correct_branch() {
    use math_core::FuncKind;
    for (input, inverse, expected) in [
        ("{cot({x})=root2({3})}", FuncKind::Acot, pi_frac(1, 6)),
        ("{cot({x})=-root2({3})}", FuncKind::Acot, pi_frac(5, 6)),
        ("{cot({x})=-1}", FuncKind::Acot, pi_frac(3, 4)),
        ("{cot({x})=0}", FuncKind::Acot, pi_frac(1, 2)),
        ("{cos({x})=0}", FuncKind::Acos, pi_frac(1, 2)),
        ("{sin({x})=0}", FuncKind::Asin, Expr::int(0)),
        ("{tan({x})=0}", FuncKind::Atan, Expr::int(0)),
    ] {
        let mut solution = solved(input, &Opts::new());
        let principal = step_by_rule(&solution, "trig_eq_principal_angle");
        let line = line_with_lhs(principal, "alpha");
        assert!(
            matches!(line.chain.as_slice(), [Expr::Func(kind,_), angle] if *kind == inverse && angle == &expected),
            "{input}: {:?}",
            line.chain
        );
        let Some(StepDetail::Calculations(lines)) = &mut solution.steps[0].detail else {
            panic!("missing angle");
        };
        lines[0].chain[1] = pi_frac(7, 6);
        assert!(
            !verify(&solution).passed(),
            "accepted a non-principal angle: {input}"
        );
    }
}

#[test]
fn linear_argument_equation_shows_principal_angle_and_scaled_period() {
    let solution = solved("{tan({2x})=-1}", &Opts::new());
    let principal = step_by_rule(&solution, "trig_eq_principal_angle");
    assert_eq!(
        line_with_lhs(principal, "alpha").chain.last(),
        Some(&pi_frac(-1, 4))
    );
    let scale = step_by_rule(&solution, "trig_eq_scale_period");
    assert_eq!(
        line_with_lhs(scale, "T_1").chain.last(),
        Some(&pi_frac(1, 2))
    );
    assert_eq!(
        line_with_lhs(scale, "x_1").chain.last(),
        Some(&pi_frac(-1, 8))
    );
    assert_eq!(
        line_with_lhs(scale, "x_1").chain.first(),
        Some(&Expr::mul(vec![pi_frac(-1, 4), Expr::rat(1, 2)]))
    );
    match &solution.answer {
        Answer::PeriodicSet { families, .. } => {
            assert_eq!(families.len(), 1);
            assert_eq!(families[0].base, pi_frac(-1, 8));
            assert_eq!(families[0].period, pi_frac(1, 2));
        }
        other => panic!("unexpected answer: {other:?}"),
    }
}

#[test]
fn cosine_linear_argument_equation_rescales_both_families() {
    let solution = solved("{cos({2x})=frac({-root2({2})},{2})}", &Opts::new());
    let scale = step_by_rule(&solution, "trig_eq_scale_period");
    assert_eq!(
        line_with_lhs(scale, "x_1").chain.last(),
        Some(&pi_frac(3, 8))
    );
    assert_eq!(
        line_with_lhs(scale, "x_2").chain.last(),
        Some(&pi_frac(5, 8))
    );
    match &solution.answer {
        Answer::PeriodicSet { families, .. } => {
            assert_eq!(families.len(), 2);
            assert_eq!(families[0].period, Expr::constant(MathConst::Pi));
        }
        other => panic!("unexpected answer: {other:?}"),
    }
}

#[test]
fn quadratic_trig_equation_shows_substitution_discriminant_and_roots() {
    let solution = solved("{2*cos({x})^2-3*cos({x})+1=0}", &Opts::new());
    let substitution = step_by_rule(&solution, "trig_eq_subst_quad");
    assert_eq!(
        line_with_lhs(substitution, "t").chain,
        vec![Expr::func(
            math_core::ast::FuncKind::Cos,
            vec![Expr::sym("x")]
        )]
    );
    assert_eq!(
        line_with_lhs(substitution, "D").chain.last(),
        Some(&Expr::int(1))
    );
    let roots = step_by_rule(&solution, "trig_eq_quad_roots");
    assert_eq!(
        line_with_lhs(roots, "t_1").chain.last(),
        Some(&Expr::int(1))
    );
    assert_eq!(
        line_with_lhs(roots, "t_2").chain.last(),
        Some(&Expr::rat(1, 2))
    );
    assert!(
        solution
            .steps
            .iter()
            .any(|step| step.rule.as_str() == "trig_eq_quadratic")
    );
}

#[test]
fn quadratic_substitution_checks_each_angle_against_its_root() {
    let mut solution = solved("{2*sin({x})^2-sin({x})-1=0}", &Opts::new());
    let last = solution.steps.last_mut().expect("conclusion");
    let Some(StepDetail::Calculations(rows)) = &mut last.detail else {
        panic!("missing back-substitution");
    };
    assert_eq!(rows.len(), 2);
    assert_eq!(rows[0].chain[0], Expr::sym("t_1"));
    assert_eq!(rows[1].chain[0], Expr::sym("t_2"));
    rows[1].chain[0] = Expr::sym("t_1");
    assert!(
        !verify(&solution).passed(),
        "accepted an angle for the other root"
    );
}

#[test]
fn homogeneous_equation_shows_clean_tangent_line() {
    let solution = solved("{sin({x})+cos({x})=0}", &Opts::new());
    let principal = step_by_rule(&solution, "trig_eq_principal_angle");
    let tangent = lines(principal)
        .iter()
        .find(|line| {
            line.lhs
                == Some(Expr::func(
                    math_core::ast::FuncKind::Tan,
                    vec![Expr::sym("x")],
                ))
        })
        .unwrap_or_else(|| panic!("missing tangent line on {}", principal.rule));
    assert_eq!(tangent.chain, vec![Expr::int(-1)]);
}

#[test]
fn trig_inequality_shows_boundary_angles_before_periodic_answer() {
    let input = "{sin({x})>frac({1},{2})}";
    let solution = solve(&expression(input), &Opts::new()).unwrap();
    assert!(verify(&solution).passed(), "{input}");
    let boundary = step_by_rule(&solution, "trig_ineq_boundary_angles");
    assert_eq!(line_with_lhs(boundary, "u_1").chain, vec![pi_frac(1, 6)]);
    assert_eq!(line_with_lhs(boundary, "u_2").chain, vec![pi_frac(5, 6)]);
    assert_eq!(line_with_lhs(boundary, "T").chain, vec![pi_frac(2, 1)]);
    let index = solution
        .steps
        .iter()
        .position(|step| step.rule.as_str() == "trig_ineq_boundary_angles")
        .unwrap();
    assert_eq!(solution.steps[index + 1].rule.as_str(), "trig_ineq_basic");
}

#[test]
fn vector_norm_shows_products_and_sum() {
    let opts = Opts::new().with_method(MethodId::VectorOps);
    let solution = solved(
        "{abs({mat({mat_row({3})},{mat_row({4})},{mat_row({0})})})}",
        &opts,
    );
    let chain = expr_chain(step_by_rule(&solution, "vector_ops_eval"));
    assert!(chain.len() >= 4, "collapsed norm chain: {chain:?}");
    assert_eq!(chain.last(), Some(&Expr::int(5)));
    assert!(contains(chain, "3*3"));
    assert!(contains(chain, "4*4"));
}

#[test]
fn vector_dot_shows_products_and_sum() {
    let opts = Opts::new().with_method(MethodId::VectorOps);
    let solution = solved("{mat({mat_row({1},{2})})*mat({mat_row({3},{4})})}", &opts);
    let chain = expr_chain(step_by_rule(&solution, "vector_ops_eval"));
    assert!(chain.len() >= 3, "collapsed dot chain: {chain:?}");
    assert_eq!(chain.last(), Some(&Expr::int(11)));
    assert!(contains(chain, "2*4"));
}
