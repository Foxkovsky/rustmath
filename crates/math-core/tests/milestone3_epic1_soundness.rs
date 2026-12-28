#![allow(clippy::unwrap_used, clippy::panic)]

use math_core::ast::{AnalysisMode, Answer, Confidence, Expr, Opts};
use math_core::{parse_protocol, solve, to_expr_for_solve, verify};

#[test]
fn exponential_separation_preserves_log_domain() {
    use math_core::ast::{Constraint, OdeForm};
    let text = r"{(1+x) \e^(3y)*derivation_prime({y})=1}";
    let input = to_expr_for_solve(&parse_protocol(text).unwrap()).unwrap();
    let mut s = solve(&input, &Opts::new()).unwrap();
    assert!(matches!(&s.answer, Answer::Ode(sol) if sol.form == OdeForm::Explicit));
    assert!(s.steps.len() >= 3 && verify(&s).passed());
    s.domain
        .constraints
        .retain(|g| !matches!(g, Constraint::Positive(_)));
    assert!(!verify(&s).passed());
}

#[test]
fn resonant_forcing_requires_a_particular_solution() {
    use math_core::ast::{Expr, Obligation, OdeStepKind};
    for text in [
        "{derivation2_prime({y})+4y=(cos({x}))^2}",
        "{derivation2_prime({y})+4y=(sin({x}))^2}",
        r"{derivation2_prime({y})-4*derivation_prime({y})+13y=\e^(2x) (x^2 cos({3x})-x sin({3x}))}",
    ] {
        let input = to_expr_for_solve(&parse_protocol(text).unwrap()).unwrap();
        let mut s = solve(&input, &Opts::new()).unwrap();
        assert!(verify(&s).passed());
        let yp = s
            .steps
            .iter_mut()
            .find_map(|step| match &mut step.obligation {
                Obligation::OdeStep {
                    kind: OdeStepKind::Superposition { y_p, .. },
                    ..
                } => Some(y_p),
                _ => None,
            })
            .unwrap_or_else(|| panic!("missing superposition for {text}"));
        *yp = Expr::int(0);
        assert!(!verify(&s).passed());
    }
}

#[test]
fn absolute_quadratic_needs_both_signs() {
    let input = to_expr_for_solve(&parse_protocol("{x^2+2 abs({x})-1=0}").unwrap()).unwrap();
    let mut s = solve(&input, &Opts::new()).unwrap();
    let Some(math_core::ast::StepDetail::CaseSplit { items, .. }) =
        s.steps.iter_mut().find_map(|step| step.detail.as_mut())
    else {
        panic!("missing sign cases")
    };
    items.pop();
    assert!(!verify(&s).passed());
}

#[test]
fn nested_exponential_chain_requires_strict_radicand() {
    let text =
        r"{derivation_diff({x},{frac({\e^(-x^2) asin({\e^(-x^2)})},{root2({1-\e^(-2x^2)})})})}";
    let input = to_expr_for_solve(&parse_protocol(text).unwrap()).unwrap();
    let mut s = solve(&input, &Opts::new()).unwrap();
    assert!(verify(&s).passed());
    s.domain.constraints.clear();
    assert!(!verify(&s).passed());
}

#[test]
fn tangent_initial_values_must_avoid_poles() {
    let ivp = |n, value| {
        let text = format!(
            r"{{system({{=({{derivation_prime({{y}}) tan({{x}})}},{{y}})}},{{=({{function({{y}},{{frac({{\pi}},{{{n}}})}})}},{{{value}}})}})}}"
        );
        let input = to_expr_for_solve(&parse_protocol(&text).unwrap()).unwrap();
        solve(&input, &Opts::new())
    };
    assert!(matches!(
        ivp(2, "1"),
        Err(math_core::ast::Unsupported::OutOfScope(
            "ode_initial_point_undefined"
        ))
    ));
    let mut s = ivp(4, "frac({root2({2})},{2})").unwrap();
    assert!(verify(&s).passed());
    let Answer::Ode(ode) = &s.answer else {
        panic!()
    };
    assert_eq!(ode.relation.to_string(), "y = sin(x)");
    let detail = &s.steps.last().unwrap().detail;
    let Some(math_core::ast::StepDetail::SubProof(sub)) = detail else {
        panic!()
    };
    assert!(sub.domain.constraints.is_empty());
    assert!(matches!(
        sub.answer,
        Answer::RootSet {
            completeness: math_core::ast::Completeness::Complete,
            ..
        }
    ));
    assert!(
        s.domain
            .constraints
            .iter()
            .any(|c| matches!(c,math_core::ast::Constraint::NonZero(e) if e.to_string()=="cos(x)"))
    );
    let mut omitted = s.clone();
    omitted.steps.last_mut().unwrap().detail = None;
    assert!(
        !verify(&omitted).passed(),
        "skipped the specialization of the general family"
    );
    let mut moved = s.clone();
    let same = ivp(6, "frac({1},{2})").unwrap();
    assert_eq!(same.answer, s.answer);
    moved.steps.last_mut().unwrap().detail = same.steps.last().unwrap().detail.clone();
    assert!(
        !verify(&moved).passed(),
        "same constant obtained from a different point"
    );
    let other = ivp(6, "1").unwrap();
    assert!(verify(&other).passed());
    s.steps.last_mut().unwrap().detail = other.steps.last().unwrap().detail.clone();
    assert!(
        !verify(&s).passed(),
        "accepted the proof for a different initial value"
    );
}

#[test]
fn cosine_requires_nonzero_vector_norms() {
    let b = "mat({mat_row({6})},{mat_row({-3})},{mat_row({2})})";
    let cosine = |a: &str| {
        let text = format!("{{frac({{dot({{{a}}},{{{b}}})}},{{abs({{{a}}}) abs({{{b}}})}})}}");
        let input = to_expr_for_solve(&parse_protocol(&text).unwrap()).unwrap();
        solve(&input, &Opts::new())
    };
    let s = cosine("mat({mat_row({4})},{mat_row({-2})},{mat_row({-4})})").unwrap();
    assert!(matches!(&s.answer, Answer::Expr(e) if e.to_string()=="11/21"));
    assert!(verify(&s).passed());
    assert!(cosine("mat({mat_row({0})},{mat_row({0})},{mat_row({0})})").is_err());
}

#[test]
fn common_parameter_factor_cannot_create_contradictory_branches() {
    let opts = Opts::new().with_target_var(math_core::ast::SymbolId::new("x"));
    let text = "{(x-a)^3-(x-b)^3=b^3-a^3}";
    let input = to_expr_for_solve(&parse_protocol(text).unwrap()).unwrap();
    let mut s = solve(&input, &opts).unwrap();
    assert!(verify(&s).passed());
    let Answer::Conditional { branches } = &mut s.answer else {
        panic!()
    };
    let identity = branches
        .iter()
        .position(|b| matches!(*b.answer, Answer::Identity(_)))
        .unwrap();
    branches.remove(identity);
    assert!(!verify(&s).passed());
}

#[test]
fn parametric_square_roots_need_both_sign_branches() {
    let opts = Opts::new().with_target_var(math_core::ast::SymbolId::new("x"));
    for text in [
        "{root2({x-5})=a+1}",
        "{root2({4-x})=a-2}",
        "{root2({2x+3})=a-7}",
    ] {
        let input = to_expr_for_solve(&parse_protocol(text).unwrap()).unwrap();
        let mut s = solve(&input, &opts).unwrap();
        assert!(verify(&s).passed());
        let Answer::Conditional { branches } = &mut s.answer else {
            panic!()
        };
        assert_eq!(branches.len(), 2);
        assert!(
            branches
                .iter()
                .any(|b| matches!(*b.answer, Answer::NoSolution { .. }))
        );
        branches.pop();
        assert!(!verify(&s).passed());
    }
}

#[test]
fn fractional_powers_have_exact_checked_values() {
    for (text, expected) in [
        (
            "{((2+15^0.25)(2-15^0.25))^(-1)*(5^0.5-3^0.5)}",
            "{root2({3})+root2({5})}",
        ),
        (
            "{10^(-frac({1},{3}))*(7 (2^(frac({1},{3}))+5^(frac({1},{3})))^(-1)+frac({3},{2^(frac({1},{3}))-5^(frac({1},{3}))}))}",
            "{-2}",
        ),
        (
            "{(1+4^(frac({1},{3}))+16^(frac({1},{3}))) (1-2 root({3},{4})+root({3},{16}))^0.5}",
            "{3}",
        ),
    ] {
        let parse = |s| to_expr_for_solve(&parse_protocol(s).unwrap()).unwrap();
        let mut s = solve(&parse(text), &Opts::new()).unwrap();
        assert!(s.steps.len() >= 2);
        assert_eq!(
            s.answer,
            Answer::Expr(math_core::canon::canon(&parse(expected)).unwrap())
        );
        assert!(verify(&s).passed());
        s.steps.last_mut().unwrap().after = Expr::int(42);
        assert!(!verify(&s).passed());
    }
}

#[test]
fn radical_quotients_cannot_cancel_zero() {
    let text = "{(4^0.5-2)^(-1)*(root2({3})+1)}";
    let input = to_expr_for_solve(&parse_protocol(text).unwrap()).unwrap();
    assert!(solve(&input, &Opts::new()).is_err());
}

#[test]
fn square_root_reductions_keep_absolute_values_and_poles() {
    for text in [
        "{frac({root2({(x+2)^2-8x})},{root2({x})-2 root2({x})})}",
        "{frac({1},{root2({x^2+4x+4})})+abs({x-2})}",
    ] {
        let input = to_expr_for_solve(&parse_protocol(text).unwrap()).unwrap();
        let mut s = solve(&input, &Opts::new()).unwrap();
        assert!(verify(&s).passed());
        assert!(matches!(&s.answer, Answer::Expr(e) if e.to_string().contains("abs(")));
        s.domain.constraints.clear();
        assert!(!verify(&s).passed());
    }
}

#[test]
fn even_powers_preserve_corners_and_intercepts() {
    let opts = Opts::new().with_analysis_mode(AnalysisMode::FunctionProperties);
    for (text, left, zero) in [
        (
            "{y=root({4},{(x^2+2x+1)^2})+root({4},{(x^2-2x+1)^2})}",
            -1,
            None,
        ),
        (
            "{y=root({6},{(x^3-3x^2+3x-1)^2})-root({6},{(x^2+6x+9)^3})}",
            -3,
            Some(-1),
        ),
        ("{y=abs({x-1})-abs({x+5})}", -5, Some(-2)),
    ] {
        let input = to_expr_for_solve(&parse_protocol(text).unwrap()).unwrap();
        let mut s = solve(&input, &opts).unwrap();
        assert_eq!(s.confidence, Confidence::Proved);
        assert!(verify(&s).passed());
        let Answer::FunctionAnalysis(a) = &mut s.answer else {
            panic!()
        };
        assert_eq!(a.critical_points, [Expr::int(left), Expr::int(1)]);
        assert_eq!(
            a.x_intercepts,
            zero.into_iter().map(Expr::int).collect::<Vec<_>>()
        );
        a.critical_points.pop();
        assert!(!verify(&s).passed());
    }
}

#[test]
fn closed_special_angles_are_coefficients_of_the_original_equation() {
    for (input, x) in [
        (r"{frac({root2({2})},{2})=x*sin({frac({\pi},{4})})}", 1),
        (r"{sin({frac({\pi},{6})})*x=3}", 6),
        (r"{x*cos({frac({\pi},{3})})+1=0}", -2),
        (r"{x*tan({frac({\pi},{4})})=7}", 7),
        (r"{cos({frac({2*\pi},{3})})*(x+1)=-3}", 5),
        (r"{sec({frac({4*\pi},{4})})*(x+1)=-3}", 2),
        (r"{csc({frac({(-1)*\pi},{3})})*(x+1)=(-2)*root2({3})}", 2),
        (r"{cot({frac({5*\pi},{4})})*x=2}", 2),
    ] {
        let p = to_expr_for_solve(&parse_protocol(input).unwrap()).unwrap();
        let mut sol = solve(&p, &Opts::new()).unwrap_or_else(|e| panic!("{input}: {e:?}"));
        assert_eq!(sol.problem, p);
        assert!(verify(&sol).passed(), "{input}");
        assert_eq!(sol.confidence, Confidence::Proved);
        let Answer::RootSet {
            roots,
            completeness,
        } = &mut sol.answer
        else {
            panic!()
        };
        assert_eq!(*completeness, math_core::ast::Completeness::Complete);
        assert_eq!(roots.len(), 1);
        assert_eq!(roots[0].expr, Expr::int(x));
        roots[0].expr = Expr::int(x + 1);
        assert!(!verify(&sol).passed());
    }
    let p = to_expr_for_solve(&parse_protocol(r"{x*tan({frac({\pi},{2})})=7}").unwrap()).unwrap();
    assert!(solve(&p, &Opts::new()).is_err());
}
