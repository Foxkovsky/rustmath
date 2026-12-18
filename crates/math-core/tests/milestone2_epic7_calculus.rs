#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
use math_core::{
    Answer, Confidence, Expr, Opts, Solution, canon, parse_protocol, solve, to_expr, verify,
};
fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}
fn solved(input: &str) -> Solution {
    let s = solve(&expr(input), &Opts::new()).unwrap_or_else(|e| panic!("{input}: {e:?}"));
    assert!(verify(&s).passed());
    assert_eq!(s.confidence, Confidence::Proved);
    s
}
const CASES: [(&str, &str); 5] = [
    (
        r"{integral_def({0},{2},{integral_def({x},{x*root2({3})},{frac({x},{x^2+y^2})},{y})},{x})}",
        r"{pi/6}",
    ),
    (
        r"{integral_def({0},{1},{integral_def({0},{x},{integral_def({0},{root2({x^2+y^2})},{z},{z})},{y})},{x})}",
        r"{1/6}",
    ),
    (
        r"{integral_def({0},{3},{integral_def({0},{2*x},{integral_def({0},{root2({x*y})},{z},{z})},{y})},{x})}",
        r"{81/4}",
    ),
    (
        r"{integral_def({0},{a},{integral_def({0},{root2({a*x})},{integral_def({a-x},{2*(a-x)},{1},{z})},{y})},{x})}",
        r"{4*a^3/15}",
    ),
    (
        r"{integral_def({0},{a},{integral_def({0},{root2({a^2-x^2})},{\e^(x^2+y^2)},{y})},{x})}",
        r"{pi/4*(\e^(a^2)-1)}",
    ),
];
#[test]
fn iterated_ftc_steps_and_values() {
    for (input, expected) in CASES {
        let mut s = solved(input);
        assert_eq!(s.problem, expr(input));
        let Answer::Expr(value) = &s.answer else {
            panic!()
        };
        assert_eq!(canon(value).unwrap(), canon(&expr(expected)).unwrap());
        let levels = input.matches("integral_def").count();
        assert!(s.steps.len() >= 2 * levels);
        assert_eq!(
            s.steps
                .iter()
                .filter(|s| matches!(s.detail, Some(math_core::StepDetail::SubProof(_))))
                .count(),
            levels
        );
        let wrong = Expr::add(vec![value.clone(), Expr::int(1)]);
        s.steps.last_mut().unwrap().after = wrong.clone();
        s.answer = Answer::Expr(wrong);
        assert!(!verify(&s).passed());
    }
}

#[test]
fn iterated_requires_justified_domain() {
    for (input, _) in &CASES[3..] {
        let mut s = solved(input);
        assert_eq!(s.domain.constraints.len(), 1);
        assert!(
            s.domain
                .constraints
                .contains(&math_core::Constraint::Positive(Expr::sym("a")))
        );
        s.domain.constraints.clear();
        assert!(!verify(&s).passed());
    }
    let mut s = solved(CASES[0].0);
    s.domain.base_set = math_core::BaseSet::Complex;
    assert!(!verify(&s).passed());
    for input in [
        CASES[1].0.replace("x^2+y^2", "x^2-2*y^2"),
        CASES[2].0.replace("x*y", "-x*y"),
        CASES[0].0.replace("x^2+y^2", "x^2-y^2"),
        CASES[3].0.replace("a*x", "a*y"),
        CASES[4].0.replace("a^2-x^2", "a^2+x^2"),
        CASES[4].0.replace("{a}", "{-1}"),
        CASES[4].0.replace("x^2+y^2", "x^2-y^2"),
    ] {
        assert!(solve(&expr(&input), &Opts::new()).is_err(), "{input}");
    }
}

#[test]
fn polar_checks_jacobian_and_transformed_region() {
    let mut s = solved(CASES[4].0);
    s.steps[0].args[2] = Expr::int(1);
    assert!(!verify(&s).passed());
    let mut s = solved(CASES[4].0);
    let Expr::Integral {
        bounds: Some((_, upper)),
        ..
    } = &mut s.steps[0].after
    else {
        panic!()
    };
    **upper = expr("{pi}");
    s.steps[1].before = s.steps[0].after.clone();
    assert!(!verify(&s).passed());
}

#[test]
fn iterated_regions_generalize_over_dimensions_and_scales() {
    for (input, expected) in [
        (
            "{integral_def({0},{2},{integral_def({0},{3*u},{u*v},{v})},{u})}",
            "{18}",
        ),
        (
            "{integral_def({0},{4},{integral_def({0},{u},{frac({u},{u^2+v^2})},{v})},{u})}",
            "{pi}",
        ),
        (
            "{integral_def({0},{b},{integral_def({0},{u},{integral_def({0},{v},{1},{w})},{v})},{u})}",
            "{b^3/6}",
        ),
        (
            r"{integral_def({0},{2},{integral_def({0},{root2({4-u^2})},{\e^(u^2+v^2)},{v})},{u})}",
            r"{pi/4*(\e^4-1)}",
        ),
    ] {
        let s = solved(input);
        let Answer::Expr(value) = s.answer else {
            panic!()
        };
        assert_eq!(canon(&value).unwrap(), canon(&expr(expected)).unwrap());
    }
}

#[test]
fn iterated_rejects_unjustified_steps_and_excessive_powers() {
    let mut s = solved(CASES[0].0);
    let Some(math_core::StepDetail::SubProof(p)) = &mut s.steps[0].detail else {
        panic!()
    };
    p.domain
        .insert(math_core::Constraint::Positive(Expr::sym("y")));
    assert!(!verify(&s).passed());
    let mut s = solved(CASES[2].0);
    s.steps[1].after = expr("{integral_def({0},{3},{integral_def({0},{2*x},{x*y},{y})},{x})}");
    s.steps[2].before = s.steps[1].after.clone();
    assert!(!verify(&s).passed());
    let input = expr("{integral_def({0},{1},{integral_def({0},{x},{(x+y)^1000000},{y})},{x})}");
    assert!(matches!(
        solve(&input, &Opts::new()),
        Err(math_core::Unsupported::OutOfScope(_))
    ));
}
