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

#[test]
fn iterated_rejects_spoofed_constant_and_excessive_expansion() {
    let factor = expr("{a+1}");
    for (case, forged) in [
        (0, Expr::mul(vec![Expr::rat(1, 6), Expr::sym("\u{1}pi")])),
        (3, Expr::mul(vec![factor; 48])),
    ] {
        let mut s = solved(CASES[case].0);
        s.steps.last_mut().unwrap().after = forged.clone();
        s.answer = Answer::Expr(forged);
        assert!(!verify(&s).passed());
    }
}

#[test]
fn weighted_slice_requires_supported_endpoints() {
    let input = "{integral_def({0},{1},{integral_def({0},{2},{integral_def({0},{root2({2*y})},{1},{z})},{y})},{x})}";
    assert_eq!(solved(input).answer, Answer::Expr(Expr::rat(8, 3)));
    for unsupported in [
        input.replace("{0},{2}", "{1},{2}"),
        input.replace("{2}", "{2*x}").replace("{2*y}", "{2*x*y}"),
    ] {
        assert!(matches!(
            solve(&expr(&unsupported), &Opts::new()),
            Err(math_core::Unsupported::OutOfScope(_))
        ));
    }
}

const PATTERNS: [&str; 6] = [
    r"{integral({x*root2({a*x+b})},{x})}",
    r"{integral({(sec({x}))^2*root2({(tan({x}))^3})},{x})}",
    r"{integral({(frac({sec({x})},{1+tan({x})}))^2},{x})}",
    r"{integral({(tan({x})+cot({x}))^2},{x})}",
    r"{integral({root({3},{x^2-2*x+1})},{x})}",
    r"{integral({frac({1},{sec({x})})},{x})}",
];
const LIMITS: [&str; 3] = [
    r"{lim({x},{+\infty},{frac({7*x-4},{root2({x^3+5})})})}",
    r"{lim({x},{+\infty},{frac({3*x-4},{root({3},{x^2-1})})})}",
    r"{lim({x},{+\infty},{frac({2*x+1},{root({3},{x^3-2})})})}",
];
#[test]
fn indefinite_integral_patterns_prove_every_step() {
    for (index, input) in PATTERNS.iter().enumerate() {
        let mut s = solved(input);
        assert!(s.steps.len() >= if index < 3 { 3 } else { 2 }, "{input}");
        let Answer::Antiderivative { expr, .. } = &mut s.answer else {
            panic!()
        };
        *expr = Expr::int(42);
        s.steps.last_mut().unwrap().after = expr.clone();
        assert!(!verify(&s).passed(), "{input}");
    }
}
#[test]
fn changes_of_variable_preserve_real_domains() {
    for input in PATTERNS {
        let mut s = solved(input);
        if input == PATTERNS[4] {
            assert!(s.domain.constraints.is_empty());
        } else {
            assert!(!s.domain.constraints.is_empty());
            s.domain.constraints.clear();
            assert!(!verify(&s).passed(), "{input}");
        }
    }
}

#[test]
fn signed_fractional_growth() {
    use math_core::DivergenceKind::{NegInfinity, PosInfinity};
    for (i, expected) in [
        (0, Answer::Expr(Expr::int(0))),
        (1, Answer::Diverges { kind: PosInfinity }),
        (2, Answer::Expr(Expr::int(2))),
    ] {
        let mut s = solved(LIMITS[i]);
        assert_eq!(s.answer, expected);
        assert!(s.steps.len() >= 2);
        let Expr::Limit { body, .. } = &mut s.steps[0].after else {
            panic!()
        };
        **body = Expr::int(5);
        s.steps[1].before = s.steps[0].after.clone();
        assert!(!verify(&s).passed());
    }
    let negative = |i: usize| LIMITS[i].replace(r"+\infty", r"-\infty");
    assert!(solve(&expr(&negative(0)), &Opts::new()).is_err());
    let mut s = solved(&negative(1));
    assert_eq!(s.answer, Answer::Diverges { kind: NegInfinity });
    s.answer = Answer::Diverges { kind: PosInfinity };
    s.steps.last_mut().unwrap().after = Expr::infinity();
    assert!(!verify(&s).passed());
    assert_eq!(solved(&negative(2)).answer, Answer::Expr(Expr::int(2)));
}

#[test]
fn fractional_growth_checks_every_numerator_factor() {
    use math_core::DivergenceKind::{NegInfinity, PosInfinity};
    let plus = LIMITS[1].replace("3*x-4", "2*x");
    let minus = plus.replace(r"+\infty", r"-\infty");
    for (input, kind) in [
        (plus.clone(), PosInfinity),
        (minus, NegInfinity),
        (plus.replace("x^2-1", "1-x^2"), NegInfinity),
        (plus.replace("2*x", "-x*(x+1)"), NegInfinity),
    ] {
        let s = solved(&input);
        assert!(s.steps.len() >= 2);
        assert_eq!(s.answer, Answer::Diverges { kind });
    }
    let input = LIMITS[2].replace("2*x+1", "2*x");
    let mut s = solved(&input);
    assert_eq!(s.answer, Answer::Expr(Expr::int(2)));
    let forged = solved(&input.replace("2*x", "3*x"));
    s.steps[0].after = forged.steps[0].after.clone();
    s.steps[1].before = s.steps[0].after.clone();
    assert!(!verify(&s).passed());
}

#[test]
fn real_radicals_do_not_certify_complex_branches() {
    for input in [PATTERNS[1], PATTERNS[4], LIMITS[0], LIMITS[1], LIMITS[2]] {
        let mut s = solved(input);
        s.domain.base_set = math_core::BaseSet::Complex;
        assert!(!verify(&s).passed(), "{input}");
    }
}

#[test]
fn fractional_growth_requires_defined_polynomials() {
    assert_eq!(
        solved(&LIMITS[1].replace("3*x-4", "3*x+x^0")).answer,
        Answer::Diverges {
            kind: math_core::DivergenceKind::PosInfinity
        }
    );
    let mut s = solved(LIMITS[1]);
    let input = LIMITS[1].replace("3*x-4", "3*x-4+(x-x)^0");
    s.problem = expr(&input);
    let mut last = s.steps.pop().unwrap();
    last.before = s.problem.clone();
    s.steps = vec![last];
    assert!(!verify(&s).passed());
}

#[test]
fn odd_root_requires_a_defined_square() {
    let mut s = solved(PATTERNS[4]);
    s.problem = expr(&PATTERNS[4].replace("+1", "+(x-x)^0"));
    let mut last = s.steps.pop().unwrap();
    last.before = s.problem.clone();
    s.steps = vec![last];
    assert!(!verify(&s).passed());
}
