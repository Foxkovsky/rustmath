//! A finite grid can falsify a proposed set but cannot prove completeness.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::panic)]
use math_core::ast::{
    Answer, BaseSet, Confidence, Expr, Obligation, RuleId, Step, SymbolId, to_expr,
};
use math_core::parse_protocol;
use math_core::verify::{
    VerificationContext,
    fixtures::{root, root_set, root_set_sound},
    verify_step,
};

fn accepts(
    text: &str,
    rule: &str,
    obligation: Obligation,
    answer: Answer,
    confidence: Confidence,
) -> bool {
    let wrapped;
    let input = if text.starts_with('{') {
        text
    } else {
        wrapped = format!("{{{text}}}");
        &wrapped
    };
    let source = to_expr(&parse_protocol(input).unwrap()).unwrap();
    let vars: Vec<SymbolId> = source.free_symbols().into_iter().collect();
    let var = if vars.len() == 1 { vars.first() } else { None };
    let domain = math_core::verify::fixtures::intrinsic_real(&source);
    let context = VerificationContext::new(&source, var, &vars, &domain, Some(&answer));
    let step = Step::conclusion(
        RuleId::new(rule),
        source.clone(),
        source.clone(),
        obligation,
        confidence,
        vec![],
    );
    verify_step(&context, &step, 0).passed()
}
fn empty(text: &str, rule: &str, confidence: Confidence) -> bool {
    accepts(
        text,
        rule,
        Obligation::NoSolutionProof,
        Answer::NoSolution {
            base_set: BaseSet::Real,
        },
        confidence,
    )
}

#[test]
fn an_even_root_does_not_change_sign() {
    // The argument reaches exactly 4 at x=2 and nowhere else.
    let text = "{log({frac({1},{49})},{7})=log({frac({1},{2})*(frac({1},{2}))^(x^2-4*x+3)+3},{frac({1},{2})})}";
    assert!(!empty(text, "log_eq_exponentiate", Confidence::Numeric));
}

#[test]
fn probing_one_period_misses_tangent_roots() {
    let text = "{(3*sin({x})-1)^2=0}";
    assert!(!empty(
        text,
        "trig_bounded_contradiction",
        Confidence::Numeric
    ));
}

#[test]
fn interpolation_at_three_integers_is_not_a_linearity_proof() {
    // P agrees with x-3 at 0,1,2. P(-1)=0 while P(3) is nonzero.
    let p = "x-3-frac({2},{3})*x*(x-1)*(x-2)";
    let text = format!("{{cos({{{p}}})=1+abs({{{p}}})}}");
    assert!(!empty(
        &text,
        "trig_bounded_contradiction",
        Confidence::Proved
    ));
}

#[test]
fn touching_bounds_need_all_the_zeros_of_the_absolute_value() {
    let text = "{cos({x*(x-2)})=1+abs({x*(x-2)})}";
    assert!(!accepts(
        text,
        "trig_bounded_contradiction",
        Obligation::RootIsolation { degree: 1 },
        root_set(vec![root(Expr::int(0), 1)]),
        Confidence::Proved
    ));
}

fn inconsistent(text: &str) -> bool {
    accepts(
        text,
        "trig_system",
        Obligation::NonlinearSystemProof,
        Answer::NoSolution {
            base_set: BaseSet::Real,
        },
        Confidence::Proved,
    )
}
#[test]
fn nonlinearity_can_vanish_at_all_coefficient_probes() {
    // The cubic vanishes at u=0,1,2. The system holds for x=pi/6, y=0.
    let text = "{system({sin({x})-2+4*sin({x})*(sin({x})-1)*(sin({x})-2)=0},{sin({y})=0})}";
    assert!(!inconsistent(text));
}
#[test]
fn small_determinants_are_not_zero() {
    // x=0, y=10^6. The determinant is 10^-12.
    let text = "{system({sin({x})+y=1000000},{sin({x})+(1+frac({1},{1000000000000}))*y=1000000+frac({1},{1000000})})}";
    assert!(!inconsistent(text));
}

fn log_answer(text: &str, answer: Answer, confidence: Confidence) -> bool {
    accepts(
        text,
        "log_eq_exponentiate",
        Obligation::DomainFilter { discarded: vec![] },
        answer,
        confidence,
    )
}

#[test]
fn isolated_witness_does_not_cover_tangencies_elsewhere() {
    // The arguments are strictly positive. P vanishes at 1 and ±sqrt(2).
    let p = "((x-1)*(x^2-2)^2)";
    let text = format!("log({{{p}^2+{p}+1}},{{2}})=log({{{p}^2-{p}+1}},{{2}})");
    let roots = vec![root(Expr::int(1), 1)];
    assert!(!log_answer(
        &text,
        root_set(roots.clone()),
        Confidence::Numeric
    ));
    assert!(!log_answer(
        &text,
        root_set(roots.clone()),
        Confidence::Proved
    ));
    assert!(log_answer(
        &text,
        root_set_sound(roots),
        Confidence::Numeric
    ));
}

#[test]
fn opening_shared_exponentials_retains_the_original_domain() {
    // x^0=1 where defined. Omitting its guard would add x=0.
    for b in ["3", "frac({1},{3})"] {
        let text = format!("({b})^log({{x^0+1}},{{2}})=({b})^log({{x^2-x+2}},{{2}})");
        let mut roots = vec![root(Expr::int(1), 1)];
        assert!(log_answer(
            &text,
            root_set(roots.clone()),
            Confidence::Proved
        ));
        roots.push(root(Expr::int(0), 1));
        assert!(!log_answer(&text, root_set(roots), Confidence::Proved));
    }
}

#[test]
fn incompatible_log_guards_prove_emptiness() {
    for text in [
        "log({x-2},{2})+log({1-x},{2})=0",
        "log({x-frac({5},{6})},{1-3*abs({x})})<=0",
    ] {
        assert!(empty(text, "ineq_log_domain", Confidence::Proved), "{text}");
    }
}

#[test]
fn exact_affine_relaxations_distinguish_rank_and_unit_boundaries() {
    for (a, b, empty) in [
        ("2*sin({x})+sin({y})=4", "sin({y})=0", true),
        ("2*sin({x})+sin({y})=2", "sin({y})=0", false),
        ("sin({y})+2*sin({x})=2", "sin({x})=0", true),
        ("sin({x})+sin({y})=1", "2*sin({x})+2*sin({y})=3", true),
        ("sin({x})+sin({y})=1", "2*sin({x})+2*sin({y})=2", false),
        ("sin({x})=1", "sin({y})=-1", false),
        ("sin({x})=1", "sin({x})+0*sin({y})=0", true),
        ("sin({x})=0", "y=2", false),
    ] {
        let text = format!("system({{{a}}},{{{b}}})");
        assert_eq!(inconsistent(&text), empty, "{text}");
    }
}

#[test]
fn a_bound_requires_necessary_conditions_for_equality() {
    // At every 2kπ the factor 1-cos(x) vanishes, independently of |x-a|.
    let a = "cos({x})-(1-cos({x}))*abs({x-1})=1";
    assert!(!empty(a, "trig_bounded_contradiction", Confidence::Proved));
    let b = "cos({x})-(1-cos({x}))*abs({x})=1";
    assert!(!accepts(
        b,
        "trig_bounded_extrema_lock",
        Obligation::RootIsolation { degree: 1 },
        root_set(vec![root(Expr::int(0), 1)]),
        Confidence::Proved
    ));
}

#[test]
fn exact_strict_bounds_and_attained_limits() {
    for s in [
        "sin({x})-sin({15*x})*cos({x})=frac({3},{2})",
        "3*sin({x})+4*cos({x})=5+frac({1},{1000000000000})",
        "2^frac({1},{sin({x})})+(frac({1},{2}))^frac({1},{sin({x})})<frac({5},{2})",
        "(root2({9+4*root2({5})}))^frac({1},{sin({x})})+(root2({9-4*root2({5})}))^frac({1},{sin({x})})=frac({17},{4})",
        "2^abs({x})=sin({x^2})",
        "log({frac({1},{3})-abs({x})},{3})=sin({x})",
    ] {
        assert!(
            empty(s, "trig_bounded_contradiction", Confidence::Proved),
            "{s}"
        );
    }
    for s in [
        "3*sin({x})+4*cos({x})=5",
        "2^frac({1},{sin({x})})+(frac({1},{2}))^frac({1},{sin({x})})=frac({5},{2})",
        "2^abs({x})=cos({x})",
        r"log({frac({1},{3})-abs({frac({3*\pi},{2})-x})},{3})=sin({x})",
        r"2^abs({10000000000000000*x-145000000000000000*\pi})=sin({x})",
    ] {
        for conf in [Confidence::Proved, Confidence::Numeric] {
            assert!(!empty(s, "trig_bounded_contradiction", conf), "{s}");
        }
    }
}

#[test]
fn a_forced_point_still_needs_to_satisfy_the_equation() {
    let claim = |s, x| {
        accepts(
            s,
            "trig_bounded_extrema_lock",
            Obligation::RootIsolation { degree: 1 },
            root_set(vec![root(x, 1)]),
            Confidence::Proved,
        )
    };
    let at = parse_protocol(r"{frac({3*\pi},{2})}").unwrap();
    let log = r"log({frac({1},{3})-abs({frac({3*\pi},{2})-x})},{3})=sin({x})";
    assert!(claim(log, to_expr(&at).unwrap()));
    assert!(!claim(log, Expr::int(0)));
    assert!(claim("2^abs({x})=cos({x})", Expr::int(0)));
    assert!(!claim("2^abs({x})=sin({x^2})", Expr::int(0)));
    assert!(!claim("2^abs({x})=cos({x})", Expr::rat(1, 1000000000)));
}

fn complete(text: &str, values: &[&str]) -> bool {
    let roots = values
        .iter()
        .map(|value| {
            let n = parse_protocol(&format!("{{{value}}}")).unwrap();
            root(to_expr(&n).unwrap(), 1)
        })
        .collect();
    accepts(
        text,
        "trig_eq_basic",
        Obligation::RootIsolation { degree: 1 },
        root_set(roots),
        Confidence::Proved,
    )
}

#[test]
fn complementary_angles_need_one_common_formal_scale() {
    // Dividing by π² gives z²+(1/2-z)²=5/36 with z=1/6 and 1/3.
    let text = r"(asin({x}))^2+(acos({x}))^2=frac({5*\pi^2},{36})";
    let half = "frac({1},{2})";
    assert!(complete(text, &[half, "frac({root2({3})},{2})"]));
    assert!(!complete(text, &[half]));
    let text = r"(acot({x}))^2=3*(atan({x}))^2+frac({\pi^2},{36})";
    assert!(complete(text, &["frac({root2({3})},{3})"]));
    // The correction disappears at every scale in {0,1,2,3}, not at π.
    let extra = r"\pi*(\pi-1)*(\pi-2)*(\pi-3)";
    for k in ["asin", "atan"] {
        assert!(!complete(&format!("{k}({{x}})={extra}"), &["0"]));
    }
}

#[test]
fn exact_closed_trig_coefficients_survive_unit_conversion() {
    let text = "system({cos({2*x})+sin({y})=2*cos({deg({30})})},{2*cos({2*x})-sin({y})=sin({deg({540})})})";
    assert!(inconsistent(text));
    let text = r"2*(cos({x}))^2-5*sin({2*x})+frac({6},{\pi})*(acos({cos({frac({22*\pi},{3})})})-asin({-frac({root2({3})},{2})}))=0";
    assert!(empty(text, "trig_eq_no_solution", Confidence::Proved));
}

fn numerical_candidates(text: &str) -> Answer {
    use math_core::{ast::Completeness, solve, verify};
    let problem = to_expr(&parse_protocol(text).unwrap()).unwrap();
    let mut sol = solve(&problem, &math_core::ast::Opts::new()).unwrap();
    assert!(verify(&sol).passed(), "{text}");
    assert_eq!(sol.confidence, Confidence::Numeric, "{text}");
    assert_eq!(
        sol.answer.completeness(),
        Some(Completeness::SoundOnly),
        "{text}"
    );
    let kept = sol.answer.clone();
    match &mut sol.answer {
        Answer::RootSet { completeness, .. }
        | Answer::PeriodicSet { completeness, .. }
        | Answer::SolutionTuples { completeness, .. } => *completeness = Completeness::Complete,
        _ => panic!("missing candidate set"),
    }
    assert!(!verify(&sol).passed(), "accepted an upgrade for {text}");
    kept
}

#[test]
fn periodic_witnesses_survive_intersections_and_images_without_becoming_exhaustive() {
    numerical_candidates("{tan({x+frac({root2({3})},{2})})=1}");
    numerical_candidates(
        r"{system({tan({4 sin({x})})=root2({3})},{x>frac({\pi},{2})},{x<frac({3\pi},{2})})}",
    );
    numerical_candidates(
        "{function({set_builder},{cos({x})},{sin({x})-cos({x})=root2({frac({2},{3})})})}",
    );
}

#[test]
fn radical_zeroes_keep_both_valid_residues() {
    let source = "{root2({cos({3x})})*log({tan({x+frac({root2({3})},{2})})},{4})=0}";
    let Answer::PeriodicSet { families, .. } = numerical_candidates(source) else {
        panic!()
    };
    let pi = Expr::Const(math_core::ast::MathConst::Pi);
    for numerator in [1, 5] {
        let base = Expr::mul(vec![Expr::rat(numerator, 6), pi.clone()]);
        assert!(
            families.iter().any(|f| f.base == base && f.period == pi),
            "{families:#?}"
        );
    }
    let source =
        r"{system({root2({cos({2x})})*cos({y})=0},{2 (sin({x}))^2-cos({2y-frac({\pi},{3})})=0})}";
    let Answer::SolutionTuples { tuples, .. } = numerical_candidates(source) else {
        panic!()
    };
    assert_eq!(tuples.len(), 2);
}

#[test]
fn projected_equal_values_collapse_after_exact_angle_addition() {
    // Let t = x - π/4. Both branches have sin(t) = 1/√3. The second
    // absolute value is |sin(3t)|, so the two arguments multiply to 5/9.
    let values = numerical_candidates(
        r"{function({set_builder},{log({abs({sin({frac({\pi},{4})-x})})},{frac({9},{5})})+log({abs({cos({3x-frac({\pi},{4})})})},{frac({9},{5})})},{sin({x})-cos({x})=root2({frac({2},{3})})})}",
    );
    let Answer::RootSet { roots, .. } = values else {
        panic!()
    };
    assert_eq!(roots.len(), 1, "{roots:?}");
    assert_eq!(roots[0].expr, Expr::int(-1));
}

#[test]
fn exact_linear_relaxation_does_not_conflate_angles_or_divide_equations() {
    for s in [
        "{system({sin({x})=1},{cos({y})=1})}",
        r"{system({sin({\pi*sin({x})})=sin({2*\pi})},{cos({y})=1})}",
        "{system({sin({x})=1},{frac({cos({y})},{1+sin({x})})=0})}",
        "{system({root2({8})*sin({x})+2*cos({y})=root2({8})},{root2({2})*sin({x})+cos({y})=root2({2})})}",
    ] {
        assert!(!inconsistent(s), "{s}");
    }
}

#[test]
fn monotone_graph_factors_are_exhaustive_with_exact_contact_orders() {
    for (atom, first, second) in [("log({x},{2})", 1, 2), ("2^x", 0, 1)] {
        let term = if first == 1 {
            format!("({atom})^2+({atom})*(x-3)")
        } else {
            format!("({atom})^2+({atom})*(x-4)+3-x")
        };
        let roots = vec![root(Expr::int(first), 1), root(Expr::int(second), 1)];
        let equation = format!("{term}=0");
        assert!(
            log_answer(&equation, root_set(roots.clone()), Confidence::Proved),
            "{equation}"
        );
        assert!(!log_answer(
            &equation,
            root_set(roots[1..].to_vec()),
            Confidence::Proved
        ));
        let mut bad = roots;
        bad[0].multiplicity = 2;
        assert!(!log_answer(&equation, root_set(bad), Confidence::Proved));
    }
    let double = "(log({x},{2}))^2+2*(x-1)*log({x},{2})+(x-1)^2=0";
    for k in [1, 2, 3] {
        assert_eq!(
            log_answer(
                double,
                root_set(vec![root(Expr::int(1), k)]),
                Confidence::Proved
            ),
            k == 2
        );
    }
}

#[test]
fn decreasing_curves_and_residual_factors_cannot_lose_solutions() {
    // x+2^(-x)-1 vanishes at -1 and 0, and x-log_2(x)-1 at 1 and 2.
    for (text, pt) in [
        ("x+2^(-x)-1=0", 0),
        ("x-log({x},{2})-1=0", 1),
        ("(x+log({x},{2})-1)*(x-3)=0", 1),
        ("(log({x},{2})+x-1)*(x-1)^2=0", 1),
    ] {
        assert!(
            !log_answer(
                text,
                root_set(vec![root(Expr::int(pt), 1)]),
                Confidence::Proved
            ),
            "{text}"
        );
    }
}
