//! Extrema must account for complete phase families on any closed interval.
use super::{Answer, Expr, Result, Solution, parse, solve, verify};
use math_core::{Confidence, Domain, MethodId, Obligation, RuleId, Step};

fn task(kind: &str, lo: &str, hi: &str, f: &str) -> String {
    "{function({opt_KIND},{function({set_in},{x},{function({interval_cc},{LO},{HI})})},{OBJ})}"
        .replace("KIND", kind)
        .replace("LO", lo)
        .replace("HI", hi)
        .replace("OBJ", f)
}

fn legacy(problem: &str, answer: &str, argument: &str) -> Result<Solution> {
    let p = parse(problem)?;
    let v = parse(&format!("{{{answer}}}"))?;
    let arg = parse(&format!("{{{argument}}}"))?;
    let step = Step::transform(
        RuleId::new("opt_extremum_cert"),
        p.clone(),
        v.clone(),
        Obligation::ExprIdentity,
        Confidence::Proved,
        vec![arg],
    );
    let mut trace = solve("{2+2}")?;
    trace.problem = p;
    trace.method = MethodId::FunctionAnalyze;
    trace.target_vars.clear();
    trace.steps = vec![step];
    trace.answer = Answer::Expr(v);
    trace.domain = Domain::real();
    trace.confidence = Confidence::Proved;
    trace.alternatives.clear();
    Ok(trace)
}

const SIN: &str = "(sin({x}))^2";

#[test]
fn a_grid_of_whole_turns_misses_every_peak() -> Result {
    let s = legacy(&task("max", r"10*\pi", r"50*\pi", SIN), "0", r"10*\pi")?;
    let r = verify(&s);
    assert!(!r.passed(), "accepted a false upper bound: {r:?}");
    Ok(())
}

#[test]
fn a_minimizer_does_not_certify_uniqueness() -> Result {
    let s = legacy(
        &task("argmin", r"10*\pi", r"frac({45*\pi},{4})", SIN),
        r"10*\pi",
        "0",
    )?;
    assert!(!verify(&s).passed(), "missed the second minimizer at 11π");
    Ok(())
}

#[test]
fn long_intervals_can_be_certified_exactly() -> Result {
    for (f, mode, expected) in [(SIN, "max", 1), ("(cos({x}))^2", "min", 0)] {
        let q = task(mode, r"10*\pi", r"50*\pi", f);
        let s = solve(&q)?;
        assert_eq!(s.answer, Answer::Expr(Expr::int(expected)));
    }
    Ok(())
}

#[test]
fn the_whole_real_line_requires_periodic_arguments() -> Result {
    let s = legacy("{function({opt_argmin},{x},{(sin({x}))^2})}", "0", "0")?;
    assert!(
        !verify(&s).passed(),
        "0 is only one of the integer multiples of π"
    );
    Ok(())
}

#[test]
fn a_global_extremum_requires_a_witness_in_the_given_interval() -> Result {
    let s = legacy(
        &task(
            "min",
            r"frac({\pi},{6})",
            r"frac({\pi},{4})",
            "abs({sin({x})})+abs({cos({x})})",
        ),
        "1",
        "0",
    )?;
    assert!(
        !verify(&s).passed(),
        "the proposed minimizer is outside the interval"
    );
    Ok(())
}

#[test]
fn stationary_endpoints_are_counted_once_and_missing_turns_are_rejected() -> Result {
    let q = task("argmin", "0", r"2*\pi", SIN);
    let s = solve(&q)?;
    let Answer::RootSet { roots, .. } = &s.answer else {
        return Err(format!("{:?}", s.answer));
    };
    assert_eq!(roots.len(), 3);
    for mode in 0..3 {
        let mut bad = s.clone();
        let Answer::RootSet { roots, .. } = &mut bad.answer else {
            return Err("missing set".into());
        };
        match mode {
            0 => {
                roots.remove(1);
            }
            1 => roots[1] = roots[2].clone(),
            _ => roots[1].expr = Expr::int(3),
        }
        assert!(!verify(&bad).passed());
    }
    Ok(())
}

#[test]
fn a_horizontal_asymptote_cannot_be_an_optimizer() -> Result {
    let problem = "{function({opt_min},{x},{root2({x^2+4})+x})}";
    let s = legacy(problem, "0", "-100000")?;
    assert!(!verify(&s).passed());
    Ok(())
}

#[test]
fn a_positive_radical_fixes_the_sign_of_the_attained_value() -> Result {
    let q = "{function({opt_min},{x},{2*root2({x^2+1})+x})}";
    let s = solve(q)?;
    let w = r"-frac({root2({3})},{3})";
    let good = legacy(q, "root2({3})", w)?;
    assert!(verify(&good).passed());
    for x in ["0", "-root2({3})", "3", "frac({0},{0})"] {
        assert!(!verify(&legacy(q, x, w)?).passed(), "accepted {x} for {q}");
    }
    assert!(verify(&s).passed());
    Ok(())
}

#[test]
fn an_extremum_is_never_attained_at_a_hole() -> Result {
    for (f, v) in [
        ("root2({x^0})+x^2", "1"),
        ("(x*x^0)^2", "0"),
        ("root2({x^2*x^0})", "0"),
        ("0*root2({x^0})+x^2", "0"),
        ("frac({x^2},{x})^2", "0"),
    ] {
        let q = task("min", "-1", "1", f);
        let mut bad = legacy(&q, v, "0")?;
        bad.domain
            .constraints
            .insert(math_core::Constraint::NonZero(parse("{x}")?));
        assert!(!verify(&bad).passed(), "accepted {f} at zero");
        assert!(solve(&q).is_err(), "an open bound is not attained for {f}");
    }
    Ok(())
}

#[test]
fn exclusions_cannot_be_thrown_away() -> Result {
    let source = "{function({opt_min},{function({set_in},{x},{function({set_diff},{function({set_R},{0})},{function({set_list},{0},{1})})})},{abs({sin({x})})+abs({cos({x})})})}";
    assert!(!verify(&legacy(source, "1", "0")?).passed());
    assert!(verify(&legacy(source, "1", r"\pi")?).passed());
    Ok(())
}

#[test]
fn the_number_of_periods_does_not_limit_value_queries() -> Result {
    let left = r"-2305843009213693952*\pi";
    let right = r"2305843009213693952*\pi";
    for (mode, expected) in [("min", -1), ("max", 1)] {
        let q = task(mode, left, right, "sin({x})");
        assert_eq!(solve(&q)?.answer, Answer::Expr(Expr::int(expected)));
    }
    let q = task("argmin", left, right, "sin({x})");
    assert!(!verify(&legacy(&q, r"-frac({\pi},{2})", "-1")?).passed());
    Ok(())
}

#[test]
fn a_large_drift_can_be_cancelled_before_comparing_values() -> Result {
    let q = task(
        "argmin",
        r"-1000000*\pi",
        r"1000000*\pi",
        "frac({root2({2})},{2})*x+cos({x})",
    );
    let s = solve(&q)?;
    let mut m = s.clone();
    for step in &mut m.steps {
        step.after = parse(r"{-1000000*\pi}")?;
        m.answer = Answer::Expr(step.after.clone());
    }
    assert!(!verify(&m).passed());
    let expected = r"frac({-3999997*\pi},{4})";
    let value = r"frac({-3999997*root2({2})*\pi},{8})-frac({root2({2})},{2})";
    assert!(verify(&legacy(&q, expected, value)?).passed());
    Ok(())
}

fn by_roots(binder: &str, cond: &str) -> String {
    "{function({opt_min},{function({set_builder},{function({set_in},{VAR},{function({set_R},{0})})},{COND})})}"
        .replace("VAR",binder).replace("COND",cond)
}

#[test]
fn the_optimized_variable_must_be_the_solved_one() -> Result {
    let s = solve(&by_roots("x", "x^2=4"))?;
    assert_eq!(s.answer, Answer::Expr(Expr::int(-2)));
    super::reject_substitution(&s, &by_roots("y", "x^2=4"))
}

#[test]
fn unknown_root_filters_cannot_be_treated_as_false() -> Result {
    // At 2 the extra row is identically true. At −2 its truth depends on b.
    let q = by_roots("x", "system({x^2=4},{(x-2)*b=0})");
    assert!(
        solve(&q).is_err(),
        "an unresolved filter is not a proof of exclusion"
    );
    Ok(())
}

fn exp_opt(kind: &str, expr: &str) -> String {
    "{function({opt_KIND},{x},{OBJ})}"
        .replace("KIND", kind)
        .replace("OBJ", expr)
}

#[test]
fn positive_scaling_of_an_exponential_quotient_preserves_its_optimizer() -> Result {
    // At t=(2/3)^x the quotient is 1/((t−1/2)^2+3/4).
    for k in [1, 5, 13, 35] {
        let f = format!(
            "frac({{{}^x}},{{{}^x-{}^x+{}^x}})",
            9 * k,
            4 * k,
            6 * k,
            9 * k
        );
        let s = solve(&exp_opt("max", &f))?;
        assert_eq!(s.answer, Answer::Expr(Expr::rat(4, 3)));
        let arg = solve(&exp_opt("argmax", &f))?;
        assert!(verify(&arg).passed());
        let mut bad = s.clone();
        bad.steps[0].args[0] = Expr::int(0);
        assert!(!verify(&bad).passed());
    }
    Ok(())
}

#[test]
fn a_common_exponential_factor_must_be_positive_before_cancellation() -> Result {
    let f = "frac({9^x},{4^x-6^x+9^x})";
    let s = solve(&exp_opt("max", f))?;
    for g in [
        "frac({10^x},{4^x-6^x+9^x})",
        "frac({9^x*(2*2^x-3^x)},{(4^x-6^x+9^x)*(2*2^x-3^x)})",
        "frac({9^x},{4^x-6^x+9^x})*(2*2^x-3^x)^0",
        "frac({9^x},{4^x-6^x+9^x})+0*frac({1},{2*2^x-3^x})",
    ] {
        let changed = exp_opt("max", g);
        super::reject_substitution(&s, &changed)?;
        assert!(
            solve(&changed).is_err(),
            "an excluded point or a second independent base was ignored: {g}"
        );
    }
    Ok(())
}

#[test]
fn the_large_base_order_is_determined_symbolically() -> Result {
    let q = "{function({opt_min},{function({set_list},{log({1000001},{1000000})},{log({1000002},{1000001})})})}";
    let mut s = solve(q)?;
    assert_eq!(s.answer, Answer::Expr(parse("{log({1000002},{1000001})}")?));
    let bad = parse("{log({1000001},{1000000})}")?;
    s.answer = Answer::Expr(bad.clone());
    s.steps[0].after = bad;
    assert!(!verify(&s).passed());
    Ok(())
}
