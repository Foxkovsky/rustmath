//! Regression coverage for generalized exponential substitution and common-base equations.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Completeness, Confidence, Endpoint, Expr, Opts, SymbolId, to_expr};
use math_core::canon::surd::QuadSurd;
use math_core::engine::solve;
use math_core::parser::parse_protocol;
use math_core::verify;

fn parse_p(proto: &str) -> Expr {
    let node = parse_protocol(proto).unwrap_or_else(|e| panic!("parse failed for {proto}: {e:?}"));
    to_expr(&node).unwrap_or_else(|e| panic!("convert failed for {proto}: {e:?}"))
}

fn assert_proved_roots(proto: &str, expected: &[&str], require_complete: bool) {
    let expr = parse_p(proto);
    let sol = solve(&expr, &Opts::new().with_target_var(SymbolId::new("x")))
        .unwrap_or_else(|e| panic!("solve failed for {proto}: {e:?}"));
    let rep = verify(&sol);
    assert!(
        rep.passed(),
        "verify failed for {proto}: {rep:?}\nsteps={:#?}\nanswer={:?}",
        sol.steps,
        sol.answer
    );
    assert_eq!(sol.confidence, Confidence::Proved, "not proved: {proto}");
    let (root_exprs, completeness): (Vec<Expr>, Completeness) = match &sol.answer {
        Answer::RootSet {
            roots,
            completeness,
        } => (
            roots.iter().map(|r| r.expr.clone()).collect(),
            *completeness,
        ),
        Answer::IntervalSet { intervals, .. } => (
            intervals
                .iter()
                .map(|iv| match (iv.lower().endpoint(), iv.upper().endpoint()) {
                    (Endpoint::Finite(lo), Endpoint::Finite(hi))
                        if iv.lower().is_inclusive() && iv.upper().is_inclusive() && lo == hi =>
                    {
                        lo.clone()
                    }
                    _ => panic!("expected point intervals for {proto}, got {:?}", sol.answer),
                })
                .collect(),
            Completeness::Complete,
        ),
        other => panic!("expected RootSet or point IntervalSet for {proto}, got {other:?}"),
    };
    if require_complete {
        assert_eq!(
            completeness,
            Completeness::Complete,
            "expected Complete for {proto}"
        );
    }
    assert_eq!(
        root_exprs.len(),
        expected.len(),
        "root count mismatch for {proto}: got {root_exprs:?}"
    );
    for exp_str in expected {
        let exp_surd = QuadSurd::try_from_expr(&parse_p(exp_str))
            .expect("expected surd")
            .expect("some surd");
        assert!(
            root_exprs.iter().any(|expr| {
                QuadSurd::try_from_expr(expr).ok().flatten().as_ref() == Some(&exp_surd)
            }),
            "missing expected root {exp_str} in {root_exprs:?} for {proto}"
        );
    }
}

#[test]
fn exp_subst_common_base_and_poly_coverage() {
    // Common-base with radical and log exponents.
    assert_proved_roots(r"{4^root2({x+1})=64*2^root2({x+1})}", &[r"{35}"], true);
    assert_proved_roots(
        r"{root2({2^x*root({3},{4^x})*(frac({1},{8}))^frac({1},{x})})=4*root({3},{2})}",
        &[
            r"{frac({7-root2({94})},{5})}",
            r"{frac({7+root2({94})},{5})}",
        ],
        true,
    );
    assert_proved_roots(r"{2^log({x^2},{3})*5^log({x},{3})=400}", &[r"{9}"], true);

    // Homogeneous and polynomial substitutions in B^{u(x)}.
    assert_proved_roots(
        r"{10^frac({2},{x})+25^frac({1},{x})=frac({17},{4})*50^frac({1},{x})}",
        &[r"{-frac({1},{2})}", r"{frac({1},{2})}"],
        true,
    );
    assert_proved_roots(
        r"{9^(x^2-1)-36*3^(x^2-3)+3=0}",
        &[r"{-root2({2})}", r"{-1}", r"{1}", r"{root2({2})}"],
        true,
    );
    assert_proved_roots(r"{9^root2({x-5})-27=6*3^root2({x-5})}", &[r"{9}"], true);
    assert_proved_roots(
        r"{17*2^root2({x^2-8*x})-8=2*4^root2({x^2-8*x})}",
        &[r"{-1}", r"{9}"],
        true,
    );
    assert_proved_roots(
        r"{frac({2^x+10},{4})=frac({9},{2^(x-2)})}",
        &[r"{3}"],
        false,
    );
    assert_proved_roots(r"{10^(1+x^2)-10^(1-x^2)=99}", &[r"{-1}", r"{1}"], true);
    assert_proved_roots(
        r"{frac({3^root2({-12*x})+3},{4})=3^root2({-3*x})}",
        &[r"{0}", r"{-frac({1},{3})}"],
        true,
    );
}

#[test]
fn logarithmic_substitutions_keep_every_polynomial_preimage() {
    // At the required argument 1/3 the exponential term must equal 1/9.
    // The following polynomials have two simple roots or one repeated root.
    for (p, roots) in [
        ("x^2-13*x+28", vec!["{3}", "{10}"]),
        ("x^2-4*x+2", vec!["{2}"]),
        ("x^2-6", vec!["{-2}", "{2}"]),
        ("x^2-4", vec!["{-root2({2})}", "{root2({2})}"]),
    ] {
        let text = format!("{{log({{3^({p})+frac({{2}},{{9}})}},{{3}})=log({{0.2}},{{5}})}}");
        assert_proved_roots(&text, &roots, true);
    }
    assert_proved_roots("{2^log({x^2},{2})=4}", &["{-2}", "{2}"], true);
    assert_proved_roots(
        "{2^log({x^2},{2})*5^log({x},{3})=4*5^log({x},{3})}",
        &["{2}"],
        true,
    );
    assert_proved_roots(
        "{2^log({x^2},{3})*5^(7*log({x},{3}))=312500}",
        &["{3}"],
        true,
    );
    for (base, rhs, root) in [(2, 20, "{2}"), (3, 400, "{9}"), (5, 8000, "{125}")] {
        let text = format!("{{2^log({{x^2}},{{{base}}})*5^log({{x}},{{{base}}})={rhs}}}");
        assert_proved_roots(&text, &[root], true);
    }
}

#[test]
fn a_true_witness_is_insufficient_for_a_logarithmic_change_of_variable() {
    use math_core::verify::{VerificationContext, verify_step};
    let text = "{log({3^(x^2-13*x+28)+frac({2},{9})},{3})=log({0.2},{5})}";
    let sol = solve(&parse_p(text), &Opts::new()).unwrap();
    let x = SymbolId::new("x");
    let ctx = VerificationContext::new(
        &sol.problem,
        Some(&x),
        std::slice::from_ref(&x),
        &sol.domain,
        Some(&sol.answer),
    );
    let mut step = sol.steps[0].clone();
    assert!(verify_step(&ctx, &step, 0).passed());
    for wrong in ["{x=3}", "{x=10}", "{(x-3)*(x-3)=0}", "{(x-3)*(x-11)=0}"] {
        step.after = parse_p(wrong);
        assert!(!verify_step(&ctx, &step, 0).passed(), "accepted {wrong}");
    }
}

#[test]
fn logarithm_of_a_square_alone_keeps_the_negative_preimage() {
    let source = "{2^log({x^2},{3})=4}";
    assert_proved_roots(source, &["{-3}", "{3}"], true);
    let mut sol = solve(&parse_p(source), &Opts::default()).unwrap();
    let Answer::RootSet { roots, .. } = &mut sol.answer else {
        panic!("expected both preimages");
    };
    roots.retain(|r| r.expr == Expr::int(3));
    assert_eq!(roots.len(), 1);
    assert!(!verify(&sol).passed());
}

#[test]
fn prime_exponents_must_be_proportional_including_the_constant() {
    use math_core::verify::{VerificationContext, verify_step};
    let text = "{2^log({x^2},{3})*5^log({x},{3})=400}";
    let sol = solve(&parse_p(text), &Opts::new()).unwrap();
    let x = SymbolId::new("x");
    let mut step = sol.steps[0].clone();
    for (rhs, ok) in [(400, true), (200, false), (500, false), (80, false)] {
        // Keeping only the exponent at 2 or at 5 would accept a wrong x.
        let problem = parse_p(&text.replace("400", &rhs.to_string()));
        let ctx = VerificationContext::new(
            &problem,
            Some(&x),
            std::slice::from_ref(&x),
            &sol.domain,
            Some(&sol.answer),
        );
        step.before = problem.clone();
        assert_eq!(verify_step(&ctx, &step, 0).passed(), ok, "{rhs}");
    }
}

#[test]
fn injective_logarithms_leave_one_root_for_nonconstant_linear_exponents() {
    for source in [
        "{5^(3*x)=7}",
        "{3^(-2*y)=7}",
        "{3^(frac({x},{14}))=frac({1},{10})}",
        "{3^(2*x+1)=5}",
        "{3^x=5}",
    ] {
        let mut sol = math_core::solve(&parse_p(source), &math_core::Opts::new()).unwrap();
        assert!(math_core::verify(&sol).passed(), "{source}");
        let Answer::RootSet {
            roots,
            completeness,
        } = &mut sol.answer
        else {
            panic!()
        };
        assert_eq!(*completeness, Completeness::Complete, "{source}");
        assert_eq!(roots.len(), 1);
        roots[0].expr = Expr::int(0);
        assert!(
            !math_core::verify(&sol).passed(),
            "forged root for {source}"
        );
    }
}

#[test]
fn collecting_products_before_prime_reduction_preserves_multiplicity() {
    for (f, expected, multiplicity) in [
        ("x^2-1", vec![0], 2),
        ("x^3-1", vec![0], 3),
        ("(x^2-1)^2-1", vec![-1, 1], 2),
    ] {
        // After collection the two sides are 3^(f+1) and 2^(f+1).
        for src in [
            format!("{{4*3^({f})-2*2^({f})=3^({f})}}"),
            format!("{{3^({f})=4*3^({f})-2*2^({f})}}"),
            format!("{{2*3^({f})-2^({f})=2^({f})-3^({f})}}"),
        ] {
            let input = parse_p(&src);
            let mut sol =
                solve(&input, &Opts::default()).unwrap_or_else(|e| panic!("{src}: {e:?}"));
            assert!(verify(&sol).passed(), "{src}");
            let Answer::RootSet {
                roots,
                completeness: Completeness::Complete,
            } = &sol.answer
            else {
                panic!("{src}: {:?}", sol.answer);
            };
            assert_eq!(roots.len(), expected.len(), "{src}");
            for x in &expected {
                assert!(
                    roots
                        .iter()
                        .any(|r| r.expr == Expr::int(*x) && r.multiplicity == multiplicity),
                    "{src}: {roots:?}"
                );
            }
            let mut forged = sol.clone();
            if let Answer::RootSet { roots, .. } = &mut forged.answer {
                roots[0].multiplicity = 1;
            }
            assert!(
                !verify(&forged).passed(),
                "accepted a simple root for {src}"
            );
            let step = sol
                .steps
                .iter_mut()
                .find(|step| {
                    matches!(
                        step.obligation,
                        math_core::ast::Obligation::ApplyInjective { .. }
                    )
                })
                .expect("checked exponential reduction");
            step.after = parse_p("{x=10}");
            assert!(!verify(&sol).passed(), "{src}");
        }
    }
}

#[test]
fn proportional_exponents_need_no_expanded_base() {
    for (input, expected) in [
        ("{129140163*2^x=131072*3^x}", "{17}"),
        ("{2^log({x},{2})*4^x=2*2^(2*x)}", "{2}"),
        ("{2^(x-1)*3^(frac({-37*(x-1)},{29}))=1}", "{1}"),
        ("{2^(x^2-6*x+9)=5^(137*(x^2-6*x+9))}", "{3}"),
        ("{2^x*3^(frac({1},{x-1}))=4*3^(frac({1},{x-1}))}", "{2}"),
        (
            "{2^x*3^(frac({1},{x-1}))=2^(x^2)*3^(frac({1},{x-1}))}",
            "{0}",
        ),
    ] {
        assert_proved_roots(input, &[expected], true);
    }
}

#[test]
fn cancelled_exponents_do_not_authorize_a_root_at_a_pole() {
    for input in [
        "{2^(x-1)*3^(frac({1},{x-1}))=3^(frac({1},{x-1}))}",
        "{2^x*3^(frac({1},{x-1}))=2*3^(frac({1},{x-1}))}",
        "{2^x*3^(frac({1},{x-1}))=2*9^(frac({1},{2*x-2}))}",
        "{2^(frac({(x-1)^5},{x-1}))*3^((x-1)^4)=1}",
    ] {
        let problem = parse_p(input);
        let sol = solve(&problem, &Opts::default()).unwrap_or_else(|e| panic!("{input}: {e:?}"));
        assert!(verify(&sol).passed(), "{input}");
        assert!(matches!(sol.answer, Answer::NoSolution { .. }), "{input}");
        let mut forged = sol;
        forged.problem = parse_p("{2^x*3^(frac({1},{x-1}))=4*3^(frac({1},{x-1}))}");
        assert!(!verify(&forged).passed(), "{input}");
    }
}

#[test]
fn empty_power_claims_only_exclude_intrinsic_poles() {
    use math_core::ast::{Constraint, Domain, Obligation};
    use math_core::verify::{VerificationContext, verify_step};
    let text = "{2^(x-1)*3^(frac({1},{x-1}))=3^(frac({1},{x-1}))}";
    let sol = solve(&parse_p(text), &Opts::default()).unwrap();
    let mut step = sol
        .steps
        .iter()
        .find(|s| matches!(s.obligation, Obligation::NoSolutionProof))
        .expect("empty set proof")
        .clone();
    let x = SymbolId::new("x");
    for (input, valid) in [
        (text, true),
        ("{2^(frac({(x-1)^4},{x-1}))=1}", true),
        ("{2^(frac({(x-1)^4*(x-2)},{x-1}))=1}", false),
        ("{2*3^x=1}", false),
        ("{4^x=2^(2*x)}", false),
        ("{2^x-2^x+3^x-1=0}", false),
        ("{2^x=1}", false),
    ] {
        let problem = parse_p(input);
        let mut domain = Domain::real();
        if !valid {
            domain
                .constraints
                .insert(Constraint::NonZero(Expr::Symbol(x.clone())));
        }
        let ctx = VerificationContext::new(
            &problem,
            Some(&x),
            std::slice::from_ref(&x),
            &domain,
            Some(&sol.answer),
        );
        step.before = problem.clone();
        step.after = problem.clone();
        assert_eq!(verify_step(&ctx, &step, 0).passed(), valid, "{input}");
    }
}
