//! Regression and soundness tests for extended exponential, logarithmic, and radical
//! equations and inequalities.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Confidence, Expr, Opts, SymbolId, to_expr};
use math_core::engine::solve;
use math_core::parser::parse_protocol;
use math_core::verify;

fn parse_p(proto: &str) -> Expr {
    let node =
        parse_protocol(proto).unwrap_or_else(|e| panic!("parse failed for `{proto}`: {e:?}"));
    to_expr(&node).unwrap_or_else(|e| panic!("convert failed for `{proto}`: {e:?}"))
}

fn check_batch(cases: &[(&str, &str)]) {
    let mut failures = Vec::new();
    for &(proto, var) in cases {
        let expr = parse_p(proto);
        match solve(&expr, &Opts::new().with_target_var(SymbolId::new(var))) {
            Ok(sol) => {
                let rep = verify(&sol);
                if !rep.passed() || sol.confidence != Confidence::Proved {
                    failures.push(format!(
                        "{proto}: verify={rep:?} conf={:?} ans={:?}",
                        sol.confidence, sol.answer
                    ));
                }
            }
            Err(e) => failures.push(format!("{proto}: solve_err={e:?}")),
        }
    }
    assert!(
        failures.is_empty(),
        "failures ({}/{}):\n{}",
        failures.len(),
        cases.len(),
        failures.join("\n")
    );
}

#[test]
fn exp_log_equations_coverage() {
    let cases = [
        // sk_7_003, 011, 014, split-zero power-log
        (
            "{root2({3})*3^(1+root2({x}))*(frac({1},{3}))^(frac({x},{2*(1+root2({x}))})) = 81}",
            "x",
        ),
        (
            "{(frac({5},{2}))^(frac({4+root2({9-x})},{root2({9-x})}))*(frac({2},{5}))^(1-root2({9-x})) = 5^10*(frac({1},{10}))^5}",
            "x",
        ),
        ("{root({3},{27^(root2({x}))}) = 3^(x*(root2({x})-4))}", "x"),
        ("{x^(1 + log10({x})) - 100 = 0}", "x"),
        // sk_7_064, 067, 068, 074
        (
            "{log10({root2({6+x})+6}) = frac({2},{log({10},{root2({x})})})}",
            "x",
        ),
        (
            "{frac({log({root2({2*x-7})+1},{5})},{log({root2({2*x-7})+7},{5})}) = frac({1},{2})}",
            "x",
        ),
        (
            "{log({root2({4*x+5})-1},{2}) = frac({1},{2})*log({root2({4*x+5})+11},{2})}",
            "x",
        ),
        (
            "{frac({2 - log10({4}) + log10({frac({3},{25})})},{log10({root2({3*x+1})+4}) - log10({2*x})}) = 1}",
            "x",
        ),
        // sk_7_080, 081, 083, 092, 107
        ("{log10({log10({x})}) + log10({log10({x^3}) - 2}) = 0}", "x"),
        ("{2*log({x-2},{3}) + log({(x-4)^2},{3}) = 0}", "x"),
        ("{log({(x-3)^2},{3}) + log({abs({x-3})},{3}) = 3}", "x"),
        ("{log10({x^2+1}) = 2*log10({x^2+1})^(-1) - 1}", "x"),
        ("{log({3},{1-x}) - log({2},{1-x}) - frac({1},{2}) = 0}", "x"),
        // sk_7_112, 113, 114, 115, 117
        ("{log({9-2^x},{2}) = 10^(log10({3-x}))}", "x"),
        ("{5^(2*(log({2},{5})+x)) - 2 = 5^(x+log({2},{5}))}", "x"),
        ("{4^(log({x},{2})) + x^2 = 8}", "x"),
        ("{x^(log({x^2-1},{x^2})) = 5}", "x"),
        ("{3^(2+log({25},{9})) = 5*9^(frac({2},{x}))}", "x"),
    ];
    check_batch(&cases);
}

#[test]
fn exp_log_negative_tamper_rejected() {
    use math_core::ast::Answer;
    // 1. Forged extraneous root in exp_log_cancel must be rejected by TCB verifier.
    let eq = parse_p("{4^(log({x},{2})) + x^2 = 8}");
    let mut sol = solve(&eq, &Opts::new().with_target_var(SymbolId::new("x"))).unwrap();
    assert!(verify(&sol).passed());
    if let Answer::RootSet { roots, .. } = &mut sol.answer {
        let mut extra = roots[0].clone();
        extra.expr = Expr::int(-2);
        roots.push(extra);
    }
    assert!(!verify(&sol).passed(), "extraneous x=-2 must fail verify");

    // 2. Dropping a valid root from log_atom_subst must fail completeness verification.
    let eq2 = parse_p("{log10({x^2+1}) = 2*log10({x^2+1})^(-1) - 1}");
    let mut sol2 = solve(&eq2, &Opts::new().with_target_var(SymbolId::new("x"))).unwrap();
    assert!(verify(&sol2).passed());
    if let Answer::RootSet { roots, .. } = &mut sol2.answer {
        assert_eq!(roots.len(), 2);
        roots.pop();
    }
    assert!(!verify(&sol2).passed(), "dropping x=-3 must fail verify");

    // 3. Dropping a valid root from checked real-order reduction must fail completeness.
    let eq_direct = parse_p("{root({3},{27^(root2({x}))}) = 3^(x*(root2({x})-4))}");
    let sol_direct = solve(&eq_direct, &Opts::new().with_target_var(SymbolId::new("x"))).unwrap();
    assert!(verify(&sol_direct).passed());
    assert!(matches!(
        &sol_direct.steps.last().unwrap().obligation,
        math_core::ast::Obligation::RealOrder(p)
            if matches!(p.as_ref(), math_core::ast::RealOrderProof::Direct(_))
    ));

    let eq3 = parse_p("{log({(x+2)*(root2({x^2+7})+root2({x^2+2})-5)+x+2},{2}) = log({x+2},{2})}");
    let sol3_orig = solve(&eq3, &Opts::new().with_target_var(SymbolId::new("x"))).unwrap();
    assert!(verify(&sol3_orig).passed());
    assert!(matches!(
        &sol3_orig.steps.last().unwrap().obligation,
        math_core::ast::Obligation::RealOrder(p)
            if matches!(p.as_ref(), math_core::ast::RealOrderProof::Filtered { .. })
    ));
    let mut sol3 = sol3_orig.clone();
    match &mut sol3.answer {
        Answer::RootSet { roots, .. } => {
            assert_eq!(roots.len(), 2);
            roots.pop();
        }
        Answer::IntervalSet { intervals, .. } => {
            assert_eq!(intervals.len(), 2);
            intervals.pop();
        }
        other => panic!("expected 2 roots, got {other:?}"),
    }
    assert!(
        !verify(&sol3).passed(),
        "dropping second root must fail verify"
    );
}

#[test]
fn filtered_real_order_forged_domain_guard_rejected() {
    use math_core::ast::{Answer, Constraint, Endpoint, Obligation, RealOrderProof};
    let eq3 = parse_p("{log({(x+2)*(root2({x^2+7})+root2({x^2+2})-5)+x+2},{2}) = log({x+2},{2})}");
    let sol3_orig = solve(&eq3, &Opts::new().with_target_var(SymbolId::new("x"))).unwrap();
    assert!(verify(&sol3_orig).passed());
    assert!(matches!(
        &sol3_orig.steps.last().unwrap().obligation,
        Obligation::RealOrder(p) if matches!(p.as_ref(), RealOrderProof::Filtered { .. })
    ));
    let Answer::IntervalSet { intervals, .. } = &sol3_orig.answer else {
        panic!("expected IntervalSet, got {:?}", sol3_orig.answer);
    };
    assert_eq!(intervals.len(), 2);
    let mut forged = sol3_orig.clone();
    if let Answer::IntervalSet {
        intervals: ref mut ivs,
        ..
    } = forged.answer
    {
        let dropped = ivs.pop().unwrap();
        let Endpoint::Finite(pt) = dropped.lower().endpoint().clone() else {
            panic!("expected finite point");
        };
        forged.domain.insert(Constraint::non_zero(Expr::add(vec![
            Expr::sym("x"),
            Expr::mul(vec![Expr::int(-1), pt.clone()]),
        ])));
        if let Some(last) = forged.steps.last_mut()
            && let Obligation::RealOrder(ref mut proof) = last.obligation
            && let RealOrderProof::Filtered { discarded, .. } = proof.as_mut()
        {
            discarded.push(pt);
        }
    }
    assert!(
        !verify(&forged).passed(),
        "forged active_domain guard cannot hide a valid root in Filtered"
    );
}

#[test]
fn filtered_real_order_rejects_implication_and_bogus_discarded() {
    use math_core::ast::{Answer, Bound, Constraint, Interval, Obligation, RealOrderProof};
    let eq3 = parse_p("{log({(x+2)*(root2({x^2+7})+root2({x^2+2})-5)+x+2},{2}) = log({x+2},{2})}");
    let sol3_orig = solve(&eq3, &Opts::new().with_target_var(SymbolId::new("x"))).unwrap();
    assert!(verify(&sol3_orig).passed());
    assert!(matches!(
        &sol3_orig.steps.last().unwrap().obligation,
        Obligation::RealOrder(p) if matches!(p.as_ref(), RealOrderProof::Filtered { .. })
    ));

    let mut bogus_disc = sol3_orig.clone();
    if let Some(last) = bogus_disc.steps.last_mut()
        && let Obligation::RealOrder(ref mut proof) = last.obligation
        && let RealOrderProof::Filtered { discarded, .. } = proof.as_mut()
    {
        discarded.push(Expr::int(42));
    }
    assert!(!verify(&bogus_disc).passed());

    let orig = parse_p("{root2({x})=-1}");
    let reduced = parse_p("{x=1}");
    let witness = match &sol3_orig.steps.last().unwrap().obligation {
        Obligation::RealOrder(p) => match p.as_ref() {
            RealOrderProof::Filtered { witness, .. } => witness.clone(),
            _ => panic!("expected Filtered witness"),
        },
        _ => panic!("expected RealOrder"),
    };
    let mut imp_forged = sol3_orig;
    imp_forged.problem = orig.clone();
    imp_forged.domain = math_core::ast::Domain::real();
    imp_forged
        .domain
        .insert(Constraint::non_negative(Expr::sym("x")));
    imp_forged.answer = Answer::IntervalSet {
        var: SymbolId::new("x"),
        intervals: vec![
            Interval::new(Bound::closed(Expr::int(1)), Bound::closed(Expr::int(1))).unwrap(),
        ],
    };
    imp_forged.steps[0].before = orig;
    imp_forged.steps[0].after = reduced.clone();
    imp_forged.steps[0].obligation = Obligation::ImplicationStep;
    let last = imp_forged.steps.last_mut().unwrap();
    last.before = reduced.clone();
    last.after = reduced;
    last.obligation = Obligation::RealOrder(Box::new(RealOrderProof::Filtered {
        witness,
        discarded: Vec::new(),
    }));
    let rep = verify(&imp_forged);
    assert!(
        !rep.passed() && !rep.cross_step_failures.is_empty(),
        "ImplicationStep before RealOrderProof::Filtered must fail cross-step audit: {rep:?}"
    );
}

#[test]
fn sk_8_210_system_verified() {
    let cases = [(
        "system({frac({x^2+4},{x^2-16*x+64}) > 0},{log10({root2({x+7})}) > log10({x-5}) - 2*log10({2})})",
        "x",
    )];
    check_batch(&cases);
}

#[test]
fn exp_log_radical_inequalities_coverage() {
    let cases = [
        // sk_8_064, 079, 080, 083, 088
        (
            "{log({1 + log({x},{frac({1},{9})}) - log({x},{9})},{2}) < 1}",
            "x",
        ),
        (
            "{frac({log({x+1},{frac({3},{10})})},{log({100},{frac({3},{10})}) - log({9},{frac({3},{10})})}) < 1}",
            "x",
        ),
        (
            "{(frac({3},{10}))^(log({log({frac({3*x+6},{x^2+2})},{2})},{frac({1},{3})})) > 1}",
            "x",
        ),
        (
            "{5*(frac({1},{5}))^(log10({x})) > (frac({1},{25}))^(log10({x})^2)}",
            "x",
        ),
        ("{root2({x^(log({root2({x})},{2}))}) > 2}", "x"),
        // sk_8_135, 136, 138, 139, 154, 158, 159
        ("{frac({4},{root2({2-x})}) - root2({2-x}) < 2}", "x"),
        ("{root2({x+3}) < root2({x-1}) + root2({x-2})}", "x"),
        (
            "{root2({frac({1},{x^2}) - frac({3},{4}) - frac({1},{x})}) < frac({1},{2})}",
            "x",
        ),
        ("{(x-3)*root2({x^2+4}) <= x^2 - 9}", "x"),
        ("{log({root2({x+3}) - x},{frac({4},{3})}) > 0}", "x"),
        (
            "{frac({log({root2({4*x+5})-1},{2})},{log({root2({4*x+5})+11},{2})}) > frac({1},{2})}",
            "x",
        ),
        (
            "{frac({log({root2({x+3})-1},{frac({1},{2})})},{log({root2({x+3})+5},{frac({1},{2})})}) < frac({1},{2})}",
            "x",
        ),
    ];
    check_batch(&cases);
}

#[test]
fn exp_log_ineq_negative_tamper_rejected() {
    use math_core::ast::{Answer, Bound, Interval};
    for proto in [
        "{frac({4},{root2({2-x})}) - root2({2-x}) < 2}",
        "{root2({x+3}) < root2({x-1}) + root2({x-2})}",
        "{root2({x^(log({root2({x})},{2}))}) > 2}",
    ] {
        let expr = parse_p(proto);
        let mut sol = solve(&expr, &Opts::new().with_target_var(SymbolId::new("x"))).unwrap();
        assert!(verify(&sol).passed());
        sol.answer = Answer::IntervalSet {
            var: SymbolId::new("x"),
            intervals: vec![Interval::new(Bound::open(Expr::int(0)), Bound::pos_inf()).unwrap()],
        };
        assert!(
            !verify(&sol).passed(),
            "tampered interval for {proto} must fail verify"
        );
    }
}
