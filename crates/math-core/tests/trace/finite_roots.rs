//! Complete finite answers must bind each distinct root and its multiplicity.
use super::{reject, solve, solved};
use math_core::{Answer, Completeness, Constraint, Expr, Opts, Solution};

#[test]
fn finite_answers_bind_every_root_and_its_multiplicity() {
    for (raw, values) in [
        ("{sin({5 acot({x})})=1}", 3),
        ("{function({divides},{x-5},{7x^2-5x+k})}", 1),
    ] {
        assert_finite_binding(&solve(raw, &Opts::new()), values);
    }
}

#[test]
fn logarithmic_roots_bind_the_domain_and_both_simple_factors() {
    // (t + 2)(t + x - 3) = 0 for t = log_2(x). The second factor is
    // strictly increasing on x > 0 and vanishes at x = 2.
    let sol = solved("{(log({x},{2}))^2+(x-1) log({x},{2})=6-2x}", &Opts::new());
    let Answer::RootSet {
        roots,
        completeness,
        ..
    } = &sol.answer
    else {
        panic!("expected logarithmic roots")
    };
    assert_eq!(*completeness, Completeness::Complete);
    assert_eq!(roots.len(), 2);
    for value in [Expr::rat(1, 4), Expr::int(2)] {
        assert!(roots.iter().any(|r| r.expr == value && r.multiplicity == 1));
    }
    assert!(
        sol.domain
            .constraints
            .contains(&Constraint::positive(Expr::sym("x")))
    );
    reject(&sol, |bad| bad.domain.constraints.clear());
    for index in 0..roots.len() {
        reject(&sol, |bad| {
            let Answer::RootSet { roots, .. } = &mut bad.answer else {
                panic!("expected roots")
            };
            roots[index].multiplicity = 2;
        });
    }
    assert_finite_binding(&sol, 2);
}

fn assert_finite_binding(sol: &Solution, values: usize) {
    assert!(matches!(&sol.answer, Answer::RootSet { roots, .. } if roots.len() == values));
    for mode in ["wrong value", "multiplicity", "incomplete", "drop"] {
        reject(sol, |bad| {
            let Answer::RootSet {
                roots,
                completeness,
            } = &mut bad.answer
            else {
                panic!("expected roots")
            };
            match mode {
                "wrong value" => roots[0].expr = Expr::int(91),
                "multiplicity" => roots[0].multiplicity = 0,
                "incomplete" => *completeness = Completeness::SoundOnly,
                _ => {
                    roots.pop();
                }
            }
        });
    }
}
