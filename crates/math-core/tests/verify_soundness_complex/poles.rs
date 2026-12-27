//! Canceled denominators and zero powers remain part of the original domain.
use super::{
    Answer, BaseSet, Constraint, Domain, Expr, Obligation, Opts, parse_solve, root, root_set,
    solve, verify,
};
use math_core::ast::Solution;

fn solved(source: &str) -> Solution {
    let input = parse_solve(source);
    let s = solve(&input, &Opts::new().with_allow_complex(true))
        .unwrap_or_else(|e| panic!("{source}: {e:?}"));
    assert_eq!(s.domain.base_set, BaseSet::Complex);
    assert!(verify(&s).passed(), "{source}");
    s
}

#[test]
fn original_poles_remove_every_multiplicity() {
    for source in [
        "{(x-1)^3/(x-1)=0}",
        "{(x^2+1)^3/(x^2+1)=0}",
        "{1/(1/(x-1))=0}",
        "{(x-1)^0*(x-1)=0}",
        "{(x^2+1)^0*(x^2+1)=0}",
    ] {
        let mut sol = solved(source);
        assert!(matches!(
            sol.answer,
            Answer::NoSolution {
                base_set: BaseSet::Complex
            }
        ));
        sol.domain.constraints.clear();
        assert!(!verify(&sol).passed(), "missing pole in {source}");
    }
}

#[test]
fn multiplicities_are_checked_after_saturating_by_the_original_poles() {
    let sol = solved("{(x^2+1)^3*(x+2)^2/(x^2+1)=0}");
    assert_eq!(sol.answer, root_set(vec![root(Expr::int(-2), 2)]));
    for roots in [
        vec![root(Expr::int(-2), 0)],
        vec![root(Expr::int(-2), 1)],
        vec![root(Expr::int(-2), 3)],
        vec![root(Expr::int(-2), 1), root(Expr::int(-2), 1)],
        vec![root(Expr::int(-2), 2), root(Expr::int(0), 0)],
    ] {
        let mut bad = sol.clone();
        bad.answer = root_set(roots);
        assert!(!verify(&bad).passed());
    }
    let mut bad = sol.clone();
    bad.domain.insert(Constraint::non_zero(Expr::sym("x")));
    assert!(!verify(&bad).passed(), "spurious restriction x != 0");
}

#[test]
fn only_excluded_candidates_may_be_discarded() {
    // At 3 the denominator vanishes, but only 1 is a candidate.
    let sol = solved("{(x-1)^2*(x+2)/((x-1)*(x-3))=0}");
    assert_eq!(sol.answer, root_set(vec![root(Expr::int(-2), 1)]));
    assert!(matches!(&sol.steps.last().unwrap().obligation,
        Obligation::DomainFilter { discarded } if discarded == &[Expr::int(1)]));
    for values in [vec![1, 1], vec![7], vec![-2], vec![3], vec![1, 3], vec![]] {
        let mut bad = sol.clone();
        bad.steps.last_mut().unwrap().obligation = Obligation::DomainFilter {
            discarded: values.iter().copied().map(Expr::int).collect(),
        };
        assert!(
            !verify(&bad).passed(),
            "invented or omitted candidates {values:?}"
        );
    }
    let mut bad = sol.clone();
    bad.steps.last_mut().unwrap().obligation = Obligation::RootIsolation { degree: 1 };
    assert!(!verify(&bad).passed(), "lost filter step");
}

#[test]
fn a_new_constraint_cannot_eliminate_a_genuine_root() {
    let mut sol = solved("{(x-1)^0*(x-1)*(x+2)=0}");
    assert_eq!(sol.answer, root_set(vec![root(Expr::int(-2), 1)]));
    let mut pole = sol.clone();
    pole.answer = root_set(vec![root(Expr::int(1), 1)]);
    assert!(!verify(&pole).passed());
    sol.domain.insert(Constraint::non_zero(Expr::add(vec![
        Expr::sym("x"),
        Expr::int(2),
    ])));
    sol.answer = Answer::NoSolution {
        base_set: BaseSet::Complex,
    };
    sol.steps.last_mut().unwrap().obligation = Obligation::NoSolutionProof;
    assert!(!verify(&sol).passed());
}

#[test]
fn constant_residuals_preserve_the_domain_and_base_set() {
    for source in ["{x=x+1}", "{(x-1)/(x-1)=0}", "{(x-1)^0=0}"] {
        let sol = solved(source);
        assert!(matches!(
            sol.answer,
            Answer::NoSolution {
                base_set: BaseSet::Complex
            }
        ));
    }
    for source in [
        "{x=x}",
        "{(x-1)/(x-1)=1}",
        "{1/(x-1)=1/(x-1)}",
        "{(x^2+1)^0=1}",
    ] {
        let mut sol = solved(source);
        assert_eq!(sol.answer, Answer::Identity(sol.domain.clone()), "{source}");
        assert_eq!(sol.domain.constraints.is_empty(), source == "{x=x}");
        sol.answer = Answer::Identity(Domain::real());
        assert!(!verify(&sol).passed(), "wrong base set for {source}");
        sol.domain.constraints.clear();
        sol.answer = Answer::Identity(sol.domain.clone());
        assert_eq!(verify(&sol).passed(), source == "{x=x}");
    }
}
