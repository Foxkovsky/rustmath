//! Exceptional fibers of a two-variable linear system.
use super::*;

const FAMILY: &str = "{system({=({x+y},{a})},{=({a*x-b*y},{a*(a+b)+b^2})})}";
const RATIONAL: &str = "{system({=({3*x+a*y},{3*a+1})},{=({frac({x},{a})+a*y},{2})})}";
const MIRROR: &str = "{system({=({a*x+b*y},{1})},{=({b*x+a*y},{1})})}";

fn split(text: &str) -> Solution {
    let s = solve_system(text, &["x", "y"]);
    let report = verify(&s);
    assert!(report.passed(), "{text}: {report:?}");
    assert_eq!(s.method, MethodId::SystemParametric);
    assert!(!branches(&s).is_empty());
    assert_eq!(s.confidence, Confidence::Proved);
    s
}

pub(super) fn freedom(branch: &ConditionalBranch) -> Option<usize> {
    match &*branch.answer {
        Answer::SystemSolution {
            free_vars,
            completeness: Completeness::Complete,
            ..
        } => Some(free_vars.len()),
        Answer::NoSolution {
            base_set: math_core::BaseSet::Real,
        } => None,
        other => panic!("expected a certified affine space or an empty fiber: {other:?}"),
    }
}

#[test]
fn the_singular_line_survives_cancellation_of_a_cramer_denominator() {
    let s = split(FAMILY);
    assert!(s.domain.constraints.is_empty());
    for a in -3..=3 {
        for b in -3..=3 {
            let bindings = values(&[("a", a), ("b", b)]);
            let branch = matching(branches(&s), &bindings);
            assert_eq!(freedom(branch), Some(usize::from(a + b == 0)));
            if a + b != 0 {
                let got = substituted_assignments(branch, &bindings);
                assert_eq!(got[&SymbolId::new("x")], Expr::int(a + b));
                assert_eq!(got[&SymbolId::new("y")], Expr::int(-b));
            }
        }
    }
}

#[test]
fn the_two_singular_lines_need_different_consistency_tests() {
    let text = "{system({=({a*x+b*y},{a})},{=({b*x+a*y},{b})})}";
    let first = split(MIRROR);
    let second = split(text);
    for a in -4..=4 {
        for b in -4..=4 {
            let at = values(&[("a", a), ("b", b)]);
            let dim = if a == 0 && b == 0 {
                2
            } else {
                usize::from(a == b || a == -b)
            };
            assert_eq!(
                freedom(matching(branches(&second), &at)),
                Some(dim),
                "{a},{b}"
            );
            let dim = (a != -b).then_some(usize::from(a == b));
            assert_eq!(freedom(matching(branches(&first), &at)), dim, "{a},{b}");
        }
    }
}

#[test]
fn an_identically_singular_matrix_still_has_empty_and_full_rank_zero_fibers() {
    let text = "{system({=({a*x+b*y},{a})},{=({2*a*x+2*b*y},{2*a})})}";
    let s = split(text);
    for (a, b, k) in [(0, 0, 2), (0, 3, 1), (-1, 0, 1), (4, -2, 1)] {
        assert_eq!(
            freedom(matching(branches(&s), &values(&[("a", a), ("b", b)]))),
            Some(k)
        );
    }
}

#[test]
fn a_parameter_pole_is_excluded_before_checking_the_singular_values() {
    for s in [
        split(RATIONAL),
        solve(&expr(RATIONAL), &Opts::new()).unwrap(),
    ] {
        assert!(verify(&s).passed());
        assert_eq!(s.domain.constraints.len(), 1);
        assert_eq!(branches(&s).len(), 2);
        assert!(
            s.domain
                .constraints
                .contains(&Constraint::non_zero(Expr::sym("a")))
        );
        let at = BTreeMap::from([(
            SymbolId::new("a"),
            Rat::new(Int::from_i64(1), Int::from_i64(3)).unwrap(),
        )]);
        assert_eq!(freedom(matching(branches(&s), &at)), Some(1));
        for a in [-3, -1, 1, 2, 7] {
            let at = values(&[("a", a)]);
            let branch = matching(branches(&s), &at);
            assert_eq!(freedom(branch), Some(0));
            let got = substituted_assignments(branch, &at);
            assert_eq!(got[&SymbolId::new("x")], Expr::int(a));
            assert_eq!(
                got[&SymbolId::new("y")],
                rat_expr(&Rat::from_i64(a).checked_recip().unwrap())
            );
        }
    }
}

#[test]
fn parameter_system_proofs_do_not_accept_a_shrunken_domain_or_unrelated_steps() {
    let sol = split(FAMILY);
    for mode in [
        "domain",
        "hidden_pole",
        "assignment",
        "partial",
        "leaf",
        "method",
        "drop",
        "target",
        "condition",
    ] {
        let mut bad = sol.clone();
        let Answer::Conditional { branches } = &mut bad.answer else {
            panic!("missing branch")
        };
        let Some(branch) = branches.iter_mut().find(|b| freedom(b) == Some(1)) else {
            panic!("missing singular line")
        };
        let Answer::SystemSolution {
            assignments,
            completeness,
            ..
        } = branch.answer.as_mut()
        else {
            panic!("missing branch")
        };
        match mode {
            "domain" => {
                bad.domain.insert(Constraint::non_zero(Expr::sym("b")));
            }
            "hidden_pole" => {
                bad.domain
                    .insert(Constraint::non_zero(expr("{frac({b-2},{b-2})+1}")));
            }
            "assignment" => *assignments.values_mut().next().unwrap() = Expr::int(42),
            "partial" => *completeness = Completeness::SoundOnly,
            "leaf" => branch.steps[0].after = Expr::int(0),
            "method" => bad.method = MethodId::SystemGaussian,
            "target" => bad.target_vars.clear(),
            "condition" => {
                branch.domain.insert(Constraint::non_zero(Expr::sym("a")));
            }
            _ => {
                branches.pop();
            }
        }
        assert!(!verify(&bad).passed(), "{mode}");
    }
}

#[test]
fn positive_and_indefinite_even_forms_have_different_zero_sets() {
    let plus = split("{system({=({a*x-b*y},{a^2+b^2})},{=({b*x+a*y},{a^2+b^2})})}");
    assert_eq!(branches(&plus).len(), 2);
    let mixed = split("{system({=({(m+n)*x+2*m*y},{2*n})},{=({m*x+(m-n)*y},{n})})}");
    assert_eq!(branches(&mixed).len(), 2);
    assert_eq!(
        freedom(matching(branches(&mixed), &values(&[("m", 0), ("n", 0)]))),
        Some(2)
    );
    let minus = split(MIRROR);
    for a in -3..=3 {
        for b in -3..=3 {
            let at = values(&[("a", a), ("b", b)]);
            let branch = matching(branches(&plus), &at);
            if a == 0 && b == 0 {
                assert_eq!(freedom(branch), Some(2));
            } else {
                let got = substituted_assignments(branch, &at);
                assert_eq!(got[&SymbolId::new("x")], Expr::int(a + b));
                assert_eq!(got[&SymbolId::new("y")], Expr::int(a - b));
            }
            if a == b && a != 0 {
                assert_eq!(freedom(matching(branches(&minus), &at)), Some(1));
            }
        }
    }
}

#[test]
fn a_drop_in_rank_survives_row_scaling_and_changing_the_pivot_column() {
    let original = "{system({=({2*m*x+m*n*y},{0})},{=({(m-n)*x+m*y},{n})})}";
    let transformed = "{system({=({m*x+(m-n)*y},{n})},{=({(-3)*(m*n*x+2*m*y)},{0})})}";
    for text in [original, transformed] {
        let sol = split(text);
        // If m != 0 and 2m-mn+n^2 vanishes, n is necessarily
        // nonzero. A separate n=0 branch here would be spurious.
        for m in -9..=9 {
            for n in -4..=4 {
                let at = values(&[("m", m), ("n", n)]);
                let dim = if m == 0 {
                    Some(if n == 0 { 2 } else { 1 })
                } else {
                    (2 * m - m * n + n * n != 0).then_some(0)
                };
                assert_eq!(
                    freedom(matching(branches(&sol), &at)),
                    dim,
                    "{text} at {m},{n}"
                );
            }
        }
    }
}

pub(super) fn sync_system(branch: &mut ConditionalBranch) {
    let Answer::SystemSolution { assignments, .. } = &*branch.answer else {
        unreachable!()
    };
    branch.steps[0].after = Expr::system(
        assignments
            .iter()
            .map(|(name, val)| Expr::rel(RelOp::Eq, Expr::Symbol(name.clone()), val.clone()))
            .collect(),
    );
}

#[test]
fn one_exact_witness_does_not_prove_a_line_or_a_plane_complete() {
    for input in [FAMILY, "{system({=({a*x+b*y},{a})},{=({b*x+a*y},{b})})}"] {
        let mut sol = split(input);
        let Answer::Conditional { branches } = &mut sol.answer else {
            unreachable!()
        };
        let branch = branches.iter_mut().max_by_key(|b| freedom(b)).unwrap();
        let Answer::SystemSolution {
            assignments,
            free_vars,
            ..
        } = branch.answer.as_mut()
        else {
            unreachable!()
        };
        assert!(!free_vars.is_empty());
        // On the singular line of the first system (a,0) is an exact
        // solution. At a=b=0 it is also on the plane of the second.
        assignments.insert(SymbolId::new("x"), Expr::sym("a"));
        assignments.insert(SymbolId::new("y"), Expr::int(0));
        free_vars.clear();
        sync_system(branch);
        assert!(!verify(&sol).passed());
    }
}

#[test]
fn only_a_pole_of_the_input_may_be_excluded_before_the_determinant_test() {
    let input = "{system({=({frac({x},{a})+frac({y},{b})},{2})},{=({frac({x},{b})+frac({y},{a})},{frac({a^2+b^2},{a*b})})})}";
    let mut sol = split(input);
    assert_eq!(branches(&sol).len(), 2);
    for (a, b, dim) in [(1, 1, 1), (2, -2, 1), (-1, -2, 0)] {
        let r = matching(branches(&sol), &values(&[("a", a), ("b", b)]));
        assert_eq!(freedom(r), Some(dim));
    }
    sol.domain.constraints.clear();
    assert!(!verify(&sol).passed());
}

#[test]
fn a_rational_determinant_without_zeros_on_the_input_domain_needs_no_split() {
    let input = "{system({=({frac({x},{a})+frac({y},{b})},{2*a})},{=({a*x-b*y},{a^3-a*b^2})})}";
    let mut sol = solve_system(input, &["x", "y"]);
    let Answer::SystemSolution {
        assignments,
        free_vars,
        ..
    } = &sol.answer
    else {
        panic!("unnecessary conditional")
    };
    assert!(free_vars.is_empty());
    assert_eq!(assignments.len(), 2);
    assert!(verify(&sol).passed());
    sol.domain.insert(Constraint::non_zero(expr("{a+b}")));
    assert!(!verify(&sol).passed());
}

#[test]
fn eliminating_a_parameter_requires_nonzero_factors_in_every_minor() {
    let text = "{system({=({x+c*d*y},{d^2})},{=({d*x+c*y},{d^2})})}";
    let s = split(text);
    for c in -2..=2 {
        for d in -3..=3 {
            let at = values(&[("c", c), ("d", d)]);
            let dim = if c != 0 && d * d != 1 {
                Some(0)
            } else if d == 1 || d == 0 {
                Some(1)
            } else {
                None
            };
            assert_eq!(freedom(matching(branches(&s), &at)), dim, "{c},{d}");
        }
    }
}

#[test]
fn an_unrelated_pole_cannot_be_hidden_by_factoring_a_nonzero_product() {
    let mut s = split("{system({=({b*x},{a})},{=({(b-a)*x+(b+a)*y},{a})})}");
    let Answer::Conditional { branches } = &mut s.answer else {
        unreachable!()
    };
    let regular = branches.iter_mut().find(|r| freedom(r) == Some(0)).unwrap();
    let Answer::SystemSolution { assignments, .. } = regular.answer.as_mut() else {
        unreachable!()
    };
    let x = assignments.get_mut(&SymbolId::new("x")).unwrap();
    // a+b and b are nonzero on this branch but a-b may vanish.
    *x = Expr::mul(vec![x.clone(), expr("{frac({a-b},{a-b})}")]);
    sync_system(regular);
    assert!(!verify(&s).passed());
}

#[test]
fn only_projection_elimination_can_return_an_unconditional_numeric_value() {
    let input = "{system({=({r*(r*q^2)*(r*q^10)},{8})},{=({x},{(r*q)*(r*q^7)})})}";
    let s = solve(
        &expr(input),
        &Opts::new().with_target_var(SymbolId::new("x")),
    )
    .unwrap();
    assert!(verify(&s).passed());
    assert!(
        matches!(&s.answer,Answer::RootSet{roots,completeness:Completeness::Complete}
        if roots.len()==1 && roots[0].expr==Expr::int(4))
    );
}

#[test]
fn an_unconditional_dependent_pair_still_has_a_rank_certificate() {
    let line = "{system({=({x+y},{a+b})},{=({2*x+2*y},{2*(a+b)})})}";
    let none = "{system({=({x+y},{a+b})},{=({2*x+2*y},{2*(a+b)+1})})}";
    for input in [line, none] {
        let sol = solve_system(input, &["y", "x"]);
        assert!(verify(&sol).passed());
        assert!(sol.domain.constraints.is_empty());
        match sol.answer {
            Answer::SystemSolution {
                assignments,
                free_vars,
                completeness: Completeness::Complete,
            } if input == line => {
                assert_eq!(assignments.len(), 1);
                assert_eq!(free_vars, [SymbolId::new("y")]);
            }
            Answer::NoSolution { .. } => assert_eq!(input, none),
            _ => panic!("expected a uniform rank conclusion"),
        }
    }
}

#[test]
fn symmetric_rank_changes_keep_every_canceled_cramer_case() {
    let solution = split("{system({=({a*x+b*y},{a*d})},{=({b*x+c*y},{b*d})})}");
    let x = SymbolId::new("x");
    let y = SymbolId::new("y");
    for a in -2..=2 {
        for b in -2..=2 {
            for c in -2..=2 {
                for d in [-5, 0, 3] {
                    let at = values(&[("a", a), ("b", b), ("c", c), ("d", d)]);
                    let branch = matching(branches(&solution), &at);
                    let dim = if [a, b, c] == [0; 3] {
                        2
                    } else {
                        usize::from(a * c == b * b)
                    };
                    assert_eq!(freedom(branch), Some(dim));
                    // Two values per free coordinate check the actual affine
                    // assignments independently of the chosen pivot column.
                    for (u, v) in [(0, 0), (1, 0), (0, 1)] {
                        let mut bound = at.clone();
                        bound.extend(values(&[("x", u), ("y", v)]));
                        let assigned = substituted_assignments(branch, &bound);
                        let point = |key: &SymbolId, free| {
                            assigned
                                .get(key)
                                .cloned()
                                .unwrap_or_else(|| Expr::int(free))
                        };
                        let lhs = |p, q| {
                            canon(&Expr::add(vec![
                                Expr::mul(vec![Expr::int(p), point(&x, u)]),
                                Expr::mul(vec![Expr::int(q), point(&y, v)]),
                            ]))
                            .unwrap()
                        };
                        assert_eq!(lhs(a, b), Expr::int(a * d));
                        assert_eq!(lhs(b, c), Expr::int(b * d));
                    }
                }
            }
        }
    }
}
