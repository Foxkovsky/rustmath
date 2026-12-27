//! The zero of a coefficient need not be at the origin.
use super::rank::freedom;
use super::*;

fn solution(input: &str) -> Solution {
    let s = solve_system(input, &["x", "y"]);
    assert!(verify(&s).passed(), "{input}");
    assert_eq!(s.confidence, Confidence::Proved);
    s
}

#[test]
fn a_strictly_positive_shifted_determinant_has_no_singular_fiber() {
    for input in [
        "{system({x+(a-2)*y=b+1},{(a-2)*x-3*y=1})}",
        "{system({(a^2+a)*x+y=b},{-2*x+(a^2+a)*y=1})}",
    ] {
        let s = solution(input);
        assert!(s.domain.constraints.is_empty());
        assert!(
            matches!(s.answer,Answer::SystemSolution{free_vars,assignments,completeness:Completeness::Complete} if free_vars.is_empty() && assignments.len()==2)
        );
    }
}

#[test]
fn a_shifted_square_may_vanish_and_still_needs_its_own_case() {
    let s = solution("{system({(a-2)*x+y=b},{(a-2)*y=0})}");
    let branch = matching(branches(&s), &values(&[("a", 2), ("b", 3)]));
    assert_eq!(freedom(branch), Some(1));
    let regular = matching(branches(&s), &values(&[("a", 3), ("b", 3)]));
    assert_eq!(freedom(regular), Some(0));
}

#[test]
fn the_inverse_of_a_regular_system_excludes_both_zero_numerators() {
    let s =
        solution("{system({frac({1},{x})+frac({a-2},{y})=b+1},{frac({a-2},{x})-frac({3},{y})=1})}");
    for a in -3..=4 {
        for b in -3..=3 {
            let (p, q) = (a - 2, b + 1);
            let d = p * p + 3;
            let (x, y) = (p + 3 * q, p * q - 1);
            let vals = values(&[("a", a), ("b", b)]);
            let branch = matching(branches(&s), &vals);
            if x * y == 0 {
                assert!(matches!(&*branch.answer, Answer::NoSolution { .. }));
            } else {
                let roots = substituted_assignments(branch, &vals);
                assert_eq!(roots[&SymbolId::new("x")], Expr::rat(d, x));
                assert_eq!(roots[&SymbolId::new("y")], Expr::rat(d, y));
            }
        }
    }
}

#[test]
fn nonzero_product_protects_all_powers_of_each_translated_factor() {
    let s = solution("{system({frac({a+1},{x})=b-2},{frac({b-2},{y})=1})}");
    for a in -3..=3 {
        for b in -3..=3 {
            let (p, q) = (a + 1, b - 2);
            let vals = values(&[("a", a), ("b", b)]);
            let branch = matching(branches(&s), &vals);
            if p * q == 0 {
                assert!(matches!(&*branch.answer, Answer::NoSolution { .. }));
            } else {
                let roots = substituted_assignments(branch, &vals);
                assert_eq!(roots[&SymbolId::new("x")], Expr::rat(p, q));
                assert_eq!(roots[&SymbolId::new("y")], Expr::int(q));
            }
        }
    }
}

#[test]
fn losing_both_pivots_differs_from_losing_a_reciprocal() {
    let s = solution(
        "{system({frac({0},{x})+frac({a+1},{y})=a+b-1},{frac({b-2},{x})+frac({0},{y})=a+1})}",
    );
    for a in -3..=3 {
        for b in -3..=3 {
            let (p, q) = (a + 1, b - 2);
            let vals = values(&[("a", a), ("b", b)]);
            let branch = matching(branches(&s), &vals);
            if p == 0 && q == 0 {
                assert_eq!(freedom(branch), Some(2));
            } else if p * q * (p + q) == 0 {
                assert!(matches!(&*branch.answer, Answer::NoSolution { .. }));
            } else {
                let roots = substituted_assignments(branch, &vals);
                assert_eq!(roots[&SymbolId::new("x")], Expr::rat(q, p));
                assert_eq!(roots[&SymbolId::new("y")], Expr::rat(p, p + q));
            }
        }
    }
}

#[test]
fn repeated_pivots_do_not_hide_the_two_distinct_coordinate_lines() {
    // q(qx+py)=0, p(qx+py)=pq. Neither q² nor p² is a valid divisor
    // without first considering the corresponding vanishing row.
    let s = solution("{system({(b+1)^2*x+(a+2)*(b+1)*y=0},{(a+2)*(b+1)*x+(a+2)^2*y=(a+2)*(b+1)})}");
    for a in -3..=3 {
        for b in -3..=3 {
            let (p, q) = (a + 2, b + 1);
            let vals = values(&[("a", a), ("b", b)]);
            let branch = matching(branches(&s), &vals);
            match (p == 0, q == 0) {
                (true, true) => assert_eq!(freedom(branch), Some(2)),
                (false, false) => assert!(matches!(&*branch.answer, Answer::NoSolution { .. })),
                _ => {
                    assert_eq!(freedom(branch), Some(1));
                    let name = if p == 0 { "x" } else { "y" };
                    assert_eq!(
                        substituted_assignments(branch, &vals)[&SymbolId::new(name)],
                        Expr::int(0)
                    );
                }
            }
        }
    }
}

#[test]
fn reciprocal_line_may_require_a_translated_nonzero_witness() {
    // Put p=a-1 and q=b-3. Consistency requires p²=(p+1)q,
    // with p != 0, so q cannot vanish.
    let s = solution(
        "{system({frac({(a-1)*(b-3)},{x})+frac({(b-3)^2},{y})=a-b+2},{frac({(a-1)^2},{x})+frac({(a-1)*(b-3)},{y})=1})}",
    );
    for a in -4..=4 {
        for b in -4..=4 {
            let (p, q) = (a - 1, b - 3);
            let vals = values(&[("a", a), ("b", b)]);
            let branch = matching(branches(&s), &vals);
            if p == 0 || p * p != (p + 1) * q {
                assert!(matches!(&*branch.answer, Answer::NoSolution { .. }));
            } else {
                assert_eq!(freedom(branch), Some(1));
                let mut concrete = vals;
                concrete.insert(SymbolId::new("y"), Rat::from_i64(5));
                assert_eq!(
                    substituted_assignments(branch, &concrete)[&SymbolId::new("x")],
                    Expr::rat(5 * p * p, 5 - p * q)
                );
            }
        }
    }
}

#[test]
fn reciprocal_line_survives_the_exchange_of_the_two_columns() {
    let input = "{system({frac({(a+3)^2},{y})+frac({(a+3)*(b-3)},{x})=1},{frac({(a+3)*(b-3)},{y})+frac({(b-3)^2},{x})=a-b+6})}";
    let s = solution(input);
    let at = values(&[("a", -5), ("b", -1)]);
    let line = matching(branches(&s), &at);
    assert_eq!(freedom(line), Some(1));
    let Answer::SystemSolution { free_vars, .. } = &*line.answer else {
        panic!("missing line")
    };
    let mut sample = at;
    sample.insert(free_vars[0].clone(), Rat::from_i64(5));
    let values = substituted_assignments(line, &sample);
    if free_vars[0] == SymbolId::new("x") {
        assert_eq!(values[&SymbolId::new("y")], Expr::rat(-20, 3));
    } else {
        assert_eq!(values[&SymbolId::new("x")], Expr::int(40));
    }
}

#[test]
fn the_diagonal_where_a_squared_difference_vanishes_has_a_rank_zero_point() {
    // At m=n the second row reads 0=m². At the origin both
    // equations vanish, with x and y still nonzero for reciprocals.
    let pair = [
        "{system({m*x+n*y=n},{(m-n)*x+(m-n)*y=m*n})}",
        "{system({frac({m},{x})+frac({n},{y})=n},{frac({m-n},{x})+frac({m-n},{y})=m*n})}",
    ];
    for input in pair {
        let s = solution(input);
        for m in -3..=3 {
            let at = values(&[("m", m), ("n", m)]);
            assert_eq!(freedom(matching(branches(&s), &at)), (m == 0).then_some(2));
        }
    }
}

#[test]
fn a_mixed_power_only_gives_a_new_equality_when_all_terms_agree() {
    for exponent in [2, 3, 4] {
        let input = format!("{{system({{x+y=1}},{{x+(1+(2*n-m^2+2)^{exponent})*y=m+1}})}}");
        let s = solution(&input);
        for m in -3..=3 {
            for n in -3..=3 {
                let at = values(&[("m", m), ("n", n)]);
                let d = (2 * n - m * m + 2).pow(exponent);
                let branch = matching(branches(&s), &at);
                if d == 0 {
                    assert_eq!(freedom(branch), (m == 0).then_some(1));
                } else {
                    assert_eq!(freedom(branch), Some(0));
                    assert_eq!(
                        substituted_assignments(branch, &at)[&SymbolId::new("y")],
                        Expr::rat(m, d)
                    );
                }
            }
        }
    }
}
