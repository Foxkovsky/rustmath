//! The reciprocal map is a bijection only away from both axes.
use super::rank::{freedom, sync_system};
use super::*;

const CROSS: &str = "{system({frac({1},{x})+frac({1},{y})=a},{frac({1},{x})-frac({1},{y})=b})}";
const LINE: &str = "{system({frac({1},{x})+frac({1},{y})=1},{frac({a},{x})+frac({a},{y})=b})}";

fn certified(input: &str, options: &Opts) -> Solution {
    let s = solve(&expr(input), options).unwrap_or_else(|e| panic!("{input}: {e:?}"));
    assert_eq!(s.method, MethodId::SystemParametric, "{input}");
    assert_eq!(s.confidence, Confidence::Proved);
    let r = verify(&s);
    assert!(r.passed(), "{input}: {r:?}");
    assert!(!branches(&s).is_empty());
    assert!(
        s.domain
            .constraints
            .iter()
            .all(|c| matches!(c, Constraint::NonZero(_)))
    );
    for v in &s.target_vars {
        assert!(
            s.domain
                .constraints
                .contains(&Constraint::non_zero(Expr::Symbol(v.clone())))
        );
    }
    s
}
fn answer_at<'a>(s: &'a Solution, at: &[(&str, i64)]) -> &'a ConditionalBranch {
    matching(branches(s), &values(at))
}

#[test]
fn both_numerators_must_be_nonzero_even_with_constant_determinant() {
    for s in [
        certified(CROSS, &Opts::new()),
        certified(CROSS, &opts(&["y", "x"])),
    ] {
        assert_eq!(s.domain.constraints.len(), 2);
        for a in -3..=3 {
            for b in -3..=3 {
                let at = [("a", a), ("b", b)];
                let branch = answer_at(&s, &at);
                let regular = a * a != b * b;
                assert_eq!(freedom(branch), regular.then_some(0), "{a},{b}");
                if regular {
                    let got = substituted_assignments(branch, &values(&at));
                    for (name, den) in [("x", a + b), ("y", a - b)] {
                        let value = Rat::new(Int::from_i64(2), Int::from_i64(den)).unwrap();
                        assert_eq!(got[&SymbolId::new(name)], rat_expr(&value));
                    }
                }
            }
        }
    }
}

#[test]
fn a_consistent_line_is_a_graph_on_a_punctured_free_coordinate() {
    let s = certified(LINE, &Opts::new());
    assert_eq!(s.domain.constraints.len(), 2);
    for a in [-2, 0, 3] {
        assert_eq!(freedom(answer_at(&s, &[("a", a), ("b", a + 1)])), None);
        let b = answer_at(&s, &[("a", a), ("b", a)]);
        let Answer::SystemSolution {
            free_vars,
            assignments,
            ..
        } = &*b.answer
        else {
            panic!("missing family")
        };
        let [free] = free_vars.as_slice() else {
            panic!("one coordinate must be free")
        };
        let solved = assignments.keys().next().unwrap();
        for t in -3..=3 {
            let at = values(&[("a", a), ("b", a), (free.as_str(), t)]);
            let admissible = b.domain.constraints.iter().all(|c| match c {
                Constraint::NonZero(e) if !e.free_symbols().contains(solved) => {
                    !MultiPoly::from_expr(e)
                        .unwrap()
                        .unwrap()
                        .eval(&at)
                        .unwrap()
                        .is_zero()
                }
                _ => true,
            });
            assert_eq!(admissible, t != 0 && t != 1, "{a},{t}");
            if admissible {
                let want = Rat::new(Int::from_i64(t), Int::from_i64(t - 1)).unwrap();
                assert_eq!(substituted_assignments(b, &at)[solved], rat_expr(&want));
            }
        }
    }
}

#[test]
fn a_zero_matrix_retains_the_original_nonzero_axes() {
    let s = certified(
        "{system({frac({a},{x})=b},{frac({a},{y})=b})}",
        &Opts::new(),
    );
    for (a, b, dim) in [
        (0, 0, Some(2)),
        (2, 0, None),
        (0, -3, None),
        (3, 2, Some(0)),
    ] {
        let leaf = answer_at(&s, &[("a", a), ("b", b)]);
        assert_eq!(freedom(leaf), dim, "{a},{b}");
        assert!(s.domain.constraints.is_subset(&leaf.domain.constraints));
    }
}

#[test]
fn explicit_targets_can_exchange_the_free_and_reciprocal_coordinates() {
    let text = "{system({frac({a},{u})+frac({1},{v})=b},{frac({2*a},{u})+frac({3},{v})=3*b})}";
    assert!(solve(&expr(text), &Opts::new()).is_err());
    let s = certified(text, &opts(&["u", "v"]));
    assert_eq!(s.target_vars, vec![SymbolId::new("u"), SymbolId::new("v")]);
    for a in -2..=2 {
        for b in -2..=2 {
            let at = [("a", a), ("b", b)];
            let leaf = answer_at(&s, &at);
            assert_eq!(freedom(leaf), (a == 0 && b != 0).then_some(1), "{a},{b}");
            if a == 0 && b != 0 {
                let got = substituted_assignments(leaf, &values(&at));
                assert_eq!(
                    got[&SymbolId::new("v")],
                    rat_expr(&Rat::from_i64(b).checked_recip().unwrap())
                );
            }
        }
    }
}

#[test]
fn poles_precede_row_reduction_and_the_special_line_may_survive() {
    let s = certified(
        "{system({frac({a+b},{x})=2},{frac({2},{x})-frac({3b},{y})=frac({2-3a},{a})})}",
        &Opts::new(),
    );
    assert!(
        s.domain
            .constraints
            .contains(&Constraint::non_zero(Expr::sym("a")))
    );
    assert_eq!(s.domain.constraints.len(), 3);
    let at = BTreeMap::from([
        (
            SymbolId::new("a"),
            Rat::new(Int::from_i64(-2), Int::from_i64(3)).unwrap(),
        ),
        (SymbolId::new("b"), Rat::zero()),
    ]);
    let line = matching(branches(&s), &at);
    assert_eq!(freedom(line), Some(1));
    let val = Rat::new(Int::from_i64(-1), Int::from_i64(3)).unwrap();
    assert_eq!(
        substituted_assignments(line, &at)[&SymbolId::new("x")],
        rat_expr(&val)
    );
    for (a, b, dim) in [(1, -1, None), (1, 0, None), (-1, 1, None), (1, 1, Some(0))] {
        assert_eq!(freedom(answer_at(&s, &[("a", a), ("b", b)])), dim);
    }
}

#[test]
fn opposite_parameters_leave_a_whole_punctured_line() {
    let s = certified(
        "{system({frac({2},{x})+frac({2},{y})=frac({m+n},{m n})},{frac({m},{x})-frac({n},{y})=0})}",
        &Opts::new(),
    );
    for m in [-2, 1, 3] {
        for n in [-3, -1, 2] {
            let at = [("m", m), ("n", n)];
            let b = answer_at(&s, &at);
            assert_eq!(freedom(b), Some(usize::from(m == -n)));
            if m != -n {
                let got = substituted_assignments(b, &values(&at));
                assert_eq!(got[&SymbolId::new("x")], Expr::int(2 * m));
                assert_eq!(got[&SymbolId::new("y")], Expr::int(2 * n));
            }
        }
    }
}

#[test]
fn reciprocal_shortcuts_respect_the_requested_set_of_targets() {
    let s = solve_system(CROSS, &["a", "b"]);
    assert_eq!(s.target_vars, vec![SymbolId::new("a"), SymbolId::new("b")]);
    assert!(verify(&s).passed());
    assert!(solve(&expr(CROSS), &opts(&["x", "w"])).is_err());
}

#[test]
fn free_coordinates_cannot_hide_or_introduce_a_missing_value() {
    let source = certified(LINE, &Opts::new());
    for mode in [
        "lose_pole",
        "extra_pole",
        "shrink_domain",
        "wrong_graph",
        "lose_axis",
        "one_point",
    ] {
        let mut bad = source.clone();
        let Answer::Conditional { branches } = &mut bad.answer else {
            panic!("missing partition")
        };
        let b = branches.iter_mut().find(|b| freedom(b) == Some(1)).unwrap();
        let Answer::SystemSolution {
            assignments,
            free_vars,
            ..
        } = b.answer.as_mut()
        else {
            panic!("missing graph")
        };
        let t = Expr::Symbol(free_vars[0].clone());
        let pole = |n| Constraint::non_zero(Expr::add(vec![t.clone(), Expr::int(n)]));
        match mode {
            "lose_axis" => assert!(
                b.domain
                    .constraints
                    .remove(&Constraint::non_zero(t.clone()))
            ),
            "lose_pole" => {
                let before = b.domain.constraints.len();
                b.domain.constraints.retain(|c|!matches!(c,Constraint::NonZero(e) if e!=&t && e.free_symbols().contains(&free_vars[0])));
                assert_eq!(b.domain.constraints.len() + 1, before);
            }
            "extra_pole" | "shrink_domain" => {
                let h = Expr::add(vec![t.clone(), Expr::int(-2)]);
                let x = assignments.values_mut().next().unwrap();
                *x = Expr::mul(vec![x.clone(), h.clone(), Expr::pow(h, Expr::int(-1))]);
                if mode == "shrink_domain" {
                    b.domain.insert(pole(-2));
                }
            }
            "one_point" => {
                b.domain
                    .constraints
                    .retain(|c| !matches!(c, Constraint::NonZero(Expr::Add(_))));
                assignments.insert(free_vars.remove(0), Expr::int(2));
                for x in assignments.values_mut() {
                    *x = Expr::int(2);
                }
            }
            _ => *assignments.values_mut().next().unwrap() = t.clone(),
        }
        sync_system(b);
        assert!(!verify(&bad).passed(), "{mode}");
    }
}

#[test]
fn on_a_singular_determinant_the_rhs_can_vanish_with_the_second_coefficient() {
    let s = certified(
        "{system({frac({a+b},{x})+frac({a-b},{y})=2a+b},{frac({a-b},{x})+frac({1},{y})=a+b})}",
        &Opts::new(),
    );
    assert_eq!(freedom(answer_at(&s, &[("a", 0), ("b", 0)])), None);
    for a in -3..=3 {
        for b in -3..=3 {
            let at = [("a", a), ("b", b)];
            let (t, r) = (a - b, a + b);
            let regular = r != t * t && 2 * a + b != r * t && r * r != t * (2 * a + b);
            assert_eq!(freedom(answer_at(&s, &at)), regular.then_some(0), "{a},{b}");
        }
    }
}

#[test]
fn a_singular_pivot_can_be_nonzero_by_consequence_of_two_equations() {
    let s = certified(
        "{system({frac({1},{x})+frac({m},{y})=n-m},{frac({n+m},{x})+frac({n-m},{y})=1})}",
        &Opts::new(),
    );
    // The second row can lose both coefficients, or it can force 1/y=0.
    assert_eq!(freedom(answer_at(&s, &[("m", 0), ("n", 0)])), None);
    assert_eq!(freedom(answer_at(&s, &[("m", 0), ("n", 1)])), None);
}

#[test]
fn eliminating_a_variable_must_not_lose_an_immediate_sign_certificate() {
    // At a=b+2 the coefficient determinant vanishes. The augmented
    // minor a(b^2+1) is still nonzero for a!=0, before substituting b=a-2.
    for text in [
        "{system({a*b*x+2b*y=-1},{a*x+(a-b)*y=b})}",
        "{system({frac({a*b},{x})+frac({2b},{y})=-1},{frac({a},{x})+frac({a-b},{y})=b})}",
    ] {
        let s = solve_system(text, &["x", "y"]);
        assert!(verify(&s).passed());
        assert_eq!(freedom(answer_at(&s, &[("a", 3), ("b", 1)])), None);
        assert_eq!(freedom(answer_at(&s, &[("a", 1), ("b", 1)])), Some(0));
        let at = BTreeMap::from([
            (SymbolId::new("a"), Rat::zero()),
            (
                SymbolId::new("b"),
                Rat::new(Int::from_i64(1), Int::from_i64(2)).unwrap(),
            ),
        ]);
        assert_eq!(freedom(matching(branches(&s), &at)), Some(1));
    }
}
