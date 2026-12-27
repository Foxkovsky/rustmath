//! Ordered matrix equations, guarded exact algebra and parametric linear systems.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
use math_core::ast::{
    Answer, BaseSet, Confidence, Expr, MatrixCheckKind, Obligation, Opts, RelOp, Solution, SymbolId,
};
use math_core::{parse_protocol, solve, to_expr, verify};

fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn proved(problem: &Expr, vars: &[&str]) -> Solution {
    let opts = if vars.is_empty() {
        Opts::new()
    } else {
        Opts::new().with_system_vars(vars.iter().map(|s| SymbolId::new(*s)).collect())
    };
    let solution = solve(problem, &opts).unwrap();
    assert_eq!(solution.confidence, Confidence::Proved);
    if let Answer::Conditional { branches } = &solution.answer {
        assert!(!solution.steps.is_empty() && branches.iter().all(|b| !b.steps.is_empty()));
    } else {
        assert!(solution.steps.len() >= 2);
    }
    assert!(verify(&solution).passed(), "{problem}");
    solution
}

fn mat<const N: usize>(values: [[i64; N]; N]) -> Expr {
    Expr::matrix(
        values
            .into_iter()
            .map(|row| row.into_iter().map(Expr::int).collect())
            .collect(),
    )
}

fn eq(left: Expr, right: Expr) -> Expr {
    Expr::rel(RelOp::Eq, left, right)
}
fn mul(items: Vec<Expr>) -> Expr {
    Expr::mul(items)
}

fn forge(solution: &mut Solution, value: Expr) {
    solution.steps.last_mut().unwrap().after = value.clone();
    solution.answer = Answer::Expr(value);
    assert!(!verify(solution).passed());
}

fn guards(solution: &Solution, count: usize) {
    assert_eq!(solution.domain.constraints.len(), count);
    for guard in &solution.domain.constraints {
        let mut missing = solution.clone();
        missing.domain.constraints.remove(guard);
        assert!(!verify(&missing).passed(), "missing {guard:?}");
    }
}

#[test]
fn guarded_determinants() {
    let rational = "{det({mat({mat_row({frac({1+t^2},{1-t^2})},{frac({2*t},{1-t^2})})},{mat_row({frac({2*t},{1-t^2})},{frac({1+t^2},{1-t^2})})})})}";
    let logs = "{det({mat({mat_row({1},{log({a},{b})})},{mat_row({log({b},{a})},{1})})})}";
    for (input, value, count) in [(rational, 1, 1), (logs, 0, 4)] {
        let mut sol = proved(&expr(input), &[]);
        assert_eq!(sol.answer, Answer::Expr(Expr::int(value)));
        guards(&sol, count);
        forge(&mut sol, Expr::int(value + 1));
    }
    let mut sol = proved(&expr(logs), &[]);
    sol.domain.base_set = BaseSet::Complex;
    assert!(!verify(&sol).passed());
}

#[test]
fn adjugate_requires_the_determinant() {
    let mut sol = proved(
        &expr("{mat({mat_row({a},{b})},{mat_row({c},{d})})^(-1)}"),
        &[],
    );
    guards(&sol, 1);
    forge(&mut sol, mat([[1, 0], [0, 1]]));
    for input in [
        "{mat({mat_row({a},{b})},{mat_row({2*a},{2*b})})^(-1)}",
        "{mat({mat_row({1},{0})},{mat_row({0},{2})})^(-2)}",
    ] {
        assert!(solve(&expr(input), &Opts::new()).is_err());
    }
}

#[test]
fn binary_powers_fold_every_dot_product() {
    let a = mat([[4, 3, -3], [2, 3, -2], [4, 4, -3]]);
    let mut sol = proved(&Expr::pow(a.clone(), Expr::int(6)), &[]);
    assert_eq!(
        sol.answer,
        Answer::Expr(mat([[190, 189, -189], [126, 127, -126], [252, 252, -251]]))
    );
    assert!(sol.steps.iter().all(|s| s.after.node_count() < 128));
    sol.steps[1].after = a.clone();
    sol.steps[2].before = a.clone();
    assert!(!verify(&sol).passed());
    assert!(solve(&Expr::pow(a, Expr::int(17)), &Opts::new()).is_err());
    let upper = Expr::matrix(vec![
        vec![Expr::int(1), Expr::rat(1, 2)],
        vec![Expr::int(0), Expr::int(1)],
    ]);
    for power in 2..=16 {
        let answer = proved(&Expr::pow(upper.clone(), Expr::int(power)), &[]).answer;
        let Answer::Expr(Expr::Matrix(m)) = answer else {
            panic!("expected matrix")
        };
        assert_eq!(m[0][1], Expr::rat(power, 2));
    }
}

#[test]
fn matrix_unknown_keeps_its_position() {
    let a = mat([[1, 2], [3, 4]]);
    let b = mat([[3, -2], [5, -4]]);
    let x = Expr::sym("X");
    let cases = [
        (
            mul(vec![a.clone(), x.clone()]),
            mat([[3, 5], [5, 9]]),
            mat([[-1, -1], [2, 3]]),
        ),
        (
            mul(vec![x.clone(), b]),
            mat([[13, -10], [29, -22]]),
            a.clone(),
        ),
        (
            mul(vec![
                mat([[3, -1], [5, -2]]),
                x.clone(),
                mat([[5, 6], [7, 8]]),
            ]),
            mat([[14, 16], [9, 10]]),
            a,
        ),
        (
            mul(vec![mat([[1, 2, -3], [3, 2, -4], [2, -1, 0]]), x]),
            mat([[1, -3, 0], [10, 2, 7], [10, 7, 8]]),
            mat([[6, 4, 5], [2, 1, 2], [3, 3, 3]]),
        ),
    ];
    for (lhs, rhs, value) in cases {
        let mut sol = proved(&eq(lhs, rhs), &[]);
        assert_eq!(sol.answer, Answer::Expr(value));
        assert!(sol.steps.iter().all(|s| s.obligation
            == Obligation::MatrixCheck {
                kind: MatrixCheckKind::Equation
            }));
        let mut flipped = sol.clone();
        let Expr::Rel(_, l, _) = &mut flipped.problem else {
            panic!("equation")
        };
        let Expr::Mul(items) = l.as_mut() else {
            panic!("ordered product")
        };
        items.reverse();
        flipped.steps[0].before = flipped.problem.clone();
        assert!(!verify(&flipped).passed());
        forge(&mut sol, mat([[0, 0], [0, 0]]));
    }
}

#[test]
fn singular_and_commuting_equations_prove_nullity() {
    let a = mat([[4, 6], [6, 9]]);
    let x = Expr::sym("X");
    let ax = mul(vec![a.clone(), x.clone()]);
    let mut impossible = proved(&eq(ax.clone(), mat([[1, 1], [1, 1]])), &[]);
    assert!(matches!(impossible.answer, Answer::NoSolution { .. }));
    forge(&mut impossible, mat([[0, 0], [0, 0]]));
    let zero = mat([[0, 0], [0, 0]]);
    let identity = mat([[1, 0], [0, 1]]);
    for problem in [
        eq(ax.clone(), a.clone()),
        eq(ax, mul(vec![x.clone(), a])),
        eq(mul(vec![zero.clone(), x.clone()]), zero),
        eq(
            mul(vec![x.clone(), identity.clone()]),
            mul(vec![identity.clone(), x]),
        ),
    ] {
        let mut sol = proved(&problem, &[]);
        assert!(matches!(&sol.answer,Answer::Expr(m) if m.free_symbols().len()>=2));
        forge(&mut sol, identity.clone());
    }
}

#[test]
fn rotation_and_tangent_systems_are_certified_over_the_reals() {
    for (input, count) in [
        (
            "{system({=({x*cos({α})-y*sin({α})},{cos({β})})},{=({x*sin({α})+y*cos({α})},{sin({β})})})}",
            0,
        ),
        (
            "{system({=({x*tan({α})+y},{sin({α+β})})},{=({x-y*tan({α})},{cos({α+β})})})}",
            1,
        ),
    ] {
        let mut sol = proved(&expr(input), &["x", "y"]);
        guards(&sol, count);
        let mut altered = sol.clone();
        altered.domain.base_set = BaseSet::Complex;
        assert!(!verify(&altered).passed());
        let Answer::SystemSolution { assignments, .. } = &mut sol.answer else {
            panic!("expected assignments")
        };
        assignments.insert(SymbolId::new("x"), Expr::int(0));
        let Expr::System(rows) = &mut sol.steps.last_mut().unwrap().after else {
            panic!("system")
        };
        rows[0] = eq(Expr::sym("x"), Expr::int(0));
        assert!(!verify(&sol).passed());
    }
}

#[test]
fn cramer_guards_survive_cancellation() {
    // When the right side is a multiple of the first column, cancellation
    // produces (d, 0) only on the invertible part. Keep every singular fiber.
    let input = expr("{system({=({a*x+b*y},{a*d})},{=({b*x+c*y},{b*d})})}");
    let sol = proved(&input, &["x", "y"]);
    let Answer::Conditional { branches } = &sol.answer else {
        panic!("missing singular cases")
    };
    assert!(sol.domain.constraints.is_empty());
    let mut dimensions = std::collections::BTreeSet::new();
    for (i, branch) in branches.iter().enumerate() {
        let Answer::SystemSolution {
            assignments,
            free_vars,
            ..
        } = &*branch.answer
        else {
            panic!("(d,0) always satisfies the system");
        };
        dimensions.insert(free_vars.len());
        if free_vars.is_empty() {
            assert_eq!(assignments[&SymbolId::new("x")], expr("{d}"));
            assert_eq!(assignments[&SymbolId::new("y")], Expr::int(0));
        }
        let mut missing = sol.clone();
        if let Answer::Conditional { branches } = &mut missing.answer {
            branches.remove(i);
        }
        assert!(!verify(&missing).passed(), "omitted branch {i}");
    }
    assert_eq!(dimensions, std::collections::BTreeSet::from([0, 1, 2]));
}

#[test]
fn cramer_three_variable_guards_survive_cancellation() {
    let input = expr(
        "{system({=({2*a*x-3*b*y+c*z},{0})},{=({3*a*x-6*b*y+5*c*z},{2*a*b*c})},{=({5*a*x-4*b*y+2*c*z},{3*a*b*c})})}",
    );
    let sol = proved(&input, &["x", "y", "z"]);
    guards(&sol, 3);
    let Answer::SystemSolution {
        assignments,
        free_vars,
        ..
    } = sol.answer
    else {
        panic!("expected assignments");
    };
    assert!(free_vars.is_empty());
    assert_eq!(
        assignments.into_values().collect::<Vec<_>>(),
        vec![expr("{b*c}"), expr("{a*c}"), expr("{a*b}")]
    );
}

#[test]
fn ordered_products_evaluate_exact_constant_entries() {
    let input = "{mat({mat_row({1},{2})},{mat_row({3},{4})})*X=mat({mat_row({3^2},{5})},{mat_row({root2({25})},{9})})}";
    let mut s = proved(&expr(input), &[]);
    assert_eq!(s.answer, Answer::Expr(mat([[-13, -1], [11, 3]])));
    s.problem = expr(&input.replace("3^2", "3^2*(0^0)"));
    s.steps[0].before = s.problem.clone();
    assert!(!verify(&s).passed());
}

#[test]
fn complex_inverse_requires_the_exact_determinant_guard() {
    let opts = Opts::new().with_allow_complex(true);
    for (input, count) in [
        (r"{mat({mat_row({1},{\i})},{mat_row({3},{4})})^(-1)}", 0),
        ("{mat({mat_row({a},{1})},{mat_row({-1},{a})})^(-1)}", 1),
    ] {
        let s = solve(&expr(input), &opts).unwrap();
        assert_eq!(s.domain.base_set, BaseSet::Complex);
        assert!(verify(&s).passed());
        guards(&s, count);
    }
}
