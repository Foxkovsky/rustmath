//! End-to-end verification of higher-degree binomial and trinomial power inequalities.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, BaseSet, Bound, Confidence, Expr, Interval, MethodId, Opts};
use math_core::{parse_protocol, solve, to_expr, verify};

fn solve_intervals(input: &str) -> Vec<Interval> {
    let parsed = parse_protocol(input).unwrap();
    let expr = to_expr(&parsed).unwrap();
    let sol = solve(&expr, &Opts::default()).unwrap();
    let report = verify(&sol);
    assert!(report.passed(), "{input}: {report:?}");
    assert_eq!(sol.confidence, Confidence::Proved, "{input}");
    assert_eq!(sol.method, MethodId::InequalitySignChart, "{input}");
    assert!(
        !sol.steps.is_empty(),
        "{input}: expected non-empty derivation"
    );
    match sol.answer {
        Answer::IntervalSet { intervals, .. } => intervals,
        other => panic!("{input}: expected IntervalSet, got {other:?}"),
    }
}

fn root(n: i64, r: Expr) -> Expr {
    Expr::root(Expr::int(n), r)
}

fn neg(e: Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), e])
}

#[test]
fn binomial_odd_and_even_power_inequalities_solve_and_verify() {
    // 3x^5 - 10 > 0  =>  (root(5, 10/3), +inf)
    assert_eq!(
        solve_intervals("{3*x^5-10>0}"),
        vec![Interval::new(Bound::open(root(5, Expr::rat(10, 3))), Bound::pos_inf()).unwrap()]
    );
    // 4x^5 + 5 <= 0  =>  (-inf, -root(5, 5/4)]
    assert_eq!(
        solve_intervals("{4*x^5+5<=0}"),
        vec![
            Interval::new(
                Bound::neg_inf(),
                Bound::closed(neg(root(5, Expr::rat(5, 4))))
            )
            .unwrap()
        ]
    );
    // 5x^6 - 30 >= 0  =>  (-inf, -root(6, 6)] U [root(6, 6), +inf)
    let r6 = root(6, Expr::int(6));
    assert_eq!(
        solve_intervals("{5*x^6-30>=0}"),
        vec![
            Interval::new(Bound::neg_inf(), Bound::closed(neg(r6.clone()))).unwrap(),
            Interval::new(Bound::closed(r6), Bound::pos_inf()).unwrap(),
        ]
    );
    // 8x^6 - 7 < 0  =>  (-root(6, 7/8), root(6, 7/8))
    let r78 = root(6, Expr::rat(7, 8));
    assert_eq!(
        solve_intervals("{8*x^6-7<0}"),
        vec![Interval::new(Bound::open(neg(r78.clone())), Bound::open(r78)).unwrap()]
    );
}

#[test]
fn trinomial_higher_degree_power_inequalities_solve_and_verify() {
    // x^8 - 5x^4 + 6 >= 0  =>  (-inf, -root(4,3)] U [-root(4,2), root(4,2)] U [root(4,3), +inf)
    let r2 = root(4, Expr::int(2));
    let r3 = root(4, Expr::int(3));
    assert_eq!(
        solve_intervals("{x^8-5*x^4+6>=0}"),
        vec![
            Interval::new(Bound::neg_inf(), Bound::closed(neg(r3.clone()))).unwrap(),
            Interval::new(Bound::closed(neg(r2.clone())), Bound::closed(r2)).unwrap(),
            Interval::new(Bound::closed(r3), Bound::pos_inf()).unwrap(),
        ]
    );
    // x^6 + x^3 - 42 < 0  =>  (-root(3, 7), root(3, 6))
    assert_eq!(
        solve_intervals("{x^6+x^3-42<0}"),
        vec![
            Interval::new(
                Bound::open(neg(root(3, Expr::int(7)))),
                Bound::open(root(3, Expr::int(6))),
            )
            .unwrap()
        ]
    );
    // x^12 - x^6 - 20 < 0  =>  (-root(6, 5), root(6, 5))
    let r5 = root(6, Expr::int(5));
    assert_eq!(
        solve_intervals("{x^12-x^6-20<0}"),
        vec![Interval::new(Bound::open(neg(r5.clone())), Bound::open(r5)).unwrap()]
    );
    // x^14 + 7x^7 + 12 >= 0  =>  (-inf, -root(7, 4)] U [-root(7, 3), +inf)
    assert_eq!(
        solve_intervals("{x^14+7*x^7+12>=0}"),
        vec![
            Interval::new(Bound::neg_inf(), Bound::closed(neg(root(7, Expr::int(4))))).unwrap(),
            Interval::new(Bound::closed(neg(root(7, Expr::int(3)))), Bound::pos_inf()).unwrap(),
        ]
    );
}

#[test]
fn power_ineq_handles_no_solution_all_reals_and_rejects_forged_intervals() {
    // x^6 + 5 < 0  =>  NoSolution
    let parsed = parse_protocol("{x^6+5<0}").unwrap();
    let sol = solve(&to_expr(&parsed).unwrap(), &Opts::default()).unwrap();
    assert!(verify(&sol).passed());
    assert_eq!(
        sol.answer,
        Answer::NoSolution {
            base_set: BaseSet::Real
        }
    );

    // x^8 + 3x^4 + 2 > 0  =>  (-inf, +inf)
    assert_eq!(
        solve_intervals("{x^8+3*x^4+2>0}"),
        vec![Interval::all_reals()]
    );

    // Adversarial: forging closed endpoints or wrong radicand on 8x^6 - 7 < 0 must fail verify()
    let parsed_8 = parse_protocol("{8*x^6-7<0}").unwrap();
    let mut forged = solve(&to_expr(&parsed_8).unwrap(), &Opts::default()).unwrap();
    let r_bad = root(6, Expr::rat(7, 8));
    forged.answer = Answer::IntervalSet {
        var: math_core::ast::SymbolId::new("x"),
        intervals: vec![
            Interval::new(Bound::closed(neg(r_bad.clone())), Bound::closed(r_bad)).unwrap(),
        ],
    };
    assert!(
        !verify(&forged).passed(),
        "forged closed endpoints on strict power inequality must be rejected"
    );

    let mut forged_rad = solve(&to_expr(&parsed_8).unwrap(), &Opts::default()).unwrap();
    let r_wrong = root(6, Expr::rat(5, 8));
    forged_rad.answer = Answer::IntervalSet {
        var: math_core::ast::SymbolId::new("x"),
        intervals: vec![
            Interval::new(Bound::open(neg(r_wrong.clone())), Bound::open(r_wrong)).unwrap(),
        ],
    };
    assert!(
        !verify(&forged_rad).passed(),
        "forged radicand on power inequality must be rejected"
    );
}
