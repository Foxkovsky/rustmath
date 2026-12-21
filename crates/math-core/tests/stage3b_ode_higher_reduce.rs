//! Stage 3B regression suite: order reduction (direct quadrature & missing `y`),
//! hyperbolic / damped-trig 2nd-order forcing, and 3rd/4th-order forced ODEs + IVPs.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, Confidence, Expr, FuncKind, MathConst, OdeForm, OdeSolution, Opts, RelOp, Solution,
    SymbolId,
};
use math_core::{solve, verify};

fn solve_verified(expr: &Expr) -> Solution {
    let sol = solve(expr, &Opts::new()).unwrap_or_else(|e| panic!("failed on {expr}: {e:?}"));
    let report = verify(&sol);
    assert!(report.passed(), "verification failed on {expr}: {report:?}");
    assert_eq!(sol.confidence, Confidence::Proved);
    sol
}

fn ode_answer(sol: &Solution) -> &OdeSolution {
    match &sol.answer {
        Answer::Ode(v) => v,
        other => panic!("expected Ode answer, got {other:?}"),
    }
}

fn assert_forged_rejected(sol: &Solution) {
    let mut forged = sol.clone();
    if let Answer::Ode(ref mut o) = forged.answer
        && let Expr::Rel(RelOp::Eq, lhs, rhs) = &o.relation
    {
        o.relation = Expr::rel(
            RelOp::Eq,
            lhs.as_ref().clone(),
            Expr::add(vec![rhs.as_ref().clone(), Expr::int(1)]),
        );
    }
    assert!(
        !verify(&forged).passed(),
        "forged +1 ODE answer must be rejected by verifier"
    );
}

fn dy(k: u8) -> Expr {
    Expr::deriv(Expr::sym("y"), Some(SymbolId::new("x")), k)
}

fn ic_y(k: u8, pt: i64, val: i64) -> Expr {
    Expr::rel(
        RelOp::Eq,
        Expr::func_call(SymbolId::new("y"), k, vec![Expr::int(pt)]),
        Expr::int(val),
    )
}

#[test]
fn direct_quadrature_general_and_ivp() {
    let x = Expr::sym("x");
    // sch_19_86: y'' = 24/x^3, y(1) = 0, y'(1) = -12
    let p1 = Expr::system(vec![
        Expr::rel(
            RelOp::Eq,
            dy(2),
            Expr::mul(vec![Expr::int(24), Expr::pow(x.clone(), Expr::int(-3))]),
        ),
        ic_y(0, 1, 0),
        ic_y(1, 1, -12),
    ]);
    let s1 = solve_verified(&p1);
    assert_eq!(ode_answer(&s1).form, OdeForm::Particular);
    assert_forged_rejected(&s1);

    // d4_10_245: y'' = x * e^x, y(0) = 1, y'(0) = 0
    let p2 = Expr::system(vec![
        Expr::rel(
            RelOp::Eq,
            dy(2),
            Expr::mul(vec![
                x.clone(),
                Expr::pow(Expr::constant(MathConst::E), x.clone()),
            ]),
        ),
        ic_y(0, 0, 1),
        ic_y(1, 0, 0),
    ]);
    let s2 = solve_verified(&p2);
    assert_eq!(ode_answer(&s2).form, OdeForm::Particular);
    assert_forged_rejected(&s2);

    // d4_10_246: y''' = ln(x)/x^2, y(1) = 0, y'(1) = 1, y''(1) = 2
    let p3 = Expr::system(vec![
        Expr::rel(
            RelOp::Eq,
            dy(3),
            Expr::mul(vec![
                Expr::func(FuncKind::Ln, vec![x.clone()]),
                Expr::pow(x, Expr::int(-2)),
            ]),
        ),
        ic_y(0, 1, 0),
        ic_y(1, 1, 1),
        ic_y(2, 1, 2),
    ]);
    let s3 = solve_verified(&p3);
    assert_eq!(ode_answer(&s3).form, OdeForm::Particular);
    assert_forged_rejected(&s3);
}

#[test]
fn missing_dependent_variable_reduction() {
    let x = Expr::sym("x");
    // sch_46_45: x*y'' + y' = x
    let e1 = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![Expr::mul(vec![x.clone(), dy(2)]), dy(1)]),
        x.clone(),
    );
    let s1 = solve_verified(&e1);
    assert_eq!(ode_answer(&s1).form, OdeForm::Explicit);
    assert_eq!(ode_answer(&s1).constants.len(), 2);

    // x*y''' + y'' = x
    let e2 = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![Expr::mul(vec![x.clone(), dy(3)]), dy(2)]),
        x,
    );
    let s2 = solve_verified(&e2);
    assert_eq!(ode_answer(&s2).constants.len(), 3);
}

#[test]
fn second_order_hyperbolic_and_damped_trig_forcing() {
    let x = Expr::sym("x");
    let t = Expr::sym("t");
    // General form check first: x'' - 9*x = sinh(t)
    let eq_hyp = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![
            Expr::deriv(x.clone(), Some(SymbolId::new("t")), 2),
            Expr::mul(vec![Expr::int(-9), x.clone()]),
        ]),
        Expr::func(FuncKind::Sinh, vec![t.clone()]),
    );
    let sg = solve_verified(&eq_hyp);
    assert_eq!(ode_answer(&sg).form, OdeForm::Explicit);

    // d4_14_115: x'' - 9*x = sinh(t), x(0) = -1, x'(0) = 3
    let prob = Expr::system(vec![
        eq_hyp,
        Expr::rel(
            RelOp::Eq,
            Expr::func_call(SymbolId::new("x"), 0, vec![Expr::int(0)]),
            Expr::int(-1),
        ),
        Expr::rel(
            RelOp::Eq,
            Expr::func_call(SymbolId::new("x"), 1, vec![Expr::int(0)]),
            Expr::int(3),
        ),
    ]);
    let s1 = solve_verified(&prob);
    assert_eq!(ode_answer(&s1).form, OdeForm::Particular);
    assert_forged_rejected(&s1);

    // sch_46_62: y'' + 9*y = e^x * cos(2*x)
    let e2 = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![dy(2), Expr::mul(vec![Expr::int(9), Expr::sym("y")])]),
        Expr::mul(vec![
            Expr::pow(Expr::constant(MathConst::E), x.clone()),
            Expr::func(
                FuncKind::Cos,
                vec![Expr::mul(vec![Expr::int(2), x.clone()])],
            ),
        ]),
    );
    let s2 = solve_verified(&e2);
    assert_eq!(ode_answer(&s2).form, OdeForm::Explicit);
    assert_forged_rejected(&s2);

    // Damped sine forcing: y'' + 4*y = e^(-x) * sin(x)
    let e3 = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![dy(2), Expr::mul(vec![Expr::int(4), Expr::sym("y")])]),
        Expr::mul(vec![
            Expr::pow(
                Expr::constant(MathConst::E),
                Expr::mul(vec![Expr::int(-1), x.clone()]),
            ),
            Expr::func(FuncKind::Sin, vec![x]),
        ]),
    );
    let s3 = solve_verified(&e3);
    assert_eq!(ode_answer(&s3).form, OdeForm::Explicit);
    assert_forged_rejected(&s3);
}

#[test]
fn higher_order_forced_and_ivp_cases() {
    let x = Expr::sym("x");
    let t = Expr::sym("t");
    let dt = |k: u8| Expr::deriv(x.clone(), Some(SymbolId::new("t")), k);
    let ic = |k: u8, val: i64| {
        Expr::rel(
            RelOp::Eq,
            Expr::func_call(SymbolId::new("x"), k, vec![Expr::int(0)]),
            Expr::int(val),
        )
    };

    // d4_14_110: x''' + x = 0, x(0) = 0, x'(0) = -1, x''(0) = 2 (irrational sqrt(3)/2 basis!)
    let p1 = Expr::system(vec![
        Expr::rel(RelOp::Eq, Expr::add(vec![dt(3), x.clone()]), Expr::int(0)),
        ic(0, 0),
        ic(1, -1),
        ic(2, 2),
    ]);
    let s1 = solve_verified(&p1);
    assert_eq!(ode_answer(&s1).form, OdeForm::Particular);
    assert_forged_rejected(&s1);

    // d4_14_116: x''' - x'' = e^t, x(0) = 0, x'(0) = 1, x''(0) = 0 (resonant e^t, mult 1)
    let p2 = Expr::system(vec![
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![dt(3), Expr::mul(vec![Expr::int(-1), dt(2)])]),
            Expr::pow(Expr::constant(MathConst::E), t),
        ),
        ic(0, 0),
        ic(1, 1),
        ic(2, 0),
    ]);
    let s2 = solve_verified(&p2);
    assert_eq!(ode_answer(&s2).form, OdeForm::Particular);
    assert_forged_rejected(&s2);
}

#[test]
fn higher_order_resonant_sinh_and_triple_root_ivp() {
    let x = Expr::sym("x");
    let t = Expr::sym("t");
    let dt = |k: u8| Expr::deriv(x.clone(), Some(SymbolId::new("t")), k);
    let ic = |k: u8, val: i64| {
        Expr::rel(
            RelOp::Eq,
            Expr::func_call(SymbolId::new("x"), k, vec![Expr::int(0)]),
            Expr::int(val),
        )
    };

    // d4_14_117: x^(4) - x = sinh(t), x(0) = 0, x'(0) = 1, x''(0) = 0, x'''(0) = 1 (resonant sinh)
    let p3 = Expr::system(vec![
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![dt(4), Expr::mul(vec![Expr::int(-1), x.clone()])]),
            Expr::func(FuncKind::Sinh, vec![t.clone()]),
        ),
        ic(0, 0),
        ic(1, 1),
        ic(2, 0),
        ic(3, 1),
    ]);
    let s3 = solve_verified(&p3);
    assert_eq!(ode_answer(&s3).form, OdeForm::Particular);
    assert_forged_rejected(&s3);

    // d4_14_118: x''' + 3x'' + 3x' + x = t * e^(-t), x(0)=0, x'(0)=0, x''(0)=0 (triple resonance!)
    let p4 = Expr::system(vec![
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                dt(3),
                Expr::mul(vec![Expr::int(3), dt(2)]),
                Expr::mul(vec![Expr::int(3), dt(1)]),
                x,
            ]),
            Expr::mul(vec![
                t.clone(),
                Expr::pow(
                    Expr::constant(MathConst::E),
                    Expr::mul(vec![Expr::int(-1), t]),
                ),
            ]),
        ),
        ic(0, 0),
        ic(1, 0),
        ic(2, 0),
    ]);
    let s4 = solve_verified(&p4);
    assert_eq!(ode_answer(&s4).form, OdeForm::Particular);
    assert_forged_rejected(&s4);
}
