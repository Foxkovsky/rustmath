//! Adversarial verifier soundness tests for vertical poles, domain checks,
//! undefined constant reductions, and deep-tower DoS budgets.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    AsymptoteKind, Constraint, Domain, Expr, FuncKind, MathConst, Obligation, Parity, RelOp,
    SymbolId, VerifyFailure,
};
use math_core::verify::fixtures::{asymptote, expression_answer, function_analysis_answer, step};
use math_core::verify::{VerificationContext, verify_step};

fn assert_rejects_vertical(problem: Expr, constraints: &[Constraint], parity: Parity, point: Expr) {
    let x = SymbolId::new("x");
    let sx = Expr::sym("x");
    let mut domain = Domain::real();
    for c in constraints {
        domain.insert(c.clone());
    }
    let forged = function_analysis_answer(
        "x",
        domain.clone(),
        Vec::new(),
        None,
        parity,
        vec![asymptote(
            AsymptoteKind::Vertical,
            Expr::rel(RelOp::Eq, sx, point),
        )],
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    let vars = vec![x.clone()];
    let ctx = VerificationContext::new(&problem, Some(&x), &vars, &domain, Some(&forged));
    let check = step(
        "forged",
        problem.clone(),
        problem.clone(),
        Obligation::FunctionAnalysisCheck,
    );
    assert_eq!(
        verify_step(&ctx, &check, 0).failure,
        Some(VerifyFailure::FunctionAnalysisMismatch),
        "verifier must reject forged vertical asymptote for {problem}"
    );
}

fn assert_rejects_vertical_zero(problem: Expr, constraints: &[Constraint], parity: Parity) {
    assert_rejects_vertical(problem, constraints, parity, Expr::int(0));
}

fn neg(e: Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), e])
}

fn rejects_id(lhs: Expr, rhs: Expr) {
    let domain = Domain::real();
    let ans = expression_answer(rhs.clone());
    let ctx = VerificationContext::new(&lhs, None, &[], &domain, Some(&ans));
    let s = step(
        "forged-id",
        lhs.clone(),
        rhs.clone(),
        Obligation::ExprIdentity,
    );
    assert!(
        verify_step(&ctx, &s, 0).failure.is_some(),
        "expected rejection for {lhs} = {rhs}"
    );
}

fn f1(k: FuncKind, a: Expr) -> Expr {
    Expr::func(k, vec![a])
}

fn add(a: Expr, b: Expr) -> Expr {
    Expr::add(vec![a, b])
}

fn mul(a: Expr, b: Expr) -> Expr {
    Expr::mul(vec![a, b])
}

fn pow(a: Expr, b: Expr) -> Expr {
    Expr::pow(a, b)
}

#[test]
fn verifier_rejects_forged_log_power_asymptotes() {
    let (sx, lnx) = (Expr::sym("x"), Expr::ln(Expr::sym("x")));
    let (pos_x, nz_ln) = (
        Constraint::positive(sx.clone()),
        Constraint::non_zero(lnx.clone()),
    );
    let two_x = mul(Expr::int(2), sx.clone());
    let p = |e, c: &[Constraint]| assert_rejects_vertical_zero(e, c, Parity::Neither);
    p(
        pow(lnx.clone(), Expr::int(0)),
        &[pos_x.clone(), nz_ln.clone()],
    );
    p(
        pow(lnx.clone(), add(Expr::int(1), Expr::int(-2))),
        &[pos_x.clone(), nz_ln.clone()],
    );
    let pos_only = std::slice::from_ref(&pos_x);
    p(pow(Expr::int(2), lnx.clone()), pos_only);
    p(
        Expr::mul(vec![sx.clone(), lnx.clone(), Expr::log10(sx.clone())]),
        pos_only,
    );
    p(
        mul(lnx.clone(), pow(lnx.clone(), Expr::int(-1))),
        &[pos_x.clone(), nz_ln],
    );
    p(
        pow(lnx.clone(), Expr::rat(1, 2)),
        &[pos_x.clone(), Constraint::non_negative(lnx.clone())],
    );
    p(
        pow(lnx.clone(), Expr::Const(MathConst::Pi)),
        &[pos_x.clone(), Constraint::positive(lnx.clone())],
    );
    p(
        f1(FuncKind::Sqrt, lnx.clone()),
        &[pos_x.clone(), Constraint::non_negative(lnx.clone())],
    );
    p(f1(FuncKind::Atan, lnx.clone()), pos_only);
    p(f1(FuncKind::Sin, lnx.clone()), pos_only);
    p(
        Expr::log(sx, Expr::int(1)),
        &[
            pos_x.clone(),
            Constraint::non_zero(add(Expr::int(1), Expr::int(-1))),
        ],
    );
    p(
        add(Expr::ln(two_x.clone()), neg(lnx)),
        &[pos_x, Constraint::positive(two_x)],
    );
}

#[test]
fn verifier_rejects_forged_domain_side_and_abs_asymptotes() {
    let (sx, lnx) = (Expr::sym("x"), Expr::ln(Expr::sym("x")));
    let (pos_x, neg_x) = (Constraint::positive(sx.clone()), neg(sx.clone()));
    let neg_x2 = neg(pow(sx.clone(), Expr::int(2)));
    let abs_x = f1(FuncKind::Abs, sx.clone());
    let x_m_2abs = add(sx.clone(), mul(Expr::int(-2), abs_x.clone()));
    let x2_m_abs = add(pow(sx.clone(), Expr::int(2)), neg(abs_x));
    let z_x = add(sx, neg_x.clone());
    let sq_nx = f1(FuncKind::Sqrt, neg_x.clone());
    let v = assert_rejects_vertical_zero;
    v(
        Expr::ln(neg_x2.clone()),
        &[Constraint::positive(neg_x2.clone())],
        Parity::Even,
    );
    v(
        Expr::ln(x_m_2abs.clone()),
        &[Constraint::positive(x_m_2abs)],
        Parity::Neither,
    );
    v(
        Expr::ln(x2_m_abs.clone()),
        &[Constraint::positive(x2_m_abs)],
        Parity::Even,
    );
    v(
        add(lnx.clone(), sq_nx.clone()),
        &[pos_x.clone(), Constraint::non_negative(neg_x.clone())],
        Parity::Neither,
    );
    v(
        mul(add(Expr::int(1), sq_nx), lnx.clone()),
        &[pos_x.clone(), Constraint::non_negative(neg_x)],
        Parity::Neither,
    );
    v(
        add(lnx, f1(FuncKind::Sqrt, neg_x2.clone())),
        &[pos_x, Constraint::non_negative(neg_x2)],
        Parity::Neither,
    );
    v(
        f1(FuncKind::Cot, z_x.clone()),
        &[Constraint::non_zero(f1(FuncKind::Sin, z_x))],
        Parity::Odd,
    );
}

#[test]
fn verifier_rejects_nonpositive_power_cancel_and_zero_recip_forgeries() {
    let e = Expr::Const(MathConst::E);
    let neg_e = neg(e.clone());
    let inv_e = Expr::pow(e.clone(), Expr::int(-1));
    let m1 = Expr::int(-1);
    rejects_id(
        mul(
            pow(pow(neg_e.clone(), Expr::int(2)), Expr::rat(1, 2)),
            inv_e.clone(),
        ),
        m1.clone(),
    );
    rejects_id(
        mul(
            pow(pow(neg_e, Expr::rat(1, 2)), Expr::int(2)),
            inv_e.clone(),
        ),
        m1.clone(),
    );
    let mut zero_terms = vec![Expr::int(1); 130];
    zero_terms.push(Expr::int(-130));
    rejects_id(
        pow(pow(Expr::add(zero_terms), m1.clone()), m1.clone()),
        Expr::int(0),
    );
    let s1 = f1(FuncKind::Sin, Expr::int(1));
    rejects_id(
        pow(pow(add(s1.clone(), neg(s1)), m1.clone()), m1.clone()),
        Expr::int(0),
    );
    rejects_id(
        mul(pow(pow(mul(Expr::int(0), e), m1.clone()), m1), inv_e),
        Expr::int(0),
    );
}

#[test]
fn verifier_rejects_undefined_affine_zero_pow_and_trig_pole_forgeries() {
    let e = Expr::Const(MathConst::E);
    let inf = Expr::Const(MathConst::Infinity);
    let inf_diff = add(inf.clone(), neg(inf));
    rejects_id(Expr::ln(add(Expr::int(1), inf_diff.clone())), Expr::int(0));
    rejects_id(pow(e.clone(), inf_diff), Expr::int(1));
    let log_zero = add(
        mul(Expr::int(2), Expr::ln(Expr::int(2))),
        neg(Expr::ln(Expr::int(4))),
    );
    let z0 = pow(pow(log_zero, Expr::int(2)), Expr::int(0));
    rejects_id(Expr::log(add(Expr::int(1), z0), Expr::int(1)), Expr::int(0));
    let c = Expr::add(vec![
        Expr::ln(Expr::int(4)),
        mul(Expr::int(-2), Expr::ln(Expr::int(2))),
        mul(Expr::rat(1, 2), Expr::Const(MathConst::Pi)),
    ]);
    let tan_c = f1(FuncKind::Tan, c.clone());
    let forged_tan = add(
        Expr::ln(Expr::sym("x")),
        mul(f1(FuncKind::Sin, Expr::int(0)), tan_c.clone()),
    );
    assert_rejects_vertical_zero(
        forged_tan,
        &[
            Constraint::positive(Expr::sym("x")),
            Constraint::non_zero(f1(FuncKind::Cos, c)),
        ],
        Parity::Neither,
    );
    rejects_id(
        Expr::ln(Expr::add(vec![
            Expr::int(1),
            tan_c.clone(),
            neg(tan_c.clone()),
        ])),
        Expr::int(0),
    );
    rejects_id(pow(e, add(tan_c.clone(), neg(tan_c))), Expr::int(1));
    assert_rejects_vertical(
        Expr::ln(Expr::sym("x")),
        &[Constraint::positive(Expr::sym("x"))],
        Parity::Neither,
        add(Expr::sym("y"), neg(Expr::sym("y"))),
    );
}

#[test]
fn verifier_rejects_zero_pow_and_trig_exp_undefined_forgeries() {
    let asin2 = f1(FuncKind::Asin, Expr::int(2));
    let half_pi = mul(Expr::rat(1, 2), Expr::Const(MathConst::Pi));
    let z00 = pow(Expr::int(0), Expr::int(0));
    rejects_id(
        f1(
            FuncKind::Cos,
            add(half_pi.clone(), mul(Expr::int(0), asin2.clone())),
        ),
        Expr::int(0),
    );
    rejects_id(
        pow(Expr::Const(MathConst::E), add(asin2.clone(), neg(asin2))),
        Expr::int(1),
    );
    rejects_id(pow(Expr::Const(MathConst::I), Expr::int(0)), Expr::int(1));
    assert_rejects_vertical(
        Expr::ln(Expr::sym("x")),
        &[Constraint::positive(Expr::sym("x"))],
        Parity::Neither,
        Expr::ln(z00),
    );
    assert_rejects_vertical(
        f1(FuncKind::Tan, Expr::sym("x")),
        &[Constraint::non_zero(f1(FuncKind::Cos, Expr::sym("x")))],
        Parity::Odd,
        add(half_pi, mul(Expr::int(0), Expr::ln(Expr::int(-1)))),
    );
    let rel_eq = Expr::rel(RelOp::Eq, Expr::int(2), Expr::int(1));
    rejects_id(add(Expr::int(0), rel_eq.clone()), Expr::int(1));
    assert_rejects_vertical(
        pow(add(Expr::sym("x"), Expr::int(-1)), Expr::int(-1)),
        &[Constraint::non_zero(add(Expr::sym("x"), Expr::int(-1)))],
        Parity::Neither,
        rel_eq,
    );
}

#[test]
fn verifier_rejects_symbolic_wrapper_undefined_forgeries() {
    let asin2 = f1(FuncKind::Asin, Expr::int(2));
    let half_pi = mul(Expr::rat(1, 2), Expr::Const(MathConst::Pi));
    let x_asin2 = add(Expr::sym("x"), asin2.clone());
    let sin_x_asin2 = f1(FuncKind::Sin, x_asin2.clone());
    rejects_id(
        f1(
            FuncKind::Cos,
            add(half_pi.clone(), mul(Expr::int(0), x_asin2)),
        ),
        Expr::int(0),
    );
    rejects_id(
        pow(
            Expr::Const(MathConst::E),
            add(sin_x_asin2.clone(), neg(sin_x_asin2.clone())),
        ),
        Expr::int(1),
    );
    rejects_id(
        f1(
            FuncKind::Cos,
            Expr::add(vec![half_pi.clone(), sin_x_asin2.clone(), neg(sin_x_asin2)]),
        ),
        Expr::int(0),
    );
    let bad_arg = Expr::add(vec![
        Expr::sym("x"),
        mul(Expr::int(0), pow(Expr::sym("x"), Expr::int(-1))),
        mul(Expr::int(0), add(Expr::sym("y"), asin2)),
    ]);
    assert_rejects_vertical(
        f1(FuncKind::Tan, bad_arg.clone()),
        &[
            Constraint::non_zero(Expr::sym("x")),
            Constraint::non_zero(f1(FuncKind::Cos, bad_arg)),
            // Exercise the pole checker even if the forged domain claims asin(2) is defined.
            Constraint::non_negative(add(Expr::int(1), neg(pow(Expr::int(2), Expr::int(2))))),
        ],
        Parity::Neither,
        half_pi,
    );
}

#[test]
fn deep_constant_power_and_log_towers_do_not_hang_verifier() {
    let (mut power, mut log_t, mut mul_e, mut log_b, mut exp_ln) = (
        Expr::Const(MathConst::Pi),
        Expr::Const(MathConst::Pi),
        Expr::Const(MathConst::Pi),
        Expr::Const(MathConst::Pi),
        neg(Expr::Const(MathConst::Pi)),
    );
    for _ in 0..30 {
        power = pow(Expr::int(2), power);
        log_t = Expr::ln(log_t);
        mul_e = mul(
            pow(Expr::Const(MathConst::E), mul_e),
            Expr::Const(MathConst::E),
        );
        log_b = Expr::log(Expr::int(2), log_b);
        exp_ln = pow(Expr::Const(MathConst::E), Expr::ln(exp_ln));
    }
    let (domain, answer) = (Domain::real(), expression_answer(Expr::int(0)));
    for (label, expr) in [
        ("power", power),
        ("log", log_t),
        ("mul_exp", mul_e),
        ("log_base", log_b),
        ("exp_ln", exp_ln),
    ] {
        let start = std::time::Instant::now();
        let ctx = VerificationContext::new(&expr, None, &[], &domain, Some(&answer));
        let check = step(
            "budget-check",
            expr.clone(),
            Expr::int(0),
            Obligation::ExprIdentity,
        );
        assert!(verify_step(&ctx, &check, 0).failure.is_some());
        assert!(start.elapsed().as_secs() < 2, "{label} tower > 2s");
    }
}
