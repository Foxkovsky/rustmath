//! Stage 3C regression suite: direct Laplace (trig/hyp linearization, phase shift,
//! convolutions, `integral_0^t h(tau)/tau dtau`) and full partial-fraction inverse Laplace.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Confidence, Expr, FuncKind, MathConst, Opts, Solution, SymbolId};
use math_core::{solve, verify};

fn solve_verified(expr: &Expr) -> Solution {
    let sol = solve(expr, &Opts::new()).unwrap_or_else(|e| panic!("failed on {expr}: {e:?}"));
    let report = verify(&sol);
    assert!(report.passed(), "verification failed on {expr}: {report:?}");
    assert_eq!(sol.confidence, Confidence::Proved);
    sol
}

fn assert_forged_rejected(sol: &Solution) {
    let mut forged = sol.clone();
    if let Answer::Expr(ref mut e) = forged.answer {
        *e = Expr::add(vec![e.clone(), Expr::int(1)]);
    }
    assert!(
        !verify(&forged).passed(),
        "forged +1 Laplace answer must be rejected by verifier"
    );
}

fn lap(body: Expr) -> Expr {
    Expr::func(
        FuncKind::Laplace,
        vec![body, Expr::sym("t"), Expr::sym("s")],
    )
}

fn ilap(body: Expr) -> Expr {
    Expr::func(
        FuncKind::InvLaplace,
        vec![body, Expr::sym("s"), Expr::sym("t")],
    )
}

fn int0t(body: Expr) -> Expr {
    Expr::integral(
        body,
        Some(SymbolId::new("tau")),
        Some((Expr::int(0), Expr::sym("t"))),
    )
}

#[test]
fn direct_laplace_trig_hyp_linearization_and_phase_shift() {
    let t = Expr::sym("t");
    let a = Expr::sym("a");
    let e = Expr::constant(MathConst::E);

    let cases = vec![
        // d4_14_21: cos^2(t)
        Expr::pow(Expr::func(FuncKind::Cos, vec![t.clone()]), Expr::int(2)),
        // d4_14_22: sin^2(t - a)
        Expr::pow(
            Expr::func(
                FuncKind::Sin,
                vec![Expr::add(vec![
                    t.clone(),
                    Expr::mul(vec![Expr::int(-1), a]),
                ])],
            ),
            Expr::int(2),
        ),
        // d4_14_23: sinh^3(t)
        Expr::pow(Expr::func(FuncKind::Sinh, vec![t.clone()]), Expr::int(3)),
        // d4_14_24: cosh(t) * sin(t)
        Expr::mul(vec![
            Expr::func(FuncKind::Cosh, vec![t.clone()]),
            Expr::func(FuncKind::Sin, vec![t.clone()]),
        ]),
        // d4_14_25: sinh(3t) * cos(2t)
        Expr::mul(vec![
            Expr::func(
                FuncKind::Sinh,
                vec![Expr::mul(vec![Expr::int(3), t.clone()])],
            ),
            Expr::func(
                FuncKind::Cos,
                vec![Expr::mul(vec![Expr::int(2), t.clone()])],
            ),
        ]),
        // d4_14_32: e^(-t) * sin^2(t)
        Expr::mul(vec![
            Expr::pow(e.clone(), Expr::mul(vec![Expr::int(-1), t.clone()])),
            Expr::pow(Expr::func(FuncKind::Sin, vec![t.clone()]), Expr::int(2)),
        ]),
        // d4_14_34: t * e^(-t) * sin(t)
        Expr::mul(vec![
            t.clone(),
            Expr::pow(e.clone(), Expr::mul(vec![Expr::int(-1), t.clone()])),
            Expr::func(FuncKind::Sin, vec![t.clone()]),
        ]),
        // d4_14_35: t * e^(-t) * sinh(t)
        Expr::mul(vec![
            t.clone(),
            Expr::pow(e, Expr::mul(vec![Expr::int(-1), t.clone()])),
            Expr::func(FuncKind::Sinh, vec![t]),
        ]),
    ];
    for body in cases {
        let sol = solve_verified(&lap(body));
        assert_forged_rejected(&sol);
    }
}

#[test]
fn direct_laplace_convolutions() {
    let t = Expr::sym("t");
    let tau = Expr::sym("tau");
    let e = Expr::constant(MathConst::E);
    let t_minus_tau = Expr::add(vec![t, Expr::mul(vec![Expr::int(-1), tau.clone()])]);
    let cases = vec![
        // d4_14_36: int_0^t e^(-(t-tau)/2) * tau dtau
        int0t(Expr::mul(vec![
            Expr::pow(
                e.clone(),
                Expr::mul(vec![
                    Expr::int(-1),
                    Expr::pow(Expr::int(2), Expr::int(-1)),
                    t_minus_tau.clone(),
                ]),
            ),
            tau.clone(),
        ])),
        // d4_14_37: int_0^t (t - tau)^2 * cos(2*tau) dtau
        int0t(Expr::mul(vec![
            Expr::pow(t_minus_tau.clone(), Expr::int(2)),
            Expr::func(
                FuncKind::Cos,
                vec![Expr::mul(vec![Expr::int(2), tau.clone()])],
            ),
        ])),
        // d4_14_38: int_0^t tau * e^(t - tau) * sin(t - tau) dtau
        int0t(Expr::mul(vec![
            tau,
            Expr::pow(e, t_minus_tau.clone()),
            Expr::func(FuncKind::Sin, vec![t_minus_tau]),
        ])),
    ];
    for body in cases {
        let sol = solve_verified(&lap(body));
        assert_forged_rejected(&sol);
    }
}

#[test]
fn direct_laplace_div_var_integrals() {
    let tau = Expr::sym("tau");
    let alpha = Expr::sym("alpha");
    let beta = Expr::sym("beta");
    let e = Expr::constant(MathConst::E);
    let inv_tau = Expr::pow(tau.clone(), Expr::int(-1));
    let cases = vec![
        // d4_14_39: int_0^t (cosh(tau) - 1)/tau dtau
        int0t(Expr::mul(vec![
            Expr::add(vec![
                Expr::func(FuncKind::Cosh, vec![tau.clone()]),
                Expr::int(-1),
            ]),
            inv_tau.clone(),
        ])),
        // d4_14_40: int_0^t (1 - e^(-tau))/tau dtau
        int0t(Expr::mul(vec![
            Expr::add(vec![
                Expr::int(1),
                Expr::mul(vec![
                    Expr::int(-1),
                    Expr::pow(e.clone(), Expr::mul(vec![Expr::int(-1), tau.clone()])),
                ]),
            ]),
            inv_tau.clone(),
        ])),
        // d4_14_41: int_0^t sinh(tau)/tau dtau
        int0t(Expr::mul(vec![
            Expr::func(FuncKind::Sinh, vec![tau.clone()]),
            inv_tau.clone(),
        ])),
        // d4_14_42: int_0^t (cos(beta*tau) - cos(alpha*tau))/tau dtau
        int0t(Expr::mul(vec![
            Expr::add(vec![
                Expr::func(
                    FuncKind::Cos,
                    vec![Expr::mul(vec![beta.clone(), tau.clone()])],
                ),
                Expr::mul(vec![
                    Expr::int(-1),
                    Expr::func(
                        FuncKind::Cos,
                        vec![Expr::mul(vec![alpha.clone(), tau.clone()])],
                    ),
                ]),
            ]),
            inv_tau.clone(),
        ])),
        // d4_14_43: int_0^t (e^(beta*tau) - e^(alpha*tau))/tau dtau
        int0t(Expr::mul(vec![
            Expr::add(vec![
                Expr::pow(e.clone(), Expr::mul(vec![beta, tau.clone()])),
                Expr::mul(vec![
                    Expr::int(-1),
                    Expr::pow(e, Expr::mul(vec![alpha, tau])),
                ]),
            ]),
            inv_tau,
        ])),
    ];
    for body in cases {
        let sol = solve_verified(&lap(body));
        assert_forged_rejected(&sol);
    }
}

#[test]
fn inverse_laplace_full_partial_fractions() {
    let s = Expr::sym("s");
    let inv = |e: Expr| Expr::pow(e, Expr::int(-1));
    let s2 = Expr::pow(s.clone(), Expr::int(2));
    let s3 = Expr::pow(s.clone(), Expr::int(3));
    let s4 = Expr::pow(s.clone(), Expr::int(4));
    let s5 = Expr::pow(s.clone(), Expr::int(5));
    let s6 = Expr::pow(s.clone(), Expr::int(6));

    let cases = vec![
        // d4_14_77: 1 / (s^3 + 2s^2 + s)
        inv(Expr::add(vec![
            s3.clone(),
            Expr::mul(vec![Expr::int(2), s2.clone()]),
            s.clone(),
        ])),
        // d4_14_78: 1 / (s^2 * (s^2 + 1))
        inv(Expr::mul(vec![
            s2.clone(),
            Expr::add(vec![s2.clone(), Expr::int(1)]),
        ])),
        // d4_14_79: (2s + 3) / (s^3 + 4s^2 + 5s)
        Expr::mul(vec![
            Expr::add(vec![Expr::mul(vec![Expr::int(2), s.clone()]), Expr::int(3)]),
            inv(Expr::add(vec![
                s3.clone(),
                Expr::mul(vec![Expr::int(4), s2.clone()]),
                Expr::mul(vec![Expr::int(5), s.clone()]),
            ])),
        ]),
        // d4_14_80: s / ((s^2 - 4)*(s^2 + 1))
        Expr::mul(vec![
            s.clone(),
            inv(Expr::mul(vec![
                Expr::add(vec![s2.clone(), Expr::int(-4)]),
                Expr::add(vec![s2.clone(), Expr::int(1)]),
            ])),
        ]),
        // d4_14_82: s / (s^3 + 1) (irrational sqrt(3)/2 frequency!)
        Expr::mul(vec![
            s.clone(),
            inv(Expr::add(vec![s3.clone(), Expr::int(1)])),
        ]),
        // d4_14_83: s / (s^4 + 4)
        Expr::mul(vec![
            s.clone(),
            inv(Expr::add(vec![s4.clone(), Expr::int(4)])),
        ]),
        // d4_14_96: 1 / (s^4 - 1)^2 (repeated linear + repeated quadratic)
        Expr::pow(Expr::add(vec![s4.clone(), Expr::int(-1)]), Expr::int(-2)),
        // d4_14_99: s^5 / (s^6 - 1)
        Expr::mul(vec![s5, inv(Expr::add(vec![s6, Expr::int(-1)]))]),
        // d4_14_100: s^3 / (s^2 + 1)^3 (cubic irreducible quadratic!)
        Expr::mul(vec![
            s3.clone(),
            Expr::pow(Expr::add(vec![s2.clone(), Expr::int(1)]), Expr::int(-3)),
        ]),
        // d4_14_104: s^3 / ((s^4 - 1)*(s^4 + 4))
        Expr::mul(vec![
            s3,
            inv(Expr::mul(vec![
                Expr::add(vec![s4.clone(), Expr::int(-1)]),
                Expr::add(vec![s4, Expr::int(4)]),
            ])),
        ]),
    ];
    for body in cases {
        let sol = solve_verified(&ilap(body));
        assert_forged_rejected(&sol);
    }
}
