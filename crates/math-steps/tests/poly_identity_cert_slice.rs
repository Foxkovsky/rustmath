//! End-to-end v4.2 slice: solver -> 8-locale steps -> independent Micro-TCB certificate replay.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertBound, CertError, CertExpr, CertInterval, CertRat,
    CertRelOp, CertificateEnvelope, Claim, Completeness, Conclusion, RootFactor, Verdict, Witness,
    verify_certificate_json,
};
use math_core::ast::{Answer, Bound, Endpoint, Expr, Interval, SymbolId, to_expr};
use math_core::parser::parse_protocol;
use math_core::poly::unipoly::UniPoly;
use math_core::{Opts, solve_with_report};
use math_steps::{Locale, render_solution};

const ALL_LOCALES: [Locale; 8] = [
    Locale::En,
    Locale::Ru,
    Locale::Es,
    Locale::Fr,
    Locale::De,
    Locale::Ar,
    Locale::Zh,
    Locale::Pt,
];

fn expr_to_cert(expr: &Expr) -> CertExpr {
    match expr {
        Expr::Int(n) => CertExpr::Rat {
            value: CertRat::from_int(n.to_i64().unwrap()),
        },
        Expr::Rat(r) => CertExpr::Rat {
            value: CertRat::new(r.numer().to_i64().unwrap(), r.denom().to_i64().unwrap()),
        },
        Expr::Symbol(s) => CertExpr::Var {
            name: s.as_str().to_owned(),
        },
        Expr::Add(items) => items
            .iter()
            .map(expr_to_cert)
            .reduce(|acc, item| CertExpr::Add {
                left: Box::new(acc),
                right: Box::new(item),
            })
            .unwrap(),
        Expr::Mul(items) => items
            .iter()
            .map(expr_to_cert)
            .reduce(|acc, item| CertExpr::Mul {
                left: Box::new(acc),
                right: Box::new(item),
            })
            .unwrap(),
        Expr::Pow(base, exp) => {
            let Expr::Int(k) = exp.as_ref() else {
                panic!("expected nonnegative integer exponent");
            };
            CertExpr::Pow {
                base: Box::new(expr_to_cert(base)),
                exp: u32::try_from(k.to_i64().unwrap()).unwrap(),
            }
        }
        other => panic!("unsupported polynomial expr node: {other:?}"),
    }
}

fn poly_witness(expr: &Expr, var: &SymbolId) -> Vec<CertRat> {
    let poly = UniPoly::from_expr(expr, var).unwrap().unwrap();
    let mut coeffs: Vec<CertRat> = poly
        .coeffs()
        .iter()
        .map(|r| CertRat::new(r.numer().to_i64().unwrap(), r.denom().to_i64().unwrap()))
        .collect();
    while coeffs.last().is_some_and(|c| c.num == 0) {
        coeffs.pop();
    }
    coeffs
}

#[test]
fn polynomial_identity_slice_renders_all_locales_and_replays_independently() {
    let parsed = parse_protocol("{(2*x-3)^2-(x+1)*(x-1)}").unwrap();
    let problem = to_expr(&parsed).unwrap();
    let (solution, report) = solve_with_report(&problem, &Opts::default()).unwrap();
    assert!(report.passed());
    let Answer::Expr(ref expanded) = solution.answer else {
        panic!("expected expanded polynomial expression answer");
    };

    for locale in ALL_LOCALES {
        let rendered = render_solution(&solution, locale).unwrap();
        assert!(!rendered.steps.is_empty(), "empty steps for {locale:?}");
        assert!(!rendered.answer.is_empty(), "empty answer for {locale:?}");
    }

    let lhs = expr_to_cert(&solution.problem);
    let rhs = expr_to_cert(expanded);
    let claim = Claim {
        problem: CertExpr::Eq {
            lhs: Box::new(lhs.clone()),
            rhs: Box::new(rhs.clone()),
        },
        targets: vec!["x".to_owned()],
        base_set: BaseSet::Rationals,
        domain_restrictions: Vec::new(),
        assumptions: Vec::new(),
        conclusion: Conclusion::Identity { lhs, rhs },
        completeness: Completeness::Complete,
    };
    let witness_coeffs = poly_witness(expanded, &SymbolId::new("x"));
    assert_eq!(
        witness_coeffs,
        vec![
            CertRat::from_int(10),
            CertRat::from_int(-12),
            CertRat::from_int(3),
        ]
    );

    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::PolyIdentityQ {
            coeffs: witness_coeffs.clone(),
        },
    };
    let json = serde_json::to_string(&env).unwrap();
    assert_eq!(
        verify_certificate_json(&json, &claim, &Budget::default()),
        Ok(Verdict::Accepted)
    );

    let mut bad_coeffs = witness_coeffs;
    bad_coeffs[0] = CertRat::from_int(11);
    let bad_env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::PolyIdentityQ { coeffs: bad_coeffs },
    };
    let bad_json = serde_json::to_string(&bad_env).unwrap();
    assert_eq!(
        verify_certificate_json(&bad_json, &claim, &Budget::default()),
        Err(CertError::ConclusionMismatch)
    );
}

fn root_to_cert(expr: &Expr) -> CertRat {
    match expr {
        Expr::Int(n) => CertRat::from_int(n.to_i64().unwrap()),
        Expr::Rat(q) => CertRat::new(q.numer().to_i64().unwrap(), q.denom().to_i64().unwrap()),
        other => panic!("expected rational root, got {other:?}"),
    }
}

fn build_root_set_claim(problem: &Expr, roots: &[math_core::ast::Root]) -> (Claim, Witness) {
    let Expr::Rel(_, lhs_e, rhs_e) = problem else {
        panic!("expected equation problem");
    };
    let claimed_roots: Vec<CertRat> = roots.iter().map(|r| root_to_cert(&r.expr)).collect();
    let factors = roots
        .iter()
        .zip(&claimed_roots)
        .map(|(r, cr)| RootFactor {
            root: cr.clone(),
            multiplicity: u32::from(r.multiplicity),
        })
        .collect();
    let claim = Claim {
        problem: CertExpr::Eq {
            lhs: Box::new(expr_to_cert(lhs_e)),
            rhs: Box::new(expr_to_cert(rhs_e)),
        },
        targets: vec!["x".to_owned()],
        base_set: BaseSet::Reals,
        domain_restrictions: Vec::new(),
        assumptions: Vec::new(),
        conclusion: Conclusion::RootSet {
            roots: claimed_roots,
        },
        completeness: Completeness::Complete,
    };
    let witness = Witness::PolyRootSetQ {
        leading: CertRat::from_int(1),
        factors,
    };
    (claim, witness)
}

#[test]
fn cubic_root_set_slice_renders_all_locales_and_replays_completeness() {
    let parsed = parse_protocol("{x^3-6*x^2+11*x-6=0}").unwrap();
    let problem = to_expr(&parsed).unwrap();
    let (solution, report) = solve_with_report(&problem, &Opts::default()).unwrap();
    assert!(report.passed());
    let Answer::RootSet { ref roots, .. } = solution.answer else {
        panic!("expected cubic RootSet answer");
    };
    for locale in ALL_LOCALES {
        let rendered = render_solution(&solution, locale).unwrap();
        assert!(!rendered.steps.is_empty() && !rendered.answer.is_empty());
    }
    let (claim, witness) = build_root_set_claim(&solution.problem, roots);
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness,
    };
    let json = serde_json::to_string(&env).unwrap();
    assert_eq!(
        verify_certificate_json(&json, &claim, &Budget::default()),
        Ok(Verdict::Accepted)
    );
    let mut dropped = claim;
    if let Conclusion::RootSet { ref mut roots } = dropped.conclusion {
        roots.pop();
    }
    let dropped_json = serde_json::to_string(&CertificateEnvelope {
        version: CERT_VERSION,
        claim: dropped.clone(),
        witness: env.witness,
    })
    .unwrap();
    assert_eq!(
        verify_certificate_json(&dropped_json, &dropped, &Budget::default()),
        Err(CertError::ConclusionMismatch)
    );
}

fn build_linear_system_claim(solution: &math_core::ast::Solution) -> Claim {
    let Answer::SystemSolution {
        ref assignments, ..
    } = solution.answer
    else {
        panic!("expected linear system answer");
    };
    let Expr::System(ref eqs) = solution.problem else {
        panic!("expected system problem");
    };
    let equations = eqs
        .iter()
        .map(|e| match e {
            Expr::Rel(_, l, r) => CertExpr::Eq {
                lhs: Box::new(expr_to_cert(l)),
                rhs: Box::new(expr_to_cert(r)),
            },
            other => panic!("expected equation in system, got {other:?}"),
        })
        .collect();
    let values = solution
        .target_vars
        .iter()
        .map(|v| root_to_cert(assignments.get(v).unwrap()))
        .collect();
    Claim {
        problem: CertExpr::System { equations },
        targets: solution
            .target_vars
            .iter()
            .map(|v| v.as_str().to_owned())
            .collect(),
        base_set: BaseSet::Reals,
        domain_restrictions: Vec::new(),
        assumptions: Vec::new(),
        conclusion: Conclusion::LinearSolution { values },
        completeness: Completeness::Complete,
    }
}

#[test]
fn linear_system_slice_renders_all_locales_and_replays_uniqueness() {
    let parsed = parse_protocol("{system({=({x+y},{5})},{=({2*x-y},{1})})}").unwrap();
    let problem = to_expr(&parsed).unwrap();
    let (solution, report) = solve_with_report(&problem, &Opts::default()).unwrap();
    assert!(report.passed());
    for locale in ALL_LOCALES {
        let rendered = render_solution(&solution, locale).unwrap();
        assert!(!rendered.steps.is_empty() && !rendered.answer.is_empty());
    }
    let claim = build_linear_system_claim(&solution);
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::LinearSystemQ {
            inverse: vec![
                vec![CertRat::new(1, 3), CertRat::new(1, 3)],
                vec![CertRat::new(2, 3), CertRat::new(-1, 3)],
            ],
        },
    };
    let json = serde_json::to_string(&env).unwrap();
    assert_eq!(
        verify_certificate_json(&json, &claim, &Budget::default()),
        Ok(Verdict::Accepted)
    );
}

fn build_rational_cancel_claim(simplified: &Expr) -> Claim {
    let den = expr_to_cert(&to_expr(&parse_protocol("{x-1}").unwrap()).unwrap());
    let num = expr_to_cert(&to_expr(&parse_protocol("{x^2-1}").unwrap()).unwrap());
    let lhs = CertExpr::Div {
        num: Box::new(num),
        den: Box::new(den.clone()),
    };
    let rhs = expr_to_cert(simplified);
    Claim {
        problem: CertExpr::Eq {
            lhs: Box::new(lhs.clone()),
            rhs: Box::new(rhs.clone()),
        },
        targets: vec!["x".to_owned()],
        base_set: BaseSet::Reals,
        domain_restrictions: vec![CertExpr::Neq {
            lhs: Box::new(den),
            rhs: Box::new(CertExpr::Rat {
                value: CertRat::from_int(0),
            }),
        }],
        assumptions: Vec::new(),
        conclusion: Conclusion::Identity { lhs, rhs },
        completeness: Completeness::Complete,
    }
}

#[test]
fn rational_cancel_slice_renders_all_locales_and_enforces_domain_exclusion() {
    let parsed = parse_protocol("{frac({x^2-1},{x-1})}").unwrap();
    let problem = to_expr(&parsed).unwrap();
    let (solution, report) = solve_with_report(&problem, &Opts::default()).unwrap();
    assert!(report.passed() && !solution.domain.constraints.is_empty());
    let Answer::Expr(ref simplified) = solution.answer else {
        panic!("expected simplified expression answer");
    };
    for locale in ALL_LOCALES {
        let rendered = render_solution(&solution, locale).unwrap();
        assert!(!rendered.steps.is_empty() && !rendered.answer.is_empty());
    }
    let claim = build_rational_cancel_claim(simplified);
    let witness = Witness::RationalCancelQ {
        denom_coeffs: vec![CertRat::from_int(-1), CertRat::from_int(1)],
        quotient_coeffs: vec![CertRat::from_int(1), CertRat::from_int(1)],
    };
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: witness.clone(),
    };
    let json = serde_json::to_string(&env).unwrap();
    assert_eq!(
        verify_certificate_json(&json, &claim, &Budget::default()),
        Ok(Verdict::Accepted)
    );
    let mut unguarded = claim;
    unguarded.domain_restrictions.clear();
    let bad_json = serde_json::to_string(&CertificateEnvelope {
        version: CERT_VERSION,
        claim: unguarded.clone(),
        witness,
    })
    .unwrap();
    assert_eq!(
        verify_certificate_json(&bad_json, &unguarded, &Budget::default()),
        Err(CertError::LostDomainExclusion)
    );
}

fn bound_to_cert(b: &Bound) -> CertBound {
    match b.endpoint() {
        Endpoint::NegInf | Endpoint::PosInf => CertBound {
            value: None,
            closed: false,
        },
        Endpoint::Finite(expr) => {
            let CertExpr::Rat { value } = expr_to_cert(expr) else {
                panic!("expected exact rational interval endpoint, got {expr:?}");
            };
            CertBound {
                value: Some(value),
                closed: b.is_inclusive(),
            }
        }
        other => panic!("unexpected endpoint variant {other:?}"),
    }
}

fn intervals_to_cert(ivs: &[Interval]) -> Vec<CertInterval> {
    ivs.iter()
        .map(|iv| CertInterval {
            lower: bound_to_cert(iv.lower()),
            upper: bound_to_cert(iv.upper()),
        })
        .collect()
}

#[test]
fn poly_sign_interval_slice_renders_all_locales_and_verifies_certificate() {
    let parsed = parse_protocol("{x^3-6x^2+11x-6>=0}").unwrap();
    let problem = to_expr(&parsed).unwrap();
    let (solution, report) = solve_with_report(&problem, &Opts::default()).unwrap();
    assert!(report.passed());
    let Answer::IntervalSet {
        intervals: ref ivs, ..
    } = solution.answer
    else {
        panic!("expected IntervalSet answer, got {:?}", solution.answer);
    };
    for locale in ALL_LOCALES {
        let rendered = render_solution(&solution, locale).unwrap();
        assert!(!rendered.steps.is_empty() && !rendered.answer.is_empty());
    }
    let lhs = expr_to_cert(&to_expr(&parse_protocol("{x^3-6x^2+11x-6}").unwrap()).unwrap());
    let rhs = CertExpr::Rat {
        value: CertRat::from_int(0),
    };
    let claim = Claim {
        problem: CertExpr::Ineq {
            rel: CertRelOp::Ge,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        },
        targets: vec!["x".to_owned()],
        base_set: BaseSet::Reals,
        domain_restrictions: Vec::new(),
        assumptions: Vec::new(),
        conclusion: Conclusion::IntervalSet {
            intervals: intervals_to_cert(ivs),
        },
        completeness: Completeness::Complete,
    };
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::PolySignIntervalQ {
            leading: CertRat::from_int(1),
            factors: vec![
                RootFactor {
                    root: CertRat::from_int(1),
                    multiplicity: 1,
                },
                RootFactor {
                    root: CertRat::from_int(2),
                    multiplicity: 1,
                },
                RootFactor {
                    root: CertRat::from_int(3),
                    multiplicity: 1,
                },
            ],
        },
    };
    let json = serde_json::to_string(&env).unwrap();
    assert_eq!(
        verify_certificate_json(&json, &claim, &Budget::default()),
        Ok(Verdict::Accepted)
    );
}
