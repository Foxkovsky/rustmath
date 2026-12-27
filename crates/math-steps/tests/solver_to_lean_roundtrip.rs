//! End-to-end 8-locale pipeline: `math-core` solver -> `math-steps` (8 locales) -> `math-cert-legacy`
//! independent Micro-TCB replay -> deterministic Lean 4 export -> live Lean 4 kernel check.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertExpr, CertRat, CertificateEnvelope, Claim, Completeness,
    Conclusion, RootFactor, Verdict, Witness, export_certificate_lean, verify_certificate,
};
use math_core::ast::{Answer, Confidence, Expr, SymbolId, to_expr};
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

fn r(num: i64, den: i64) -> CertRat {
    CertRat::new(num, den)
}

fn solve_and_render_all_locales(protocol: &str) -> math_core::ast::Solution {
    let parsed = parse_protocol(protocol).unwrap();
    let problem = to_expr(&parsed).unwrap();
    let (solution, report) = solve_with_report(&problem, &Opts::default()).unwrap();
    assert!(report.passed(), "verify failed for {protocol}: {report:?}");
    assert_eq!(
        solution.confidence,
        Confidence::Proved,
        "expected Proved for {protocol}"
    );
    for locale in ALL_LOCALES {
        let rendered = render_solution(&solution, locale).unwrap();
        assert!(
            !rendered.steps.is_empty(),
            "empty steps for {protocol} ({locale:?})"
        );
        assert!(
            !rendered.answer.trim().is_empty(),
            "empty answer for {protocol} ({locale:?})"
        );
    }
    solution
}

fn expr_to_cert(expr: &Expr) -> CertExpr {
    match expr {
        Expr::Int(n) => CertExpr::Rat {
            value: CertRat::from_int(n.to_i64().unwrap()),
        },
        Expr::Rat(val) => CertExpr::Rat {
            value: CertRat::new(val.numer().to_i64().unwrap(), val.denom().to_i64().unwrap()),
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
        other => panic!("unsupported polynomial node: {other:?}"),
    }
}

fn poly_coeffs(expr: &Expr, var: &str) -> Vec<CertRat> {
    let poly = UniPoly::from_expr(expr, &SymbolId::new(var))
        .unwrap()
        .unwrap();
    let mut coeffs: Vec<CertRat> = poly
        .coeffs()
        .iter()
        .map(|val| CertRat::new(val.numer().to_i64().unwrap(), val.denom().to_i64().unwrap()))
        .collect();
    while coeffs.last().is_some_and(|c| c.num == 0) {
        coeffs.pop();
    }
    coeffs
}

fn verify_export_and_check_lean(
    name: &str,
    env: &CertificateEnvelope,
    mutated: &CertificateEnvelope,
) {
    assert_eq!(
        verify_certificate(env, &env.claim, &Budget::default()),
        Ok(Verdict::Accepted),
        "Micro-TCB rejected valid envelope `{name}`"
    );
    assert!(
        verify_certificate(mutated, &mutated.claim, &Budget::default()).is_err(),
        "Micro-TCB failed to reject mutated envelope `{name}`"
    );
    let lean = export_certificate_lean(env, name, &Budget::default()).unwrap();
    assert!(lean.contains(&format!("theorem {name}")));
    assert!(lean.contains("by decide"));

    let (Ok(bin), Ok(path)) = (
        std::env::var("RUSTMATH_LEAN_BIN"),
        std::env::var("RUSTMATH_LEAN_PATH"),
    ) else {
        return;
    };
    let tmp = std::env::temp_dir().join(format!("rustmath_e2e_{name}.lean"));
    std::fs::write(&tmp, &lean).unwrap();
    let out = std::process::Command::new(&bin)
        .env("LEAN_PATH", &path)
        .arg(&tmp)
        .output()
        .unwrap();
    let _ = std::fs::remove_file(&tmp);
    assert!(
        out.status.success(),
        "Lean 4 kernel rejected `{name}`:\n{lean}\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn roundtrip_polynomial_identity_to_lean_kernel() {
    let sol = solve_and_render_all_locales("{(2*x-3)^2-(x+1)*(x-1)}");
    let Answer::Expr(ref expanded) = sol.answer else {
        panic!("expected Expr");
    };
    let lhs = expr_to_cert(&sol.problem);
    let rhs = expr_to_cert(expanded);
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: Claim {
            problem: CertExpr::Eq {
                lhs: Box::new(lhs.clone()),
                rhs: Box::new(rhs.clone()),
            },
            targets: vec!["x".to_owned()],
            base_set: BaseSet::Rationals,
            domain_restrictions: Vec::new(),
            assumptions: Vec::new(),
            conclusion: Conclusion::Identity {
                lhs: lhs.clone(),
                rhs: rhs.clone(),
            },
            completeness: Completeness::Complete,
        },
        witness: Witness::PolyIdentityQ {
            coeffs: poly_coeffs(expanded, "x"),
        },
    };
    let mut bad = env.clone();
    bad.claim.conclusion = Conclusion::Identity {
        lhs,
        rhs: CertExpr::Add {
            left: Box::new(rhs),
            right: Box::new(CertExpr::Rat { value: r(1, 1) }),
        },
    };
    verify_export_and_check_lean("e2e_poly_identity", &env, &bad);
}

#[test]
fn roundtrip_quadratic_root_set_to_lean_kernel() {
    let sol = solve_and_render_all_locales("{x^2-5*x+6=0}");
    let Answer::RootSet { ref roots, .. } = sol.answer else {
        panic!("expected RootSet");
    };
    let mut exact: Vec<CertRat> = roots
        .iter()
        .map(|rt| match &rt.expr {
            Expr::Int(n) => CertRat::from_int(n.to_i64().unwrap()),
            _ => panic!("expected integer root"),
        })
        .collect();
    exact.sort();
    assert_eq!(exact, vec![r(2, 1), r(3, 1)]);
    let Expr::Rel(_, ref eq_l, ref eq_r) = sol.problem else {
        panic!("expected Rel");
    };
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: Claim {
            problem: CertExpr::Eq {
                lhs: Box::new(expr_to_cert(eq_l)),
                rhs: Box::new(expr_to_cert(eq_r)),
            },
            targets: vec!["x".to_owned()],
            base_set: BaseSet::Reals,
            domain_restrictions: Vec::new(),
            assumptions: Vec::new(),
            conclusion: Conclusion::RootSet {
                roots: exact.clone(),
            },
            completeness: Completeness::Complete,
        },
        witness: Witness::PolyRootSetQ {
            leading: r(1, 1),
            factors: exact
                .into_iter()
                .map(|root| RootFactor {
                    root,
                    multiplicity: 1,
                })
                .collect(),
        },
    };
    let mut bad = env.clone();
    bad.claim.conclusion = Conclusion::RootSet {
        roots: vec![r(2, 1)],
    };
    verify_export_and_check_lean("e2e_quadratic_roots", &env, &bad);
}

#[test]
fn roundtrip_derivative_to_lean_kernel() {
    let sol_der = solve_and_render_all_locales("{derivation_diff({x},{x^3-4*x+1})}");
    let Answer::Expr(ref deriv_expr) = sol_der.answer else {
        panic!("expected Expr");
    };
    let Expr::Deriv { ref body, .. } = sol_der.problem else {
        panic!("expected Deriv");
    };
    let env_der = CertificateEnvelope {
        version: CERT_VERSION,
        claim: Claim {
            problem: expr_to_cert(body),
            targets: vec!["x".to_owned()],
            base_set: BaseSet::Reals,
            domain_restrictions: Vec::new(),
            assumptions: Vec::new(),
            conclusion: Conclusion::PolyDerivative {
                order: 1,
                derivative: expr_to_cert(deriv_expr),
            },
            completeness: Completeness::Complete,
        },
        witness: Witness::PolyDerivQ {
            input_coeffs: poly_coeffs(body, "x"),
            deriv_coeffs: poly_coeffs(deriv_expr, "x"),
        },
    };
    let mut bad_der = env_der.clone();
    bad_der.claim.conclusion = Conclusion::PolyDerivative {
        order: 1,
        derivative: CertExpr::Rat { value: r(0, 1) },
    };
    verify_export_and_check_lean("e2e_poly_derivative", &env_der, &bad_der);
}

#[test]
fn roundtrip_definite_integral_to_lean_kernel() {
    let sol_int = solve_and_render_all_locales("{integral_def({0},{2},{3*x^2+2*x},{x})}");
    let Answer::Expr(Expr::Int(ref val_int)) = sol_int.answer else {
        panic!("expected integer definite integral answer");
    };
    let value = CertRat::from_int(val_int.to_i64().unwrap());
    assert_eq!(value, r(12, 1));
    let Expr::Integral { ref body, .. } = sol_int.problem else {
        panic!("expected Integral");
    };
    let env_int = CertificateEnvelope {
        version: CERT_VERSION,
        claim: Claim {
            problem: expr_to_cert(body),
            targets: vec!["x".to_owned()],
            base_set: BaseSet::Reals,
            domain_restrictions: Vec::new(),
            assumptions: Vec::new(),
            conclusion: Conclusion::PolyDefiniteIntegral {
                lower: r(0, 1),
                upper: r(2, 1),
                value,
            },
            completeness: Completeness::Complete,
        },
        witness: Witness::PolyIntegralQ {
            integrand_coeffs: poly_coeffs(body, "x"),
            antideriv_coeffs: vec![r(0, 1), r(0, 1), r(1, 1), r(1, 1)],
        },
    };
    let mut bad_int = env_int.clone();
    bad_int.claim.conclusion = Conclusion::PolyDefiniteIntegral {
        lower: r(0, 1),
        upper: r(2, 1),
        value: r(13, 1),
    };
    verify_export_and_check_lean("e2e_definite_integral", &env_int, &bad_int);
}

#[test]
fn roundtrip_linear_system_to_lean_kernel() {
    let sol = solve_and_render_all_locales("system({2*x+y=5},{x-y=1})");
    let Answer::SystemSolution {
        ref assignments, ..
    } = sol.answer
    else {
        panic!("expected SystemSolution");
    };
    let Expr::System(ref eqs) = sol.problem else {
        panic!("expected System");
    };
    assert_eq!(assignments.len(), 2);
    let equations = eqs
        .iter()
        .map(|eq| {
            let Expr::Rel(_, lhs, rhs) = eq else {
                panic!("expected Rel");
            };
            CertExpr::Eq {
                lhs: Box::new(expr_to_cert(lhs)),
                rhs: Box::new(expr_to_cert(rhs)),
            }
        })
        .collect();
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: Claim {
            problem: CertExpr::System { equations },
            targets: vec!["x".to_owned(), "y".to_owned()],
            base_set: BaseSet::Reals,
            domain_restrictions: Vec::new(),
            assumptions: Vec::new(),
            conclusion: Conclusion::LinearSolution {
                values: vec![r(2, 1), r(1, 1)],
            },
            completeness: Completeness::Complete,
        },
        witness: Witness::LinearSystemQ {
            inverse: vec![vec![r(1, 3), r(1, 3)], vec![r(1, 3), r(-2, 3)]],
        },
    };
    let mut bad = env.clone();
    bad.claim.conclusion = Conclusion::LinearSolution {
        values: vec![r(2, 1), r(2, 1)],
    };
    verify_export_and_check_lean("e2e_linear_system", &env, &bad);
}
