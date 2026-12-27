//! End-to-end v4.3 slice: parametric linear solver -> 8-locale steps -> Micro-TCB certificate replay.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertExpr, CertRat, CertificateEnvelope, Claim, Completeness,
    Conclusion, ParamDegenerateOutcome, ParamExceptionalBranch, RootFactor, Verdict, Witness,
    verify_certificate_json,
};
use math_core::ast::{Answer, Expr, RelOp, SymbolId, to_expr};
use math_core::parser::parse_protocol;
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

fn fold_mul(items: Vec<CertExpr>) -> CertExpr {
    items
        .into_iter()
        .reduce(|left, right| CertExpr::Mul {
            left: Box::new(left),
            right: Box::new(right),
        })
        .unwrap_or(CertExpr::Rat {
            value: CertRat::from_int(1),
        })
}

fn mul_to_cert(factors: &[Expr]) -> CertExpr {
    let (mut num, mut den) = (Vec::new(), Vec::new());
    for f in factors {
        if let Expr::Pow(base, exp) = f
            && matches!(exp.as_ref(), Expr::Int(v) if v.to_i64() == Some(-1))
        {
            den.push(expr_to_cert(base));
        } else {
            num.push(expr_to_cert(f));
        }
    }
    if den.is_empty() {
        fold_mul(num)
    } else {
        CertExpr::Div {
            num: Box::new(fold_mul(num)),
            den: Box::new(fold_mul(den)),
        }
    }
}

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
        Expr::Add(terms) => terms
            .iter()
            .map(expr_to_cert)
            .reduce(|left, right| CertExpr::Add {
                left: Box::new(left),
                right: Box::new(right),
            })
            .unwrap(),
        Expr::Mul(factors) => mul_to_cert(factors),
        Expr::Pow(base, exp) => {
            let Expr::Int(n) = exp.as_ref() else {
                panic!("expected integer exponent");
            };
            match n.to_i64().unwrap() {
                -1 => CertExpr::Div {
                    num: Box::new(CertExpr::Rat {
                        value: CertRat::from_int(1),
                    }),
                    den: Box::new(expr_to_cert(base)),
                },
                k => CertExpr::Pow {
                    base: Box::new(expr_to_cert(base)),
                    exp: u32::try_from(k).unwrap(),
                },
            }
        }
        other => panic!("unexpected expr in parametric linear slice: {other:?}"),
    }
}

fn verify_parametric_slice(
    input: &str,
    expected_branches: usize,
    exceptional: Vec<ParamExceptionalBranch>,
    a_factors: Vec<RootFactor>,
    d_cofactor: Vec<CertRat>,
) {
    let parsed = parse_protocol(input).unwrap();
    let problem = to_expr(&parsed).unwrap();
    let opts = Opts::new().with_target_var(SymbolId::new("x"));
    let (solution, report) = solve_with_report(&problem, &opts).unwrap();
    assert!(report.passed(), "{report:?}");
    let Answer::Conditional { ref branches } = solution.answer else {
        panic!("expected Conditional answer, got {:?}", solution.answer);
    };
    assert_eq!(branches.len(), expected_branches);
    for locale in ALL_LOCALES {
        let rendered = render_solution(&solution, locale).unwrap();
        assert!(!rendered.steps.is_empty() && !rendered.answer.is_empty());
    }
    let generic_root = branches
        .iter()
        .find_map(|b| match b.answer.as_ref() {
            Answer::RootSet { roots, .. } if roots.len() == 1 => Some(expr_to_cert(&roots[0].expr)),
            _ => None,
        })
        .expect("expected generic RootSet branch");
    let Expr::Rel(RelOp::Eq, lhs, rhs) = &problem else {
        panic!("expected equation");
    };
    let claim = Claim {
        problem: CertExpr::Eq {
            lhs: Box::new(expr_to_cert(lhs)),
            rhs: Box::new(expr_to_cert(rhs)),
        },
        targets: vec!["x".to_owned()],
        base_set: BaseSet::Reals,
        domain_restrictions: Vec::new(),
        assumptions: Vec::new(),
        conclusion: Conclusion::ParametricLinear {
            param: "a".to_owned(),
            generic_root,
            exceptional,
        },
        completeness: Completeness::Complete,
    };
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::ParametricLinearQ {
            a_leading: CertRat::from_int(1),
            a_factors,
            d_cofactor,
        },
    };
    verify_denominator(&claim, env, input);
}

fn verify_denominator(claim: &Claim, mut env: CertificateEnvelope, input: &str) {
    let json = serde_json::to_string(&env).unwrap();
    assert_eq!(
        verify_certificate_json(&json, claim, &Budget::default()),
        Ok(Verdict::Accepted)
    );
    // A witness for the unsimplified denominator must fail on the
    // simplified root, even though its numerator identity is valid.
    let Witness::ParametricLinearQ { d_cofactor, .. } = &mut env.witness else {
        panic!("missing parametric witness");
    };
    *d_cofactor = vec![CertRat::from_int(1)];
    let tampered = serde_json::to_string(&env).unwrap();
    assert_eq!(
        verify_certificate_json(&tampered, claim, &Budget::default()),
        Err(math_cert_legacy::CertError::ConclusionMismatch),
        "{input}"
    );
}

#[test]
fn parametric_linear_slices_render_all_locales_and_verify_covering_certificates() {
    verify_parametric_slice(
        "{(a^2-1)*x=a-1}",
        3,
        vec![
            ParamExceptionalBranch {
                param_value: CertRat::from_int(-1),
                outcome: ParamDegenerateOutcome::NoSolution,
            },
            ParamExceptionalBranch {
                param_value: CertRat::from_int(1),
                outcome: ParamDegenerateOutcome::AllBaseSet,
            },
        ],
        vec![
            RootFactor {
                root: CertRat::from_int(-1),
                multiplicity: 1,
            },
            RootFactor {
                root: CertRat::from_int(1),
                multiplicity: 1,
            },
        ],
        // The generic root reduces to 1/(a+1). The omitted factor a-1
        // belongs to the certificate and still has its own exceptional fiber.
        vec![CertRat::from_int(-1), CertRat::from_int(1)],
    );
    verify_parametric_slice(
        "{(a-1)*x=a^2-1}",
        2,
        vec![ParamExceptionalBranch {
            param_value: CertRat::from_int(1),
            outcome: ParamDegenerateOutcome::AllBaseSet,
        }],
        vec![RootFactor {
            root: CertRat::from_int(1),
            multiplicity: 1,
        }],
        vec![CertRat::from_int(-1), CertRat::from_int(1)],
    );
}
