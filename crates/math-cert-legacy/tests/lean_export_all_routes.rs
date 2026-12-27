//! Integration tests verifying Lean 4 kernel export for the 7 structured model routes
//! (`LinearSystemQ`, `ComplexArithQ`, `GradPartialQ`, `ImplicitDerivQ`,
//! `NonlinearSystemQ`, `PolySignIntervalQ`, `ParametricLinearQ`).

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertBound, CertComplex, CertComplexExpr, CertExpr, CertInterval,
    CertRat, CertRelOp, CertificateEnvelope, Claim, Completeness, Conclusion, MvTerm,
    ParamDegenerateOutcome, ParamExceptionalBranch, RootFactor, Witness, export_certificate_lean,
};

fn r(num: i64, den: i64) -> CertRat {
    CertRat::new(num, den)
}

fn env(
    problem: CertExpr,
    targets: Vec<String>,
    base_set: BaseSet,
    completeness: Completeness,
    conclusion: Conclusion,
    witness: Witness,
) -> CertificateEnvelope {
    CertificateEnvelope {
        version: CERT_VERSION,
        claim: Claim {
            problem,
            targets,
            base_set,
            domain_restrictions: Vec::new(),
            assumptions: Vec::new(),
            conclusion,
            completeness,
        },
        witness,
    }
}

fn maybe_check_with_lean_kernel(name: &str, lean_source: &str) {
    let (Ok(bin), Ok(path)) = (
        std::env::var("RUSTMATH_LEAN_BIN"),
        std::env::var("RUSTMATH_LEAN_PATH"),
    ) else {
        return;
    };
    let tmp = std::env::temp_dir().join(format!("rustmath_export_m_{name}.lean"));
    std::fs::write(&tmp, lean_source).unwrap();
    let output = std::process::Command::new(&bin)
        .env("LEAN_PATH", &path)
        .arg(&tmp)
        .output()
        .unwrap();
    let _ = std::fs::remove_file(&tmp);
    assert!(
        output.status.success(),
        "Lean 4 kernel rejected exported theorem `{name}`:\n{lean_source}\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

fn linear_sys_case() -> (&'static str, CertificateEnvelope) {
    let vx = || CertExpr::Var {
        name: "x".to_owned(),
    };
    let vy = || CertExpr::Var {
        name: "y".to_owned(),
    };
    let eq1 = CertExpr::Eq {
        lhs: Box::new(CertExpr::Add {
            left: Box::new(vx()),
            right: Box::new(vy()),
        }),
        rhs: Box::new(CertExpr::Rat { value: r(5, 1) }),
    };
    let eq2 = CertExpr::Eq {
        lhs: Box::new(CertExpr::Sub {
            left: Box::new(CertExpr::Mul {
                left: Box::new(CertExpr::Rat { value: r(2, 1) }),
                right: Box::new(vx()),
            }),
            right: Box::new(vy()),
        }),
        rhs: Box::new(CertExpr::Rat { value: r(1, 1) }),
    };
    let lin = env(
        CertExpr::System {
            equations: vec![eq1, eq2],
        },
        vec!["x".to_owned(), "y".to_owned()],
        BaseSet::Reals,
        Completeness::Complete,
        Conclusion::LinearSolution {
            values: vec![r(2, 1), r(3, 1)],
        },
        Witness::LinearSystemQ {
            inverse: vec![vec![r(1, 3), r(1, 3)], vec![r(2, 3), r(-1, 3)]],
        },
    );
    ("linear_sys_2x2", lin)
}

fn complex_mul_case() -> (&'static str, CertificateEnvelope) {
    let cplx = env(
        CertExpr::ComplexArith {
            expr: CertComplexExpr::Mul {
                left: Box::new(CertComplexExpr::Const {
                    value: CertComplex {
                        re: r(1, 1),
                        im: r(2, 1),
                    },
                }),
                right: Box::new(CertComplexExpr::Const {
                    value: CertComplex {
                        re: r(3, 1),
                        im: r(-1, 1),
                    },
                }),
            },
        },
        Vec::new(),
        BaseSet::Complex,
        Completeness::Complete,
        Conclusion::ComplexValue {
            value: CertComplex {
                re: r(5, 1),
                im: r(5, 1),
            },
        },
        Witness::ComplexArithQ {
            value: CertComplex {
                re: r(5, 1),
                im: r(5, 1),
            },
        },
    );
    ("complex_mul_gauss", cplx)
}

fn grad_case() -> (&'static str, CertificateEnvelope) {
    let partials = vec![
        vec![MvTerm {
            coeff: r(2, 1),
            exps: vec![1, 0],
        }],
        vec![MvTerm {
            coeff: r(2, 1),
            exps: vec![0, 1],
        }],
    ];
    let grad = env(
        CertExpr::MultivarPoly {
            arity: 2,
            terms: vec![
                MvTerm {
                    coeff: r(1, 1),
                    exps: vec![2, 0],
                },
                MvTerm {
                    coeff: r(1, 1),
                    exps: vec![0, 2],
                },
            ],
        },
        Vec::new(),
        BaseSet::Reals,
        Completeness::Complete,
        Conclusion::GradientPolys {
            partials: partials.clone(),
        },
        Witness::GradPartialQ { partials },
    );
    ("grad_paraboloid", grad)
}

fn implicit_and_nonlin_cases() -> Vec<(&'static str, CertificateEnvelope)> {
    let circle = vec![
        MvTerm {
            coeff: r(1, 1),
            exps: vec![2, 0],
        },
        MvTerm {
            coeff: r(1, 1),
            exps: vec![0, 2],
        },
        MvTerm {
            coeff: r(-25, 1),
            exps: vec![0, 0],
        },
    ];
    let imp = env(
        CertExpr::ImplicitCurve {
            terms: circle.clone(),
            x0: r(3, 1),
            y0: r(4, 1),
        },
        Vec::new(),
        BaseSet::Reals,
        Completeness::Complete,
        Conclusion::ImplicitSlope { slope: r(-3, 4) },
        Witness::ImplicitDerivQ { slope: r(-3, 4) },
    );
    let line = vec![
        MvTerm {
            coeff: r(1, 1),
            exps: vec![1, 0],
        },
        MvTerm {
            coeff: r(-1, 1),
            exps: vec![0, 1],
        },
        MvTerm {
            coeff: r(1, 1),
            exps: vec![0, 0],
        },
    ];
    let tuples = vec![vec![r(3, 1), r(4, 1)], vec![r(-4, 1), r(-3, 1)]];
    let nonlin = env(
        CertExpr::NonlinearPolySystem {
            arity: 2,
            equations: vec![circle, line],
        },
        Vec::new(),
        BaseSet::Reals,
        Completeness::SoundOnly,
        Conclusion::NonlinearTuples {
            tuples: tuples.clone(),
        },
        Witness::NonlinearSystemQ { tuples },
    );
    vec![("implicit_circle_34", imp), ("nonlin_circle_line", nonlin)]
}

fn ineq_case() -> (&'static str, CertificateEnvelope) {
    let vx = CertExpr::Var {
        name: "x".to_owned(),
    };
    let ineq = env(
        CertExpr::Ineq {
            rel: CertRelOp::Lt,
            lhs: Box::new(CertExpr::Pow {
                base: Box::new(vx),
                exp: 2,
            }),
            rhs: Box::new(CertExpr::Rat { value: r(4, 1) }),
        },
        vec!["x".to_owned()],
        BaseSet::Reals,
        Completeness::Complete,
        Conclusion::IntervalSet {
            intervals: vec![CertInterval {
                lower: CertBound {
                    value: Some(r(-2, 1)),
                    closed: false,
                },
                upper: CertBound {
                    value: Some(r(2, 1)),
                    closed: false,
                },
            }],
        },
        Witness::PolySignIntervalQ {
            leading: r(1, 1),
            factors: vec![
                RootFactor {
                    root: r(-2, 1),
                    multiplicity: 1,
                },
                RootFactor {
                    root: r(2, 1),
                    multiplicity: 1,
                },
            ],
        },
    );
    ("poly_ineq_quad_lt", ineq)
}

fn param_case() -> (&'static str, CertificateEnvelope) {
    let vx = CertExpr::Var {
        name: "x".to_owned(),
    };
    let va = CertExpr::Var {
        name: "a".to_owned(),
    };
    let param = env(
        CertExpr::Eq {
            lhs: Box::new(CertExpr::Mul {
                left: Box::new(va),
                right: Box::new(vx),
            }),
            rhs: Box::new(CertExpr::Rat { value: r(0, 1) }),
        },
        vec!["x".to_owned()],
        BaseSet::Reals,
        Completeness::Complete,
        Conclusion::ParametricLinear {
            param: "a".to_owned(),
            generic_root: CertExpr::Rat { value: r(0, 1) },
            exceptional: vec![ParamExceptionalBranch {
                param_value: r(0, 1),
                outcome: ParamDegenerateOutcome::AllBaseSet,
            }],
        },
        Witness::ParametricLinearQ {
            a_leading: r(1, 1),
            a_factors: vec![RootFactor {
                root: r(0, 1),
                multiplicity: 1,
            }],
            d_cofactor: vec![r(0, 1), r(1, 1)],
        },
    );
    ("param_linear_ax_zero", param)
}

#[test]
fn exported_remaining_seven_routes_verify_in_lean_kernel() {
    let mut cases = vec![linear_sys_case(), complex_mul_case(), grad_case()];
    cases.extend(implicit_and_nonlin_cases());
    cases.push(ineq_case());
    cases.push(param_case());
    for (name, certificate) in cases {
        let lean_src = export_certificate_lean(&certificate, name, &Budget::default()).unwrap();
        assert!(lean_src.contains(&format!("theorem {name}")));
        maybe_check_with_lean_kernel(name, &lean_src);
    }
}
