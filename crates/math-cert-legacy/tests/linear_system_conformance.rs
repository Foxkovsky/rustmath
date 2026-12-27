//! Conformance tests for `Witness::LinearSystemQ` (soundness + uniqueness via `B * A = I`).
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertError, CertExpr, CertRat, CertificateEnvelope, Claim,
    Completeness, Conclusion, Verdict, Witness, verify_certificate, verify_certificate_json,
};

fn int(n: i64) -> CertExpr {
    CertExpr::Rat {
        value: CertRat::from_int(n),
    }
}

fn var(name: &str) -> CertExpr {
    CertExpr::Var {
        name: name.to_owned(),
    }
}

fn add(a: CertExpr, b: CertExpr) -> CertExpr {
    CertExpr::Add {
        left: Box::new(a),
        right: Box::new(b),
    }
}

fn sub(a: CertExpr, b: CertExpr) -> CertExpr {
    CertExpr::Sub {
        left: Box::new(a),
        right: Box::new(b),
    }
}

fn mul(a: CertExpr, b: CertExpr) -> CertExpr {
    CertExpr::Mul {
        left: Box::new(a),
        right: Box::new(b),
    }
}

fn eq(lhs: CertExpr, rhs: CertExpr) -> CertExpr {
    CertExpr::Eq {
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
    }
}

fn sys_claim(targets: &[&str], equations: Vec<CertExpr>, values: Vec<CertRat>) -> Claim {
    Claim {
        problem: CertExpr::System { equations },
        targets: targets.iter().map(|s| (*s).to_owned()).collect(),
        base_set: BaseSet::Reals,
        domain_restrictions: Vec::new(),
        assumptions: Vec::new(),
        conclusion: Conclusion::LinearSolution { values },
        completeness: Completeness::Complete,
    }
}

fn check_sys(claim: &Claim, inverse: Vec<Vec<CertRat>>) -> Result<Verdict, CertError> {
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::LinearSystemQ { inverse },
    };
    verify_certificate(&env, claim, &Budget::default())
}

#[test]
fn accepts_2x2_and_3x3_linear_systems_via_json_roundtrip() {
    let claim2 = sys_claim(
        &["x", "y"],
        vec![
            eq(add(var("x"), var("y")), int(5)),
            eq(sub(mul(int(2), var("x")), var("y")), int(1)),
        ],
        vec![CertRat::from_int(2), CertRat::from_int(3)],
    );
    let env2 = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim2.clone(),
        witness: Witness::LinearSystemQ {
            inverse: vec![
                vec![CertRat::new(1, 3), CertRat::new(1, 3)],
                vec![CertRat::new(2, 3), CertRat::new(-1, 3)],
            ],
        },
    };
    let json = serde_json::to_string(&env2).unwrap();
    assert_eq!(
        verify_certificate_json(&json, &claim2, &Budget::default()),
        Ok(Verdict::Accepted)
    );

    let claim3 = sys_claim(
        &["x", "y", "z"],
        vec![
            eq(add(add(var("x"), var("y")), var("z")), int(6)),
            eq(add(var("y"), mul(int(2), var("z"))), int(8)),
            eq(var("z"), int(3)),
        ],
        vec![
            CertRat::from_int(1),
            CertRat::from_int(2),
            CertRat::from_int(3),
        ],
    );
    let inv3 = vec![
        vec![
            CertRat::from_int(1),
            CertRat::from_int(-1),
            CertRat::from_int(1),
        ],
        vec![
            CertRat::from_int(0),
            CertRat::from_int(1),
            CertRat::from_int(-2),
        ],
        vec![
            CertRat::from_int(0),
            CertRat::from_int(0),
            CertRat::from_int(1),
        ],
    ];
    assert_eq!(check_sys(&claim3, inv3), Ok(Verdict::Accepted));
}

#[test]
fn rejects_mutated_solution_forged_inverse_and_singular_system() {
    let eqs = vec![
        eq(add(var("x"), var("y")), int(5)),
        eq(sub(mul(int(2), var("x")), var("y")), int(1)),
    ];
    let inv = vec![
        vec![CertRat::new(1, 3), CertRat::new(1, 3)],
        vec![CertRat::new(2, 3), CertRat::new(-1, 3)],
    ];
    let bad_sol = sys_claim(
        &["x", "y"],
        eqs.clone(),
        vec![CertRat::from_int(2), CertRat::from_int(4)],
    );
    assert_eq!(check_sys(&bad_sol, inv), Err(CertError::ConclusionMismatch));

    let ok_claim = sys_claim(
        &["x", "y"],
        eqs,
        vec![CertRat::from_int(2), CertRat::from_int(3)],
    );
    let bad_inv = vec![
        vec![CertRat::new(1, 3), CertRat::new(1, 3)],
        vec![CertRat::new(1, 3), CertRat::new(-1, 3)],
    ];
    assert_eq!(
        check_sys(&ok_claim, bad_inv),
        Err(CertError::ConclusionMismatch)
    );

    let sing = sys_claim(
        &["x", "y"],
        vec![
            eq(add(var("x"), var("y")), int(3)),
            eq(add(mul(int(2), var("x")), mul(int(2), var("y"))), int(6)),
        ],
        vec![CertRat::from_int(1), CertRat::from_int(2)],
    );
    let id2 = vec![
        vec![CertRat::from_int(1), CertRat::from_int(0)],
        vec![CertRat::from_int(0), CertRat::from_int(1)],
    ];
    assert_eq!(check_sys(&sing, id2), Err(CertError::ConclusionMismatch));
}

#[test]
fn rejects_nonlinear_equation_and_noncanonical_inverse_entry() {
    let nonlinear = sys_claim(
        &["x", "y"],
        vec![
            eq(mul(var("x"), var("y")), int(6)),
            eq(add(var("x"), var("y")), int(5)),
        ],
        vec![CertRat::from_int(2), CertRat::from_int(3)],
    );
    let id2 = vec![
        vec![CertRat::from_int(1), CertRat::from_int(0)],
        vec![CertRat::from_int(0), CertRat::from_int(1)],
    ];
    assert_eq!(
        check_sys(&nonlinear, id2),
        Err(CertError::UnsupportedOperator)
    );

    let ok_claim = sys_claim(
        &["x", "y"],
        vec![
            eq(add(var("x"), var("y")), int(5)),
            eq(sub(mul(int(2), var("x")), var("y")), int(1)),
        ],
        vec![CertRat::from_int(2), CertRat::from_int(3)],
    );
    let noncanon = vec![
        vec![CertRat::new(2, 6), CertRat::new(1, 3)],
        vec![CertRat::new(2, 3), CertRat::new(-1, 3)],
    ];
    assert_eq!(
        check_sys(&ok_claim, noncanon),
        Err(CertError::NonCanonicalRational)
    );
}

#[test]
fn zero_exponent_must_not_hide_an_undefined_linear_operand() {
    let bad = CertExpr::Pow {
        base: Box::new(CertExpr::Div {
            num: Box::new(int(1)),
            den: Box::new(int(0)),
        }),
        exp: 0,
    };
    let one = CertRat::from_int(1);
    let claim = sys_claim(&["x"], vec![eq(var("x"), bad)], vec![one.clone()]);
    assert_eq!(
        check_sys(&claim, vec![vec![one]]),
        Err(CertError::UnsupportedOperator)
    );
}
