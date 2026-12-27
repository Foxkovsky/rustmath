//! Frozen v1 conformance and mutation tests for `Witness::PolyRootSetQ`.
//!
//! Mirrors the positive and negative root-set theorems in `formal/lean/Conformance.lean`.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertError, CertExpr, CertRat, CertificateEnvelope, Claim,
    Completeness, Conclusion, RootFactor, Verdict, Witness, verify_certificate,
    verify_certificate_json,
};

fn rat(n: i64, d: i64) -> CertExpr {
    CertExpr::Rat {
        value: CertRat::new(n, d),
    }
}

fn int(n: i64) -> CertExpr {
    rat(n, 1)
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

fn pow(base: CertExpr, exp: u32) -> CertExpr {
    CertExpr::Pow {
        base: Box::new(base),
        exp,
    }
}

fn root_claim(lhs: CertExpr, rhs: CertExpr, roots: Vec<CertRat>) -> Claim {
    Claim {
        problem: CertExpr::Eq {
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        },
        targets: vec!["x".to_owned()],
        base_set: BaseSet::Reals,
        domain_restrictions: Vec::new(),
        assumptions: Vec::new(),
        conclusion: Conclusion::RootSet { roots },
        completeness: Completeness::Complete,
    }
}

fn cubic_lhs() -> CertExpr {
    sub(
        add(
            sub(pow(var("x"), 3), mul(int(6), pow(var("x"), 2))),
            mul(int(11), var("x")),
        ),
        int(6),
    )
}

#[test]
fn accepts_complete_cubic_root_set_via_json_roundtrip() {
    let claim = root_claim(
        cubic_lhs(),
        int(0),
        vec![
            CertRat::from_int(1),
            CertRat::from_int(2),
            CertRat::from_int(3),
        ],
    );
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::PolyRootSetQ {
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

#[test]
fn accepts_double_root_fractional_root_and_empty_contradiction() {
    // 2*(x - 3/2)^2 = 2x^2 - 6x + 9/2 = 0 -> {3/2}
    let lhs = add(
        sub(mul(int(2), pow(var("x"), 2)), mul(int(6), var("x"))),
        rat(9, 2),
    );
    let claim = root_claim(lhs, int(0), vec![CertRat::new(3, 2)]);
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::PolyRootSetQ {
            leading: CertRat::from_int(2),
            factors: vec![RootFactor {
                root: CertRat::new(3, 2),
                multiplicity: 2,
            }],
        },
    };
    assert_eq!(
        verify_certificate(&env, &claim, &Budget::default()),
        Ok(Verdict::Accepted)
    );

    // 3 = 5 -> empty root set with nonzero constant leading = -2
    let contra = root_claim(int(3), int(5), Vec::new());
    let contra_env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: contra.clone(),
        witness: Witness::PolyRootSetQ {
            leading: CertRat::from_int(-2),
            factors: Vec::new(),
        },
    };
    assert_eq!(
        verify_certificate(&contra_env, &contra, &Budget::default()),
        Ok(Verdict::Accepted)
    );
}

fn rf(n: i64, multiplicity: u32) -> RootFactor {
    RootFactor {
        root: CertRat::from_int(n),
        multiplicity,
    }
}

#[test]
fn rejects_missing_and_extra_forged_roots() {
    let missing_claim = root_claim(
        cubic_lhs(),
        int(0),
        vec![CertRat::from_int(1), CertRat::from_int(2)],
    );
    let missing_env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: missing_claim.clone(),
        witness: Witness::PolyRootSetQ {
            leading: CertRat::from_int(1),
            factors: vec![rf(1, 1), rf(2, 1)],
        },
    };
    assert_eq!(
        verify_certificate(&missing_env, &missing_claim, &Budget::default()),
        Err(CertError::ConclusionMismatch)
    );

    let extra_claim = root_claim(
        cubic_lhs(),
        int(0),
        vec![
            CertRat::from_int(1),
            CertRat::from_int(2),
            CertRat::from_int(3),
            CertRat::from_int(4),
        ],
    );
    let extra_env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: extra_claim.clone(),
        witness: Witness::PolyRootSetQ {
            leading: CertRat::from_int(1),
            factors: vec![rf(1, 1), rf(2, 1), rf(3, 1)],
        },
    };
    assert_eq!(
        verify_certificate(&extra_env, &extra_claim, &Budget::default()),
        Err(CertError::ConclusionMismatch)
    );
}

#[test]
fn rejects_zero_leading_and_zero_multiplicity() {
    // Zero leading coefficient on identity x - x = 0 must be rejected
    let zero_id = root_claim(sub(var("x"), var("x")), int(0), Vec::new());
    let zero_lead_env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: zero_id.clone(),
        witness: Witness::PolyRootSetQ {
            leading: CertRat::from_int(0),
            factors: Vec::new(),
        },
    };
    assert_eq!(
        verify_certificate(&zero_lead_env, &zero_id, &Budget::default()),
        Err(CertError::NonCanonicalWitness)
    );

    // Zero multiplicity factor must be rejected
    let lin = root_claim(sub(var("x"), int(1)), int(0), vec![CertRat::from_int(1)]);
    let zero_mult_env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: lin.clone(),
        witness: Witness::PolyRootSetQ {
            leading: CertRat::from_int(1),
            factors: vec![RootFactor {
                root: CertRat::from_int(1),
                multiplicity: 0,
            }],
        },
    };
    assert_eq!(
        verify_certificate(&zero_mult_env, &lin, &Budget::default()),
        Err(CertError::NonCanonicalWitness)
    );
}
