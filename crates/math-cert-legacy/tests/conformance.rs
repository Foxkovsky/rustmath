//! Frozen v1 certificate conformance cases and mutation rejection tests.
//!
//! Mirrors the conformance matrix in `docs/CERTIFICATES.md` plus coefficient,
//! sign, variable, assumption, duplicate-key, and budget-exhaustion mutations.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, BranchSpec, Budget, CERT_VERSION, CertError, CertExpr, CertRat, CertificateEnvelope,
    Claim, Completeness, Conclusion, Verdict, Witness, verify_certificate, verify_certificate_json,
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

fn eq(lhs: CertExpr, rhs: CertExpr) -> CertExpr {
    CertExpr::Eq {
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
    }
}

fn poly_claim(var_name: &str, lhs: CertExpr, rhs: CertExpr) -> Claim {
    Claim {
        problem: eq(lhs.clone(), rhs.clone()),
        targets: vec![var_name.to_owned()],
        base_set: BaseSet::Rationals,
        domain_restrictions: Vec::new(),
        assumptions: Vec::new(),
        conclusion: Conclusion::Identity { lhs, rhs },
        completeness: Completeness::Complete,
    }
}

fn square_binomial_pair() -> (CertExpr, CertExpr) {
    let lhs = pow(add(var("x"), int(1)), 2);
    let rhs = add(add(pow(var("x"), 2), mul(int(2), var("x"))), int(1));
    (lhs, rhs)
}

#[test]
fn conformance_accepts_canonical_binomial_square_identity() {
    let (lhs, rhs) = square_binomial_pair();
    let claim = poly_claim("x", lhs, rhs);
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::PolyIdentityQ {
            coeffs: vec![
                CertRat::from_int(1),
                CertRat::from_int(2),
                CertRat::from_int(1),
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
fn conformance_accepts_zero_identity_with_empty_witness_and_rejects_trailing_zero() {
    let lhs = sub(var("x"), var("x"));
    let rhs = int(0);
    let claim = poly_claim("x", lhs, rhs);
    let ok_env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::PolyIdentityQ { coeffs: Vec::new() },
    };
    assert_eq!(
        verify_certificate(&ok_env, &claim, &Budget::default()),
        Ok(Verdict::Accepted)
    );

    let trailing_zero = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::PolyIdentityQ {
            coeffs: vec![CertRat::from_int(0)],
        },
    };
    assert_eq!(
        verify_certificate(&trailing_zero, &claim, &Budget::default()),
        Err(CertError::NonCanonicalWitness)
    );
}

#[test]
fn conformance_rejects_altered_conclusion_and_mutated_coefficients() {
    let lhs = pow(add(var("x"), int(1)), 2);
    let rhs_bad = add(add(pow(var("x"), 2), mul(int(2), var("x"))), int(2));
    let claim = poly_claim("x", lhs, rhs_bad);
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::PolyIdentityQ {
            coeffs: vec![
                CertRat::from_int(1),
                CertRat::from_int(2),
                CertRat::from_int(1),
            ],
        },
    };
    assert_eq!(
        verify_certificate(&env, &claim, &Budget::default()),
        Err(CertError::ConclusionMismatch)
    );

    let (lhs_ok, rhs_ok) = square_binomial_pair();
    let ok_claim = poly_claim("x", lhs_ok, rhs_ok);
    let mutated_witness = CertificateEnvelope {
        version: CERT_VERSION,
        claim: ok_claim.clone(),
        witness: Witness::PolyIdentityQ {
            coeffs: vec![
                CertRat::from_int(1),
                CertRat::from_int(3),
                CertRat::from_int(1),
            ],
        },
    };
    assert_eq!(
        verify_certificate(&mutated_witness, &ok_claim, &Budget::default()),
        Err(CertError::ConclusionMismatch)
    );
}

#[test]
fn conformance_rejects_noncanonical_rationals_in_witness_or_expression() {
    let (lhs, rhs) = square_binomial_pair();
    let claim = poly_claim("x", lhs, rhs);
    for bad in [
        CertRat::new(2, 2),
        CertRat::new(0, 5),
        CertRat::new(1, -1),
        CertRat::new(1, 0),
    ] {
        let env = CertificateEnvelope {
            version: CERT_VERSION,
            claim: claim.clone(),
            witness: Witness::PolyIdentityQ {
                coeffs: vec![bad, CertRat::from_int(2), CertRat::from_int(1)],
            },
        };
        assert_eq!(
            verify_certificate(&env, &claim, &Budget::default()),
            Err(CertError::NonCanonicalRational)
        );
    }

    let bad_expr_claim = poly_claim("x", rat(2, 2), int(1));
    let bad_expr_env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: bad_expr_claim.clone(),
        witness: Witness::PolyIdentityQ {
            coeffs: vec![CertRat::from_int(1)],
        },
    };
    assert_eq!(
        verify_certificate(&bad_expr_env, &bad_expr_claim, &Budget::default()),
        Err(CertError::NonCanonicalRational)
    );
}

#[test]
fn conformance_rejects_claim_mismatch_different_variable_or_stronger_assumptions() {
    let (lhs_x, rhs_x) = square_binomial_pair();
    let expected = poly_claim("x", lhs_x, rhs_x);

    let lhs_y = pow(add(var("y"), int(1)), 2);
    let rhs_y = add(add(pow(var("y"), 2), mul(int(2), var("y"))), int(1));
    let other_var_env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: poly_claim("y", lhs_y, rhs_y),
        witness: Witness::PolyIdentityQ {
            coeffs: vec![
                CertRat::from_int(1),
                CertRat::from_int(2),
                CertRat::from_int(1),
            ],
        },
    };
    assert_eq!(
        verify_certificate(&other_var_env, &expected, &Budget::default()),
        Err(CertError::ClaimMismatch)
    );

    let mut stronger = expected.clone();
    stronger.assumptions.push(CertExpr::Neq {
        lhs: Box::new(var("x")),
        rhs: Box::new(int(0)),
    });
    let stronger_env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: stronger,
        witness: Witness::PolyIdentityQ {
            coeffs: vec![
                CertRat::from_int(1),
                CertRat::from_int(2),
                CertRat::from_int(1),
            ],
        },
    };
    assert_eq!(
        verify_certificate(&stronger_env, &expected, &Budget::default()),
        Err(CertError::ClaimMismatch)
    );
}

#[test]
fn conformance_rejects_substitution_only_complete_claim() {
    let sub_claim = Claim {
        problem: eq(pow(var("x"), 2), int(1)),
        targets: vec!["x".to_owned()],
        base_set: BaseSet::Reals,
        domain_restrictions: Vec::new(),
        assumptions: Vec::new(),
        conclusion: Conclusion::RootSet {
            roots: vec![CertRat::from_int(1)],
        },
        completeness: Completeness::Complete,
    };
    let sub_env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: sub_claim.clone(),
        witness: Witness::SubstitutionOnly {
            checked_roots: vec![CertRat::from_int(1)],
        },
    };
    assert_eq!(
        verify_certificate(&sub_env, &sub_claim, &Budget::default()),
        Err(CertError::CompletenessUnproved)
    );
}

#[test]
fn conformance_rejects_lost_domain_exclusion() {
    let div_claim = Claim {
        problem: eq(
            CertExpr::Div {
                num: Box::new(var("x")),
                den: Box::new(var("x")),
            },
            int(1),
        ),
        targets: vec!["x".to_owned()],
        base_set: BaseSet::Reals,
        domain_restrictions: Vec::new(),
        assumptions: Vec::new(),
        conclusion: Conclusion::AllBaseSet,
        completeness: Completeness::Complete,
    };
    let div_env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: div_claim.clone(),
        witness: Witness::PolyIdentityQ { coeffs: Vec::new() },
    };
    assert_eq!(
        verify_certificate(&div_env, &div_claim, &Budget::default()),
        Err(CertError::LostDomainExclusion)
    );
}

#[test]
fn conformance_rejects_missing_parametric_branch() {
    let param_claim = Claim {
        problem: eq(mul(var("a"), var("x")), int(0)),
        targets: vec!["x".to_owned()],
        base_set: BaseSet::Reals,
        domain_restrictions: Vec::new(),
        assumptions: Vec::new(),
        conclusion: Conclusion::CaseSplit {
            branches: vec![BranchSpec {
                param: "a".to_owned(),
                equals_zero: false,
            }],
        },
        completeness: Completeness::Complete,
    };
    let param_env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: param_claim.clone(),
        witness: Witness::CasePartition {
            covered_params: vec!["a".to_owned()],
        },
    };
    assert_eq!(
        verify_certificate(&param_env, &param_claim, &Budget::default()),
        Err(CertError::IncompleteCasePartition)
    );
}

#[test]
fn conformance_rejects_missing_witness_duplicate_key_version_2_and_budget_exhaustion() {
    let (lhs, rhs) = square_binomial_pair();
    let claim = poly_claim("x", lhs, rhs);

    // Version 2
    let v2 = CertificateEnvelope {
        version: 2,
        claim: claim.clone(),
        witness: Witness::PolyIdentityQ {
            coeffs: vec![
                CertRat::from_int(1),
                CertRat::from_int(2),
                CertRat::from_int(1),
            ],
        },
    };
    assert_eq!(
        verify_certificate(&v2, &claim, &Budget::default()),
        Err(CertError::UnsupportedVersion(2))
    );

    // Missing witness
    let claim_json = serde_json::to_string(&claim).unwrap();
    let missing_witness = format!(r#"{{"version":1,"claim":{claim_json}}}"#);
    assert!(matches!(
        verify_certificate_json(&missing_witness, &claim, &Budget::default()),
        Err(CertError::MalformedEnvelope(_))
    ));

    // Duplicate key in raw JSON
    let dup = format!(
        r#"{{"version":1,"version":1,"claim":{claim_json},"witness":{{"route":"poly_identity_q","coeffs":[{{"num":1,"den":1}},{{"num":2,"den":1}},{{"num":1,"den":1}}]}}}}"#
    );
    assert_eq!(
        verify_certificate_json(&dup, &claim, &Budget::default()),
        Err(CertError::DuplicateKey)
    );

    // Budget exhaustion -> never accepted
    let tight = Budget {
        max_degree: 1,
        ..Budget::default()
    };
    let ok_env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::PolyIdentityQ {
            coeffs: vec![
                CertRat::from_int(1),
                CertRat::from_int(2),
                CertRat::from_int(1),
            ],
        },
    };
    assert_eq!(
        verify_certificate(&ok_env, &claim, &tight),
        Err(CertError::BudgetExceeded("polynomial_degree"))
    );
}

#[test]
fn rational_coefficients_and_higher_degree_identities_replay_exactly() {
    // (1/2 * x - 1/3)^3 = 1/8 * x^3 - 1/4 * x^2 + 1/6 * x - 1/27
    let lhs = pow(sub(mul(rat(1, 2), var("x")), rat(1, 3)), 3);
    let rhs = sub(
        add(
            sub(
                mul(rat(1, 8), pow(var("x"), 3)),
                mul(rat(1, 4), pow(var("x"), 2)),
            ),
            mul(rat(1, 6), var("x")),
        ),
        rat(1, 27),
    );
    let claim = poly_claim("x", lhs, rhs);
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::PolyIdentityQ {
            coeffs: vec![
                CertRat::new(-1, 27),
                CertRat::new(1, 6),
                CertRat::new(-1, 4),
                CertRat::new(1, 8),
            ],
        },
    };
    assert_eq!(
        verify_certificate(&env, &claim, &Budget::default()),
        Ok(Verdict::Accepted)
    );
}
