//! Adversarial security, DoS, budget, canonicality, and interval-soundness boundary tests
//! for the isolated `math-cert-legacy` Micro-TCB.

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertError, CertExpr, CertRat, CertificateEnvelope, Claim,
    ClosedRatInterval, Completeness, Conclusion, ImplicationOpSpec, Witness,
    reject_duplicate_json_keys, verify_certificate, verify_certificate_json,
};

fn zero_claim() -> Claim {
    Claim {
        problem: CertExpr::Rat {
            value: CertRat::from_int(0),
        },
        targets: Vec::new(),
        base_set: BaseSet::Rationals,
        domain_restrictions: Vec::new(),
        assumptions: Vec::new(),
        conclusion: Conclusion::Identity {
            lhs: CertExpr::Rat {
                value: CertRat::from_int(0),
            },
            rhs: CertExpr::Rat {
                value: CertRat::from_int(0),
            },
        },
        completeness: Completeness::Complete,
    }
}

fn nested_add_claim() -> Claim {
    let x = CertExpr::Var {
        name: "x".to_string(),
    };
    let nested = CertExpr::Add {
        left: Box::new(CertExpr::Add {
            left: Box::new(x.clone()),
            right: Box::new(x.clone()),
        }),
        right: Box::new(x.clone()),
    };
    let rhs = CertExpr::Mul {
        left: Box::new(CertExpr::Rat {
            value: CertRat::from_int(3),
        }),
        right: Box::new(x),
    };
    Claim {
        problem: CertExpr::Eq {
            lhs: Box::new(nested.clone()),
            rhs: Box::new(rhs.clone()),
        },
        targets: vec!["x".to_string()],
        base_set: BaseSet::Rationals,
        domain_restrictions: Vec::new(),
        assumptions: Vec::new(),
        conclusion: Conclusion::Identity { lhs: nested, rhs },
        completeness: Completeness::Complete,
    }
}

#[test]
fn json_guard_rejects_duplicate_escaped_nested_deep_and_oversized_payloads() {
    assert_eq!(
        reject_duplicate_json_keys(r#"{"a":1,"a":2}"#),
        Err(CertError::DuplicateKey)
    );
    assert_eq!(
        reject_duplicate_json_keys(r#"{"outer":[{"x":1,"\u0078":2}]}"#),
        Err(CertError::DuplicateKey)
    );
    assert_eq!(
        reject_duplicate_json_keys(r#"{"a":1} trailing"#),
        Err(CertError::MalformedEnvelope("trailing_json_tokens"))
    );
    assert!(matches!(
        reject_duplicate_json_keys(r#"{"a":"unterminated"#),
        Err(CertError::MalformedEnvelope("unterminated_string"))
    ));
    assert!(matches!(
        reject_duplicate_json_keys(r#"{"a":"bad\"#),
        Err(CertError::MalformedEnvelope(_))
    ));

    let deep_json = format!("{}0{}", "[".repeat(66), "]".repeat(66));
    assert_eq!(
        reject_duplicate_json_keys(&deep_json),
        Err(CertError::BudgetExceeded("json_depth"))
    );

    let oversized = format!(r#"{{"pad":"{}"}}"#, "a".repeat(1_048_577));
    assert_eq!(
        reject_duplicate_json_keys(&oversized),
        Err(CertError::BudgetExceeded("json_bytes"))
    );
}

#[test]
fn envelope_version_claim_mismatch_and_sound_only_completeness_fail_closed() {
    let claim = zero_claim();
    let bad_ver = CertificateEnvelope {
        version: CERT_VERSION + 1,
        claim: claim.clone(),
        witness: Witness::PolyIdentityQ { coeffs: Vec::new() },
    };
    assert_eq!(
        verify_certificate(&bad_ver, &claim, &Budget::default()),
        Err(CertError::UnsupportedVersion(CERT_VERSION + 1))
    );

    let mut altered = claim.clone();
    altered.base_set = BaseSet::Reals;
    let good_ver = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::PolyIdentityQ { coeffs: Vec::new() },
    };
    assert_eq!(
        verify_certificate(&good_ver, &altered, &Budget::default()),
        Err(CertError::ClaimMismatch)
    );

    let imp_claim = Claim {
        problem: CertExpr::PolyEqStep {
            lhs: vec![CertRat::from_int(2)],
            rhs: vec![CertRat::from_int(2)],
        },
        targets: Vec::new(),
        base_set: BaseSet::Reals,
        domain_restrictions: Vec::new(),
        assumptions: Vec::new(),
        conclusion: Conclusion::ImplicationResult {
            lhs_after: vec![CertRat::from_int(4)],
            rhs_after: vec![CertRat::from_int(4)],
        },
        completeness: Completeness::Complete,
    };
    let imp_env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: imp_claim.clone(),
        witness: Witness::ImplicationStepQ {
            op_spec: ImplicationOpSpec::SquareBothSides,
        },
    };
    assert_eq!(
        verify_certificate(&imp_env, &imp_claim, &Budget::default()),
        Err(CertError::CompletenessUnproved)
    );

    assert_eq!(
        verify_certificate_json(r#"{"version":1,"version":1}"#, &claim, &Budget::default()),
        Err(CertError::DuplicateKey)
    );
}

#[test]
fn noncanonical_rationals_and_budget_caps_fail_closed() {
    for bad in [
        CertRat::new(1, 0),
        CertRat::new(1, -2),
        CertRat::new(2, 4),
        CertRat::new(-6, 9),
        CertRat::new(0, 2),
    ] {
        assert_eq!(bad.to_exact(64), Err(CertError::NonCanonicalRational));
    }

    let claim = nested_add_claim();
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::PolyIdentityQ {
            coeffs: vec![CertRat::from_int(0), CertRat::from_int(3)],
        },
    };
    let tiny_depth = Budget {
        max_depth: 1,
        ..Budget::default()
    };
    assert!(matches!(
        verify_certificate(&env, &claim, &tiny_depth),
        Err(CertError::BudgetExceeded(_))
    ));
    let tiny_nodes = Budget {
        max_nodes: 2,
        ..Budget::default()
    };
    assert!(matches!(
        verify_certificate(&env, &claim, &tiny_nodes),
        Err(CertError::BudgetExceeded(_))
    ));
}

#[test]
fn rat_interval_arithmetic_bounds_fail_closed() -> Result<(), CertError> {
    let b = Budget::default();
    let q = |n: i64, d: i64| CertRat::new(n, d).to_exact(64);

    assert_eq!(
        ClosedRatInterval::new(q(2, 1)?, q(1, 1)?),
        Err(CertError::MalformedEnvelope("inverted_interval_bounds"))
    );

    let unit = ClosedRatInterval::new(q(1, 1)?, q(1, 1)?)?;
    for zero_div in [
        ClosedRatInterval::new(q(0, 1)?, q(1, 1)?)?,
        ClosedRatInterval::new(q(-1, 1)?, q(0, 1)?)?,
        ClosedRatInterval::new(q(-1, 1)?, q(1, 1)?)?,
    ] {
        assert_eq!(
            unit.checked_div(&zero_div, &b),
            Err(CertError::MalformedEnvelope(
                "interval_divisor_contains_zero"
            ))
        );
    }

    let neg_div = ClosedRatInterval::new(q(-2, 1)?, q(-1, 1)?)?;
    let quot = unit.checked_div(&neg_div, &b)?;
    assert_eq!(quot.lo(), &q(-1, 1)?);
    assert_eq!(quot.hi(), &q(-1, 2)?);

    let straddle = ClosedRatInterval::new(q(-2, 1)?, q(3, 1)?)?;
    let sq = straddle.checked_pow(2, &b)?;
    assert_eq!(sq.lo(), &q(0, 1)?);
    assert_eq!(sq.hi(), &q(9, 1)?);
    let cube = straddle.checked_pow(3, &b)?;
    assert_eq!(cube.lo(), &q(-8, 1)?);
    assert_eq!(cube.hi(), &q(27, 1)?);
    let tiny_exp = Budget {
        max_exponent: 2,
        ..b
    };
    assert_eq!(
        straddle.checked_pow(3, &tiny_exp),
        Err(CertError::BudgetExceeded("interval_exponent"))
    );
    Ok(())
}

#[test]
fn rat_interval_root_isolation_rejects_non_monotone_and_unsorted_boxes() -> Result<(), CertError> {
    let b = Budget::default();
    let q = |n: i64, d: i64| CertRat::new(n, d).to_exact(64);
    // P(x) = x^3 - 6x^2 + 11x - 6 = (x-1)(x-2)(x-3), P'(x) = 3x^2 - 12x + 11.
    let poly = vec![q(-6, 1)?, q(11, 1)?, q(-6, 1)?, q(1, 1)?];
    let b1 = ClosedRatInterval::new(q(7, 8)?, q(9, 8)?)?;
    let b2 = ClosedRatInterval::new(q(31, 16)?, q(33, 16)?)?;
    let b3 = ClosedRatInterval::new(q(47, 16)?, q(49, 16)?)?;
    assert_eq!(
        ClosedRatInterval::check_root_isolation_list(
            &poly,
            &[b1.clone(), b2.clone(), b3.clone()],
            &b
        ),
        Ok(())
    );

    let wide = ClosedRatInterval::new(q(0, 1)?, q(4, 1)?)?;
    assert_eq!(
        ClosedRatInterval::check_root_isolation_box(&poly, &wide, &b),
        Err(CertError::ConclusionMismatch)
    );
    assert_eq!(
        ClosedRatInterval::check_root_isolation_list(&poly, &[b2, b1], &b),
        Err(CertError::ConclusionMismatch)
    );
    let deg = ClosedRatInterval::point(q(1, 1)?);
    assert_eq!(
        ClosedRatInterval::check_root_isolation_box(&poly, &deg, &b),
        Err(CertError::ConclusionMismatch)
    );
    Ok(())
}
