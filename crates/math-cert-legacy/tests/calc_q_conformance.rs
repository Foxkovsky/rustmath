//! Conformance tests for `PolyDerivQ` (Route #8) and `PolyIntegralQ` (Route #9).
//!
//! Mirrors `formal/lean/Conformance.lean`.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertError, CertExpr, CertRat, CertificateEnvelope, Claim,
    Completeness, Conclusion, Verdict, Witness, verify_certificate, verify_certificate_json,
};

fn rat(n: i64) -> CertExpr {
    CertExpr::Rat {
        value: CertRat::from_int(n),
    }
}

fn rats(vals: &[i64]) -> Vec<CertRat> {
    vals.iter().map(|&n| CertRat::from_int(n)).collect()
}

fn var_x() -> CertExpr {
    CertExpr::Var {
        name: "x".to_owned(),
    }
}

fn add(l: CertExpr, r: CertExpr) -> CertExpr {
    CertExpr::Add {
        left: Box::new(l),
        right: Box::new(r),
    }
}

fn sub(l: CertExpr, r: CertExpr) -> CertExpr {
    CertExpr::Sub {
        left: Box::new(l),
        right: Box::new(r),
    }
}

fn mul(l: CertExpr, r: CertExpr) -> CertExpr {
    CertExpr::Mul {
        left: Box::new(l),
        right: Box::new(r),
    }
}

fn pow(base: CertExpr, exp: u32) -> CertExpr {
    CertExpr::Pow {
        base: Box::new(base),
        exp,
    }
}

fn base_claim(problem: CertExpr, conclusion: Conclusion) -> Claim {
    Claim {
        problem,
        targets: vec!["x".to_owned()],
        base_set: BaseSet::Rationals,
        domain_restrictions: Vec::new(),
        assumptions: Vec::new(),
        conclusion,
        completeness: Completeness::Complete,
    }
}

fn cubic_poly() -> CertExpr {
    add(sub(pow(var_x(), 3), mul(rat(3), pow(var_x(), 2))), rat(5))
}

fn quadratic_integrand() -> CertExpr {
    add(
        sub(mul(rat(3), pow(var_x(), 2)), mul(rat(2), var_x())),
        rat(1),
    )
}

#[test]
fn accepts_first_and_second_order_polynomial_derivatives() {
    let poly = cubic_poly();
    let d1 = sub(mul(rat(3), pow(var_x(), 2)), mul(rat(6), var_x()));
    let c1 = base_claim(
        poly.clone(),
        Conclusion::PolyDerivative {
            order: 1,
            derivative: d1,
        },
    );
    let e1 = CertificateEnvelope {
        version: CERT_VERSION,
        claim: c1.clone(),
        witness: Witness::PolyDerivQ {
            input_coeffs: rats(&[5, 0, -3, 1]),
            deriv_coeffs: rats(&[0, -6, 3]),
        },
    };
    let json = serde_json::to_string(&e1).unwrap();
    assert_eq!(
        verify_certificate_json(&json, &c1, &Budget::default()),
        Ok(Verdict::Accepted)
    );

    let d2 = sub(mul(rat(6), var_x()), rat(6));
    let c2 = base_claim(
        poly,
        Conclusion::PolyDerivative {
            order: 2,
            derivative: d2,
        },
    );
    let e2 = CertificateEnvelope {
        version: CERT_VERSION,
        claim: c2.clone(),
        witness: Witness::PolyDerivQ {
            input_coeffs: rats(&[5, 0, -3, 1]),
            deriv_coeffs: rats(&[-6, 6]),
        },
    };
    assert_eq!(
        verify_certificate(&e2, &c2, &Budget::default()),
        Ok(Verdict::Accepted)
    );
}

#[test]
fn rejects_zero_order_and_mutated_polynomial_derivatives() {
    let poly = cubic_poly();
    let c0 = base_claim(
        poly.clone(),
        Conclusion::PolyDerivative {
            order: 0,
            derivative: poly.clone(),
        },
    );
    let e0 = CertificateEnvelope {
        version: CERT_VERSION,
        claim: c0.clone(),
        witness: Witness::PolyDerivQ {
            input_coeffs: rats(&[5, 0, -3, 1]),
            deriv_coeffs: rats(&[5, 0, -3, 1]),
        },
    };
    assert_eq!(
        verify_certificate(&e0, &c0, &Budget::default()),
        Err(CertError::NonCanonicalWitness)
    );

    let c_bad = base_claim(
        poly,
        Conclusion::PolyDerivative {
            order: 1,
            derivative: sub(mul(rat(3), pow(var_x(), 2)), mul(rat(5), var_x())),
        },
    );
    let e_bad = CertificateEnvelope {
        version: CERT_VERSION,
        claim: c_bad.clone(),
        witness: Witness::PolyDerivQ {
            input_coeffs: rats(&[5, 0, -3, 1]),
            deriv_coeffs: rats(&[0, -5, 3]),
        },
    };
    assert_eq!(
        verify_certificate(&e_bad, &c_bad, &Budget::default()),
        Err(CertError::ConclusionMismatch)
    );
}

#[test]
fn accepts_antiderivative_and_ftc_with_constant_shift() {
    let integrand = quadratic_integrand();
    let antideriv = add(sub(pow(var_x(), 3), pow(var_x(), 2)), var_x());
    let ca = base_claim(
        integrand.clone(),
        Conclusion::PolyAntiderivative {
            antiderivative: antideriv,
        },
    );
    let ea = CertificateEnvelope {
        version: CERT_VERSION,
        claim: ca.clone(),
        witness: Witness::PolyIntegralQ {
            integrand_coeffs: rats(&[1, -2, 3]),
            antideriv_coeffs: rats(&[0, 1, -1, 1]),
        },
    };
    assert_eq!(
        verify_certificate(&ea, &ca, &Budget::default()),
        Ok(Verdict::Accepted)
    );

    // Constant +7 in antiderivative cancels in F(2) - F(0) = 6
    let cd = base_claim(
        integrand,
        Conclusion::PolyDefiniteIntegral {
            lower: CertRat::from_int(0),
            upper: CertRat::from_int(2),
            value: CertRat::from_int(6),
        },
    );
    let ed = CertificateEnvelope {
        version: CERT_VERSION,
        claim: cd.clone(),
        witness: Witness::PolyIntegralQ {
            integrand_coeffs: rats(&[1, -2, 3]),
            antideriv_coeffs: rats(&[7, 1, -1, 1]),
        },
    };
    let json = serde_json::to_string(&ed).unwrap();
    assert_eq!(
        verify_certificate_json(&json, &cd, &Budget::default()),
        Ok(Verdict::Accepted)
    );
}

#[test]
fn rejects_forged_ftc_definite_integral_value() {
    let cd_bad = base_claim(
        quadratic_integrand(),
        Conclusion::PolyDefiniteIntegral {
            lower: CertRat::from_int(0),
            upper: CertRat::from_int(2),
            value: CertRat::from_int(7),
        },
    );
    let ed_bad = CertificateEnvelope {
        version: CERT_VERSION,
        claim: cd_bad.clone(),
        witness: Witness::PolyIntegralQ {
            integrand_coeffs: rats(&[1, -2, 3]),
            antideriv_coeffs: rats(&[7, 1, -1, 1]),
        },
    };
    assert_eq!(
        verify_certificate(&ed_bad, &cd_bad, &Budget::default()),
        Err(CertError::ConclusionMismatch)
    );
}
