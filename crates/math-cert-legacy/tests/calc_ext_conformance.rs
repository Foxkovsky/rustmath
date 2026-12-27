//! Conformance tests for Routes #18 (`TaylorPolyQ`), #19 (`VectorAlgebraQ`), and #20 (`LaplacePolyQ`).
//!
//! Mirrors `formal/lean/Conformance.lean`.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertError, CertExpr, CertRat, CertificateEnvelope, Claim,
    Completeness, Conclusion, Verdict, Witness, verify_certificate_json,
};

fn rats(vals: &[i64]) -> Vec<CertRat> {
    vals.iter().map(|&n| CertRat::from_int(n)).collect()
}

fn replay(
    problem: CertExpr,
    conclusion: Conclusion,
    witness: Witness,
) -> Result<Verdict, CertError> {
    let claim = Claim {
        problem,
        targets: Vec::new(),
        base_set: BaseSet::Rationals,
        domain_restrictions: Vec::new(),
        assumptions: Vec::new(),
        conclusion,
        completeness: Completeness::Complete,
    };
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness,
    };
    let json = serde_json::to_string(&env).unwrap();
    verify_certificate_json(&json, &claim, &Budget::default())
}

#[test]
fn taylor_poly_accepts_exact_expansion_and_rejects_forged_coeff() {
    let poly = rats(&[5, -1, 2, 1]);
    let good = rats(&[7, 6, 5, 1]);
    assert_eq!(
        replay(
            CertExpr::TaylorPoly {
                poly: poly.clone(),
                x0: CertRat::from_int(1),
            },
            Conclusion::TaylorCoeffs {
                coeffs: good.clone()
            },
            Witness::TaylorPolyQ { coeffs: good },
        ),
        Ok(Verdict::Accepted)
    );
    let bad = rats(&[7, 6, 10, 1]);
    assert_eq!(
        replay(
            CertExpr::TaylorPoly {
                poly,
                x0: CertRat::from_int(1),
            },
            Conclusion::TaylorCoeffs {
                coeffs: bad.clone()
            },
            Witness::TaylorPolyQ { coeffs: bad },
        ),
        Err(CertError::ConclusionMismatch)
    );
}

#[test]
fn vector_dot_accepts_and_rejects_forgeries() {
    let u1 = rats(&[1, 2, 3]);
    let v1 = rats(&[4, -5, 6]);
    assert_eq!(
        replay(
            CertExpr::VectorPair {
                u: u1.clone(),
                v: v1.clone(),
            },
            Conclusion::VectorDotValue {
                value: CertRat::from_int(12)
            },
            Witness::VectorAlgebraQ {
                u: u1.clone(),
                v: v1.clone(),
            },
        ),
        Ok(Verdict::Accepted)
    );
    assert_eq!(
        replay(
            CertExpr::VectorPair {
                u: u1.clone(),
                v: v1.clone(),
            },
            Conclusion::VectorDotValue {
                value: CertRat::from_int(13)
            },
            Witness::VectorAlgebraQ { u: u1, v: v1 },
        ),
        Err(CertError::ConclusionMismatch)
    );
}

#[test]
fn vector_cross3_accepts_and_rejects_forgeries() {
    let u2 = rats(&[1, 2, 3]);
    let v2 = rats(&[4, 5, 6]);
    assert_eq!(
        replay(
            CertExpr::VectorPair {
                u: u2.clone(),
                v: v2.clone(),
            },
            Conclusion::VectorCross3Value {
                vector: rats(&[-3, 6, -3])
            },
            Witness::VectorAlgebraQ {
                u: u2.clone(),
                v: v2.clone(),
            },
        ),
        Ok(Verdict::Accepted)
    );
    assert_eq!(
        replay(
            CertExpr::VectorPair {
                u: u2.clone(),
                v: v2.clone(),
            },
            Conclusion::VectorCross3Value {
                vector: rats(&[3, 6, -3])
            },
            Witness::VectorAlgebraQ { u: u2, v: v2 },
        ),
        Err(CertError::ConclusionMismatch)
    );
}

#[test]
fn laplace_poly_accepts_exact_transform_and_rejects_forged_factorial() {
    let time_poly = rats(&[3, 2, 1, 5]);
    assert_eq!(
        replay(
            CertExpr::LaplacePoly {
                time_poly: time_poly.clone()
            },
            Conclusion::LaplacePolyCoeffs {
                laplace_coeffs: rats(&[3, 2, 2, 30])
            },
            Witness::LaplacePolyQ {
                time_poly: time_poly.clone()
            },
        ),
        Ok(Verdict::Accepted)
    );
    assert_eq!(
        replay(
            CertExpr::LaplacePoly {
                time_poly: time_poly.clone()
            },
            Conclusion::LaplacePolyCoeffs {
                laplace_coeffs: rats(&[3, 2, 1, 5])
            },
            Witness::LaplacePolyQ { time_poly },
        ),
        Err(CertError::ConclusionMismatch)
    );
}
