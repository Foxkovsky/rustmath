//! Conformance tests for `MatrixEigenQ` (Route #10).
//!
//! Mirrors `formal/lean/Conformance.lean`.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertError, CertExpr, CertRat, CertificateEnvelope, Claim,
    Completeness, Conclusion, Verdict, Witness, verify_certificate, verify_certificate_json,
};

fn rats(vals: &[i64]) -> Vec<CertRat> {
    vals.iter().map(|&n| CertRat::from_int(n)).collect()
}

fn mat(rows: &[&[i64]]) -> Vec<Vec<CertRat>> {
    rows.iter().map(|r| rats(r)).collect()
}

fn eigen_claim(rows: Vec<Vec<CertRat>>, eigenvalue: CertRat, eigenvector: Vec<CertRat>) -> Claim {
    Claim {
        problem: CertExpr::Matrix { rows },
        targets: Vec::new(),
        base_set: BaseSet::Rationals,
        domain_restrictions: Vec::new(),
        assumptions: Vec::new(),
        conclusion: Conclusion::MatrixEigenpair {
            eigenvalue,
            eigenvector,
        },
        completeness: Completeness::SoundOnly,
    }
}

#[test]
fn accepts_valid_2x2_and_3x3_eigenpairs_via_json_roundtrip() {
    let a3 = mat(&[&[2, -1, 2], &[5, -3, 3], &[-1, 0, -2]]);
    let c3 = eigen_claim(a3.clone(), CertRat::from_int(-1), rats(&[1, 1, -1]));
    let e3 = CertificateEnvelope {
        version: CERT_VERSION,
        claim: c3.clone(),
        witness: Witness::MatrixEigenQ { matrix: a3 },
    };
    let json = serde_json::to_string(&e3).unwrap();
    assert_eq!(
        verify_certificate_json(&json, &c3, &Budget::default()),
        Ok(Verdict::Accepted)
    );

    let a2 = mat(&[&[4, 1], &[2, 3]]);
    for (lam, vec_vals) in [(5, &[1, 1][..]), (2, &[1, -2][..])] {
        let c = eigen_claim(a2.clone(), CertRat::from_int(lam), rats(vec_vals));
        let e = CertificateEnvelope {
            version: CERT_VERSION,
            claim: c.clone(),
            witness: Witness::MatrixEigenQ { matrix: a2.clone() },
        };
        assert_eq!(
            verify_certificate(&e, &c, &Budget::default()),
            Ok(Verdict::Accepted)
        );
    }
}

#[test]
fn rejects_zero_vector_forged_eigenpair_mismatched_matrix_and_noncanonical_rat() {
    let a3 = mat(&[&[2, -1, 2], &[5, -3, 3], &[-1, 0, -2]]);

    // Zero eigenvector rejected
    let c_zero = eigen_claim(a3.clone(), CertRat::from_int(-1), rats(&[0, 0, 0]));
    let e_zero = CertificateEnvelope {
        version: CERT_VERSION,
        claim: c_zero.clone(),
        witness: Witness::MatrixEigenQ { matrix: a3.clone() },
    };
    assert_eq!(
        verify_certificate(&e_zero, &c_zero, &Budget::default()),
        Err(CertError::NonCanonicalWitness)
    );

    // Wrong eigenvalue rejected
    let c_bad_lam = eigen_claim(a3.clone(), CertRat::from_int(1), rats(&[1, 1, -1]));
    let e_bad_lam = CertificateEnvelope {
        version: CERT_VERSION,
        claim: c_bad_lam.clone(),
        witness: Witness::MatrixEigenQ { matrix: a3.clone() },
    };
    assert_eq!(
        verify_certificate(&e_bad_lam, &c_bad_lam, &Budget::default()),
        Err(CertError::ConclusionMismatch)
    );

    // Wrong eigenvector rejected
    let c_bad_vec = eigen_claim(a3.clone(), CertRat::from_int(-1), rats(&[1, 2, -1]));
    let e_bad_vec = CertificateEnvelope {
        version: CERT_VERSION,
        claim: c_bad_vec.clone(),
        witness: Witness::MatrixEigenQ { matrix: a3.clone() },
    };
    assert_eq!(
        verify_certificate(&e_bad_vec, &c_bad_vec, &Budget::default()),
        Err(CertError::ConclusionMismatch)
    );

    // Non-canonical rational eigenvalue (10/2 instead of 5/1) rejected
    let a2 = mat(&[&[4, 1], &[2, 3]]);
    let c_noncan = eigen_claim(a2.clone(), CertRat::new(10, 2), rats(&[1, 1]));
    let e_noncan = CertificateEnvelope {
        version: CERT_VERSION,
        claim: c_noncan.clone(),
        witness: Witness::MatrixEigenQ { matrix: a2 },
    };
    assert_eq!(
        verify_certificate(&e_noncan, &c_noncan, &Budget::default()),
        Err(CertError::NonCanonicalRational)
    );
}
