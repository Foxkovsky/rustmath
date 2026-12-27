//! Conformance tests for Routes #16 (`MatrixDecompQ`) and #17 (`OdePolyQ`).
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

fn mat(rows: &[&[i64]]) -> Vec<Vec<CertRat>> {
    rows.iter().map(|r| rats(r)).collect()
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
        completeness: Completeness::SoundOnly,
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
fn matrix_lu_accepts_valid_and_rejects_non_triangular() {
    let p = mat(&[&[1, 0], &[0, 1]]);
    let a = mat(&[&[2, 1], &[4, 5]]);
    let l = mat(&[&[1, 0], &[2, 1]]);
    let u = mat(&[&[2, 1], &[0, 3]]);

    assert_eq!(
        replay(
            CertExpr::Matrix { rows: a.clone() },
            Conclusion::MatrixLuDecomp {
                p_mat: p.clone(),
                l_mat: l.clone(),
                u_mat: u.clone(),
            },
            Witness::MatrixDecompQ { matrix: a.clone() },
        ),
        Ok(Verdict::Accepted)
    );
    assert_eq!(
        replay(
            CertExpr::Matrix { rows: a.clone() },
            Conclusion::MatrixLuDecomp {
                p_mat: p.clone(),
                l_mat: mat(&[&[2, 0], &[2, 1]]),
                u_mat: u,
            },
            Witness::MatrixDecompQ { matrix: a.clone() },
        ),
        Err(CertError::NonCanonicalWitness)
    );
    assert_eq!(
        replay(
            CertExpr::Matrix { rows: a.clone() },
            Conclusion::MatrixLuDecomp {
                p_mat: p,
                l_mat: l,
                u_mat: mat(&[&[2, 1], &[1, 3]]),
            },
            Witness::MatrixDecompQ { matrix: a },
        ),
        Err(CertError::NonCanonicalWitness)
    );
}

#[test]
fn matrix_nullspace_accepts_valid_and_rejects_zero_or_forged() {
    let null_a = mat(&[&[1, 2], &[2, 4]]);
    assert_eq!(
        replay(
            CertExpr::Matrix {
                rows: null_a.clone()
            },
            Conclusion::MatrixNullspaceVec {
                vector: rats(&[-2, 1])
            },
            Witness::MatrixDecompQ {
                matrix: null_a.clone()
            },
        ),
        Ok(Verdict::Accepted)
    );
    assert_eq!(
        replay(
            CertExpr::Matrix {
                rows: null_a.clone()
            },
            Conclusion::MatrixNullspaceVec {
                vector: rats(&[0, 0])
            },
            Witness::MatrixDecompQ {
                matrix: null_a.clone()
            },
        ),
        Err(CertError::NonCanonicalWitness)
    );
    assert_eq!(
        replay(
            CertExpr::Matrix {
                rows: null_a.clone()
            },
            Conclusion::MatrixNullspaceVec {
                vector: rats(&[1, 1])
            },
            Witness::MatrixDecompQ { matrix: null_a },
        ),
        Err(CertError::ConclusionMismatch)
    );
}

#[test]
fn ode_poly_route_accepts_verified_solution_and_ivp_and_rejects_forgeries() {
    // y'' + 2y' + y = x^2 + 4x + 2  has solution y(x) = x^2 with y(1) = 1
    let forcing = rats(&[2, 4, 1]);
    let sol = rats(&[0, 0, 1]);
    assert_eq!(
        replay(
            CertExpr::OdeLinearConst {
                a2: CertRat::from_int(1),
                a1: CertRat::from_int(2),
                a0: CertRat::from_int(1),
                forcing: forcing.clone(),
                ic: Some((CertRat::from_int(1), CertRat::from_int(1))),
            },
            Conclusion::OdePolySolution {
                solution_coeffs: sol.clone()
            },
            Witness::OdePolyQ {
                solution_coeffs: sol.clone()
            },
        ),
        Ok(Verdict::Accepted)
    );
    // Reject forged constant shift y = x^2 + 1
    assert_eq!(
        replay(
            CertExpr::OdeLinearConst {
                a2: CertRat::from_int(1),
                a1: CertRat::from_int(2),
                a0: CertRat::from_int(1),
                forcing: forcing.clone(),
                ic: None,
            },
            Conclusion::OdePolySolution {
                solution_coeffs: rats(&[1, 0, 1])
            },
            Witness::OdePolyQ {
                solution_coeffs: rats(&[1, 0, 1])
            },
        ),
        Err(CertError::ConclusionMismatch)
    );
    // Reject wrong initial condition y(1) = 2
    assert_eq!(
        replay(
            CertExpr::OdeLinearConst {
                a2: CertRat::from_int(1),
                a1: CertRat::from_int(2),
                a0: CertRat::from_int(1),
                forcing,
                ic: Some((CertRat::from_int(1), CertRat::from_int(2))),
            },
            Conclusion::OdePolySolution {
                solution_coeffs: sol.clone()
            },
            Witness::OdePolyQ {
                solution_coeffs: sol
            },
        ),
        Err(CertError::ConclusionMismatch)
    );
}
