//! Conformance tests for `GeoSeriesQ` (Route #11).
//!
//! Mirrors `formal/lean/Conformance.lean`.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertError, CertExpr, CertRat, CertificateEnvelope, Claim,
    Completeness, Conclusion, Verdict, Witness, verify_certificate, verify_certificate_json,
};

fn geo_claim(first_term: CertRat, ratio: CertRat, sum: CertRat) -> Claim {
    Claim {
        problem: CertExpr::GeoSeries { first_term, ratio },
        targets: Vec::new(),
        base_set: BaseSet::Rationals,
        domain_restrictions: Vec::new(),
        assumptions: Vec::new(),
        conclusion: Conclusion::GeoSeriesSum { sum },
        completeness: Completeness::Complete,
    }
}

#[test]
fn accepts_convergent_positive_alternating_and_zero_ratio_series_json() {
    let cases = [
        (
            CertRat::from_int(1),
            CertRat::new(1, 2),
            CertRat::from_int(2),
        ),
        (
            CertRat::from_int(3),
            CertRat::new(-1, 3),
            CertRat::new(9, 4),
        ),
        (CertRat::new(2, 5), CertRat::from_int(0), CertRat::new(2, 5)),
    ];
    for (first_term, ratio, sum) in cases {
        let claim = geo_claim(first_term.clone(), ratio.clone(), sum);
        let env = CertificateEnvelope {
            version: CERT_VERSION,
            claim: claim.clone(),
            witness: Witness::GeoSeriesQ { first_term, ratio },
        };
        let json = serde_json::to_string(&env).unwrap();
        assert_eq!(
            verify_certificate_json(&json, &claim, &Budget::default()),
            Ok(Verdict::Accepted)
        );
    }
}

fn geo_env(first_term: CertRat, ratio: CertRat, sum: CertRat) -> (Claim, CertificateEnvelope) {
    let claim = geo_claim(first_term.clone(), ratio.clone(), sum);
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::GeoSeriesQ { first_term, ratio },
    };
    (claim, env)
}

#[test]
fn rejects_divergent_forged_and_noncanonical_geo_series() {
    let bad_ratio_cases = [
        (
            CertRat::from_int(1),
            CertRat::from_int(1),
            CertRat::from_int(1),
        ),
        (
            CertRat::from_int(1),
            CertRat::from_int(-1),
            CertRat::new(1, 2),
        ),
        (
            CertRat::from_int(1),
            CertRat::new(3, 2),
            CertRat::from_int(-2),
        ),
    ];
    for (a, r, s) in bad_ratio_cases {
        let (claim, env) = geo_env(a, r, s);
        assert_eq!(
            verify_certificate(&env, &claim, &Budget::default()),
            Err(CertError::NonCanonicalWitness)
        );
    }

    let (c_forged, e_forged) = geo_env(
        CertRat::from_int(1),
        CertRat::new(1, 2),
        CertRat::from_int(3),
    );
    assert_eq!(
        verify_certificate(&e_forged, &c_forged, &Budget::default()),
        Err(CertError::ConclusionMismatch)
    );

    let (c_noncan, e_noncan) = geo_env(
        CertRat::from_int(1),
        CertRat::new(2, 4),
        CertRat::from_int(2),
    );
    assert_eq!(
        verify_certificate(&e_noncan, &c_noncan, &Budget::default()),
        Err(CertError::NonCanonicalRational)
    );
}
