//! Conformance tests for `Witness::PolySignIntervalQ` (soundness & completeness).
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertBound, CertError, CertExpr, CertInterval, CertRat,
    CertRelOp, CertificateEnvelope, Claim, Completeness, Conclusion, RootFactor, Verdict, Witness,
    verify_certificate, verify_certificate_json,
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

fn rf(n: i64, multiplicity: u32) -> RootFactor {
    RootFactor {
        root: CertRat::from_int(n),
        multiplicity,
    }
}

fn inf() -> CertBound {
    CertBound {
        value: None,
        closed: false,
    }
}

fn open(n: i64) -> CertBound {
    CertBound {
        value: Some(CertRat::from_int(n)),
        closed: false,
    }
}

fn closed(n: i64) -> CertBound {
    CertBound {
        value: Some(CertRat::from_int(n)),
        closed: true,
    }
}

fn iv(lower: CertBound, upper: CertBound) -> CertInterval {
    CertInterval { lower, upper }
}

fn ineq_claim(rel: CertRelOp, lhs: CertExpr, rhs: CertExpr, intervals: Vec<CertInterval>) -> Claim {
    Claim {
        problem: CertExpr::Ineq {
            rel,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        },
        targets: vec!["x".to_owned()],
        base_set: BaseSet::Reals,
        domain_restrictions: Vec::new(),
        assumptions: Vec::new(),
        conclusion: Conclusion::IntervalSet { intervals },
        completeness: Completeness::Complete,
    }
}

fn check(claim: &Claim, leading: i64, factors: Vec<RootFactor>) -> Result<Verdict, CertError> {
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::PolySignIntervalQ {
            leading: CertRat::from_int(leading),
            factors,
        },
    };
    verify_certificate(&env, claim, &Budget::default())
}

#[test]
fn accepts_quadratic_cubic_and_even_multiplicity_inequalities() {
    // x^2 < 4  =>  (-2, 2) via JSON roundtrip
    let q_claim = ineq_claim(
        CertRelOp::Lt,
        pow(var("x"), 2),
        int(4),
        vec![iv(open(-2), open(2))],
    );
    let q_env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: q_claim.clone(),
        witness: Witness::PolySignIntervalQ {
            leading: CertRat::from_int(1),
            factors: vec![rf(-2, 1), rf(2, 1)],
        },
    };
    let json = serde_json::to_string(&q_env).unwrap();
    assert_eq!(
        verify_certificate_json(&json, &q_claim, &Budget::default()),
        Ok(Verdict::Accepted)
    );

    // (x - 1)(x - 2)(x - 3) >= 0  =>  [1, 2] U [3, +inf)
    let cubic = mul(
        mul(sub(var("x"), int(1)), sub(var("x"), int(2))),
        sub(var("x"), int(3)),
    );
    let c_claim = ineq_claim(
        CertRelOp::Ge,
        cubic,
        int(0),
        vec![iv(closed(1), closed(2)), iv(closed(3), inf())],
    );
    assert_eq!(
        check(&c_claim, 1, vec![rf(1, 1), rf(2, 1), rf(3, 1)]),
        Ok(Verdict::Accepted)
    );
}

#[test]
fn accepts_even_multiplicity_coalescing_singleton_and_empty() {
    // (x - 1)^2 >= 0 => (-inf, +inf); (x - 1)^2 <= 0 => [1, 1]; (x - 1)^2 < 0 => []
    let sq = pow(sub(var("x"), int(1)), 2);
    assert_eq!(
        check(
            &ineq_claim(CertRelOp::Ge, sq.clone(), int(0), vec![iv(inf(), inf())]),
            1,
            vec![rf(1, 2)]
        ),
        Ok(Verdict::Accepted)
    );
    assert_eq!(
        check(
            &ineq_claim(
                CertRelOp::Le,
                sq.clone(),
                int(0),
                vec![iv(closed(1), closed(1))]
            ),
            1,
            vec![rf(1, 2)]
        ),
        Ok(Verdict::Accepted)
    );
    assert_eq!(
        check(
            &ineq_claim(CertRelOp::Lt, sq, int(0), Vec::new()),
            1,
            vec![rf(1, 2)]
        ),
        Ok(Verdict::Accepted)
    );
}

#[test]
fn rejects_wrong_endpoint_closure_unsorted_roots_and_flipped_sign() {
    // x^2 < 4 with closed [-2, 2] must be rejected
    let closed_bad = ineq_claim(
        CertRelOp::Lt,
        pow(var("x"), 2),
        int(4),
        vec![iv(closed(-2), closed(2))],
    );
    assert_eq!(
        check(&closed_bad, 1, vec![rf(-2, 1), rf(2, 1)]),
        Err(CertError::ConclusionMismatch)
    );

    // Unsorted witness roots [2, -2] must be rejected as noncanonical
    let ok = ineq_claim(
        CertRelOp::Lt,
        pow(var("x"), 2),
        int(4),
        vec![iv(open(-2), open(2))],
    );
    assert_eq!(
        check(&ok, 1, vec![rf(2, 1), rf(-2, 1)]),
        Err(CertError::NonCanonicalWitness)
    );

    // Negative leading -(x^2 - 4) > 0 => (-2, 2), but claiming (-inf, -2) U (2, +inf) fails
    let neg_bad = ineq_claim(
        CertRelOp::Gt,
        sub(int(4), pow(var("x"), 2)),
        int(0),
        vec![iv(inf(), open(-2)), iv(open(2), inf())],
    );
    assert_eq!(
        check(&neg_bad, -1, vec![rf(-2, 1), rf(2, 1)]),
        Err(CertError::ConclusionMismatch)
    );
}
