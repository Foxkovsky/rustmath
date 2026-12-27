//! Conformance tests for v4.5/v4.7 Routes #12-#15:
//! `ComplexArithQ`, `CombinatoricsQ`, `NumberTheoryQ`, and `ConicCheckQ`.
//!
//! Mirrors `formal/lean/Conformance.lean`.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertComplex, CertComplexExpr, CertError, CertExpr, CertRat,
    CertificateEnvelope, Claim, CombOp, Completeness, Conclusion, ConicCoeffs, ConicFamily,
    Verdict, Witness, verify_certificate, verify_certificate_json,
};

fn c(re: i64, im: i64) -> CertComplex {
    CertComplex {
        re: CertRat::from_int(re),
        im: CertRat::from_int(im),
    }
}

fn c_const(re: i64, im: i64) -> Box<CertComplexExpr> {
    Box::new(CertComplexExpr::Const { value: c(re, im) })
}

fn replay(
    problem: CertExpr,
    base_set: BaseSet,
    conclusion: Conclusion,
    witness: Witness,
) -> Result<Verdict, CertError> {
    let claim = Claim {
        problem,
        targets: Vec::new(),
        base_set,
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
fn complex_arith_accepts_mul_div_pow_and_conj() {
    let cases = [
        (
            CertComplexExpr::Mul {
                left: c_const(1, 2),
                right: c_const(3, -4),
            },
            c(11, 2),
        ),
        (
            CertComplexExpr::Div {
                num: c_const(1, 1),
                den: c_const(1, -1),
            },
            c(0, 1),
        ),
        (
            CertComplexExpr::Pow {
                base: c_const(1, 1),
                exp: 2,
            },
            c(0, 2),
        ),
        (
            CertComplexExpr::Conj {
                inner: c_const(2, -3),
            },
            c(2, 3),
        ),
    ];
    for (expr, value) in cases {
        assert_eq!(
            replay(
                CertExpr::ComplexArith { expr },
                BaseSet::Complex,
                Conclusion::ComplexValue {
                    value: value.clone()
                },
                Witness::ComplexArithQ { value },
            ),
            Ok(Verdict::Accepted)
        );
    }
}

#[test]
fn complex_arith_rejects_div_zero_and_forged_sign() {
    assert_eq!(
        replay(
            CertExpr::ComplexArith {
                expr: CertComplexExpr::Div {
                    num: c_const(1, 0),
                    den: c_const(0, 0),
                },
            },
            BaseSet::Complex,
            Conclusion::ComplexValue { value: c(0, 0) },
            Witness::ComplexArithQ { value: c(0, 0) },
        ),
        Err(CertError::NonCanonicalWitness)
    );
    assert_eq!(
        replay(
            CertExpr::ComplexArith {
                expr: CertComplexExpr::Mul {
                    left: c_const(1, 2),
                    right: c_const(3, -4),
                },
            },
            BaseSet::Complex,
            Conclusion::ComplexValue { value: c(11, -2) },
            Witness::ComplexArithQ { value: c(11, -2) },
        ),
        Err(CertError::ConclusionMismatch)
    );
}

#[test]
fn combinatorics_accepts_exact_values_and_rejects_invalid_cases() {
    for (comb_op, n, k, dec) in [
        (CombOp::Factorial, 5, 0, "120"),
        (CombOp::Choose, 5, 2, "10"),
        (CombOp::Choose, 10, 3, "120"),
        (CombOp::Perm, 5, 2, "20"),
    ] {
        assert_eq!(
            replay(
                CertExpr::Combinatorics { comb_op, n, k },
                BaseSet::Integers,
                Conclusion::CombValue {
                    decimal: dec.to_owned()
                },
                Witness::CombinatoricsQ {
                    decimal: dec.to_owned()
                },
            ),
            Ok(Verdict::Accepted)
        );
    }
    assert_eq!(
        replay(
            CertExpr::Combinatorics {
                comb_op: CombOp::Choose,
                n: 3,
                k: 5,
            },
            BaseSet::Integers,
            Conclusion::CombValue {
                decimal: "0".to_owned()
            },
            Witness::CombinatoricsQ {
                decimal: "0".to_owned()
            },
        ),
        Err(CertError::NonCanonicalWitness)
    );
    assert_eq!(
        replay(
            CertExpr::Combinatorics {
                comb_op: CombOp::Choose,
                n: 5,
                k: 2,
            },
            BaseSet::Integers,
            Conclusion::CombValue {
                decimal: "11".to_owned()
            },
            Witness::CombinatoricsQ {
                decimal: "11".to_owned()
            },
        ),
        Err(CertError::ConclusionMismatch)
    );
}

#[test]
fn number_theory_accepts_bezout_gcd_lcm_and_mod_inverse() {
    let w_bez = Witness::NumberTheoryQ {
        gcd: 6,
        bezout_u: -1,
        bezout_v: 3,
    };
    assert_eq!(
        replay(
            CertExpr::GcdPair { a: 48, b: 18 },
            BaseSet::Integers,
            Conclusion::GcdValue { gcd: 6 },
            w_bez.clone(),
        ),
        Ok(Verdict::Accepted)
    );
    assert_eq!(
        replay(
            CertExpr::LcmPair { a: 48, b: 18 },
            BaseSet::Integers,
            Conclusion::LcmValue { lcm: 144 },
            w_bez,
        ),
        Ok(Verdict::Accepted)
    );
    assert_eq!(
        replay(
            CertExpr::ModInverse { a: 3, modulus: 11 },
            BaseSet::Integers,
            Conclusion::ModInverseValue { inverse: 4 },
            Witness::NumberTheoryQ {
                gcd: 0,
                bezout_u: 0,
                bezout_v: 0
            },
        ),
        Ok(Verdict::Accepted)
    );
}

#[test]
fn number_theory_rejects_forged_gcd_and_out_of_range_inverse() {
    assert_eq!(
        replay(
            CertExpr::GcdPair { a: 48, b: 18 },
            BaseSet::Integers,
            Conclusion::GcdValue { gcd: 3 },
            Witness::NumberTheoryQ {
                gcd: 3,
                bezout_u: -1,
                bezout_v: 3
            },
        ),
        Err(CertError::ConclusionMismatch)
    );
    assert_eq!(
        replay(
            CertExpr::ModInverse { a: 3, modulus: 11 },
            BaseSet::Integers,
            Conclusion::ModInverseValue { inverse: 15 },
            Witness::NumberTheoryQ {
                gcd: 0,
                bezout_u: 0,
                bezout_v: 0
            },
        ),
        Err(CertError::NonCanonicalWitness)
    );
}

#[test]
fn conic_route_certifies_classification_and_centers_and_rejects_forgeries() {
    let ellipse = ConicCoeffs {
        a: CertRat::from_int(1),
        b: CertRat::from_int(0),
        c: CertRat::from_int(4),
        d: CertRat::from_int(-2),
        e: CertRat::from_int(16),
        f: CertRat::from_int(1),
    };
    assert_eq!(
        replay(
            CertExpr::Conic {
                coeffs: ellipse.clone()
            },
            BaseSet::Reals,
            Conclusion::ConicClass {
                family: ConicFamily::EllipseOrCircle,
                center: Some((CertRat::from_int(1), CertRat::from_int(-2))),
            },
            Witness::ConicCheckQ {
                coeffs: ellipse.clone()
            },
        ),
        Ok(Verdict::Accepted)
    );
    let bad_claim = Claim {
        problem: CertExpr::Conic {
            coeffs: ellipse.clone(),
        },
        targets: Vec::new(),
        base_set: BaseSet::Reals,
        domain_restrictions: Vec::new(),
        assumptions: Vec::new(),
        conclusion: Conclusion::ConicClass {
            family: ConicFamily::EllipseOrCircle,
            center: Some((CertRat::from_int(1), CertRat::from_int(2))),
        },
        completeness: Completeness::Complete,
    };
    let bad_env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: bad_claim.clone(),
        witness: Witness::ConicCheckQ { coeffs: ellipse },
    };
    assert_eq!(
        verify_certificate(&bad_env, &bad_claim, &Budget::default()),
        Err(CertError::ConclusionMismatch)
    );
}
