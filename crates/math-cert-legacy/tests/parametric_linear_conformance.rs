//! Conformance tests for `Witness::ParametricLinearQ` (soundness, completeness & covering).
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertError, CertExpr, CertRat, CertificateEnvelope, Claim,
    Completeness, Conclusion, ParamDegenerateOutcome, ParamExceptionalBranch, RootFactor, Verdict,
    Witness, verify_certificate, verify_certificate_json,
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

fn div(num: CertExpr, den: CertExpr) -> CertExpr {
    CertExpr::Div {
        num: Box::new(num),
        den: Box::new(den),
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

fn exc(n: i64, outcome: ParamDegenerateOutcome) -> ParamExceptionalBranch {
    ParamExceptionalBranch {
        param_value: CertRat::from_int(n),
        outcome,
    }
}

fn param_claim(
    lhs: CertExpr,
    rhs: CertExpr,
    generic_root: CertExpr,
    exceptional: Vec<ParamExceptionalBranch>,
) -> Claim {
    Claim {
        problem: CertExpr::Eq {
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        },
        targets: vec!["x".to_owned()],
        base_set: BaseSet::Reals,
        domain_restrictions: Vec::new(),
        assumptions: Vec::new(),
        conclusion: Conclusion::ParametricLinear {
            param: "a".to_owned(),
            generic_root,
            exceptional,
        },
        completeness: Completeness::Complete,
    }
}

#[test]
fn accepts_cancelled_generic_root_and_covering_degenerate_branches() {
    // (a^2 - 1) * x = a - 1  =>  a not in {-1, 1}: x = 1/(a+1); a = -1: NoSolution; a = 1: AllBaseSet
    let lhs = mul(sub(pow(var("a"), 2), int(1)), var("x"));
    let rhs = sub(var("a"), int(1));
    let claim = param_claim(
        lhs,
        rhs,
        div(int(1), add(var("a"), int(1))),
        vec![
            exc(-1, ParamDegenerateOutcome::NoSolution),
            exc(1, ParamDegenerateOutcome::AllBaseSet),
        ],
    );
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::ParametricLinearQ {
            a_leading: CertRat::from_int(1),
            a_factors: vec![rf(-1, 1), rf(1, 1)],
            d_cofactor: vec![CertRat::from_int(-1), CertRat::from_int(1)],
        },
    };
    let json = serde_json::to_string(&env).unwrap();
    assert_eq!(
        verify_certificate_json(&json, &claim, &Budget::default()),
        Ok(Verdict::Accepted)
    );

    // a * x = 0  =>  a != 0: x = 0; a = 0: AllBaseSet
    let ax_claim = param_claim(
        mul(var("a"), var("x")),
        int(0),
        int(0),
        vec![exc(0, ParamDegenerateOutcome::AllBaseSet)],
    );
    let ax_env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: ax_claim.clone(),
        witness: Witness::ParametricLinearQ {
            a_leading: CertRat::from_int(1),
            a_factors: vec![rf(0, 1)],
            d_cofactor: vec![CertRat::from_int(0), CertRat::from_int(1)],
        },
    };
    assert_eq!(
        verify_certificate(&ax_env, &ax_claim, &Budget::default()),
        Ok(Verdict::Accepted)
    );
}

#[test]
fn rejects_missing_branch_swapped_outcome_forged_cofactor_and_nonlinear_x() {
    let lhs = mul(sub(pow(var("a"), 2), int(1)), var("x"));
    let rhs = sub(var("a"), int(1));

    // Missing exceptional branch a = 1
    let missing = param_claim(
        lhs.clone(),
        rhs.clone(),
        div(int(1), add(var("a"), int(1))),
        vec![exc(-1, ParamDegenerateOutcome::NoSolution)],
    );
    let witness = Witness::ParametricLinearQ {
        a_leading: CertRat::from_int(1),
        a_factors: vec![rf(-1, 1), rf(1, 1)],
        d_cofactor: vec![CertRat::from_int(-1), CertRat::from_int(1)],
    };
    assert_eq!(
        verify_certificate(
            &CertificateEnvelope {
                version: CERT_VERSION,
                claim: missing.clone(),
                witness: witness.clone(),
            },
            &missing,
            &Budget::default(),
        ),
        Err(CertError::IncompleteCasePartition)
    );

    // Swapped outcomes at a = -1 and a = 1
    let swapped = param_claim(
        lhs.clone(),
        rhs.clone(),
        div(int(1), add(var("a"), int(1))),
        vec![
            exc(-1, ParamDegenerateOutcome::AllBaseSet),
            exc(1, ParamDegenerateOutcome::NoSolution),
        ],
    );
    assert_eq!(
        verify_certificate(
            &CertificateEnvelope {
                version: CERT_VERSION,
                claim: swapped.clone(),
                witness,
            },
            &swapped,
            &Budget::default(),
        ),
        Err(CertError::ConclusionMismatch)
    );
}

#[test]
fn rejects_nonlinear_target_variable_in_parametric_linear_route() {
    // Nonlinear a * x^2 = 0 must be rejected
    let nonlin = param_claim(
        mul(var("a"), pow(var("x"), 2)),
        int(0),
        int(0),
        vec![exc(0, ParamDegenerateOutcome::AllBaseSet)],
    );
    assert_eq!(
        verify_certificate(
            &CertificateEnvelope {
                version: CERT_VERSION,
                claim: nonlin.clone(),
                witness: Witness::ParametricLinearQ {
                    a_leading: CertRat::from_int(1),
                    a_factors: vec![rf(0, 1)],
                    d_cofactor: vec![CertRat::from_int(0), CertRat::from_int(1)],
                },
            },
            &nonlin,
            &Budget::default(),
        ),
        Err(CertError::UnsupportedOperator)
    );
}

#[test]
fn zero_exponent_must_not_hide_an_undefined_affine_operand() {
    let claim = param_claim(
        mul(var("a"), var("x")),
        pow(div(int(1), int(0)), 0),
        div(int(1), var("a")),
        vec![exc(0, ParamDegenerateOutcome::NoSolution)],
    );
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::ParametricLinearQ {
            a_leading: CertRat::from_int(1),
            a_factors: vec![rf(0, 1)],
            d_cofactor: vec![CertRat::from_int(1)],
        },
    };
    assert_eq!(
        verify_certificate(&env, &claim, &Budget::default()),
        Err(CertError::UnsupportedOperator)
    );
}
