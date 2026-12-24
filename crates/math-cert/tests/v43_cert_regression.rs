//! Standalone Micro-TCB certificate replay tests for v4.3.0 algebra proof routes:
//! 3x3 nonlinear systems (`NonlinearSystemQ`), forward squaring (`ImplicationStepQ`),
//! domain/extraneous root filtering (`DomainFilterQ`), and parametric case partition checks.

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert::{
    BaseSet, BranchSpec, Budget, CERT_VERSION, CertBound, CertError, CertExpr, CertInterval,
    CertRat, CertRelOp, CertificateEnvelope, Claim, Completeness, Conclusion, ImplicationOpSpec,
    MvTerm, RootFactor, Verdict, Witness, check_bezout_gcd_q, check_domain_filter_q,
    check_implication_step_q, check_mod_inverse_q, check_nonlinear_system_q, check_poly_ineq_q,
    check_trig_cos_ge_q, verify_certificate,
};

fn r(n: i64) -> CertRat {
    CertRat::from_int(n)
}

fn term(c: i64, exps: Vec<u32>) -> MvTerm {
    MvTerm { coeff: r(c), exps }
}

#[test]
fn cert_3x3_pairwise_product_accepts_and_rejects_tampering() {
    let budget = Budget::default();
    // x*y - 6 = 0, y*z - 12 = 0, z*x - 8 = 0
    let eqs = vec![
        vec![term(1, vec![1, 1, 0]), term(-6, vec![0, 0, 0])],
        vec![term(1, vec![0, 1, 1]), term(-12, vec![0, 0, 0])],
        vec![term(1, vec![1, 0, 1]), term(-8, vec![0, 0, 0])],
    ];
    let tuples = vec![vec![r(-2), r(-3), r(-4)], vec![r(2), r(3), r(4)]];
    assert!(check_nonlinear_system_q(3, &eqs, &tuples, &budget).is_ok());

    let claim = Claim {
        problem: CertExpr::NonlinearPolySystem {
            arity: 3,
            equations: eqs.clone(),
        },
        targets: vec![],
        base_set: BaseSet::Reals,
        assumptions: vec![],
        domain_restrictions: vec![],
        completeness: Completeness::SoundOnly,
        conclusion: Conclusion::NonlinearTuples {
            tuples: tuples.clone(),
        },
    };
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::NonlinearSystemQ {
            tuples: tuples.clone(),
        },
    };
    assert_eq!(
        verify_certificate(&env, &claim, &budget),
        Ok(Verdict::Accepted)
    );

    // Negative: substitution-only witness must never discharge Completeness::Complete.
    let mut complete_claim = claim;
    complete_claim.completeness = Completeness::Complete;
    let complete_env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: complete_claim.clone(),
        witness: Witness::NonlinearSystemQ { tuples },
    };
    assert_eq!(
        verify_certificate(&complete_env, &complete_claim, &budget),
        Err(CertError::CompletenessUnproved)
    );

    // Negative: wrong tuple rejected
    let wrong = vec![vec![r(2), r(3), r(5)]];
    assert_eq!(
        check_nonlinear_system_q(3, &eqs, &wrong, &budget),
        Err(CertError::ConclusionMismatch)
    );
    // Negative: duplicate tuple rejected
    let dup = vec![vec![r(2), r(3), r(4)], vec![r(2), r(3), r(4)]];
    assert_eq!(
        check_nonlinear_system_q(3, &eqs, &dup, &budget),
        Err(CertError::NonCanonicalWitness)
    );
    // Negative: arity mismatch rejected
    let bad_arity = vec![vec![r(2), r(3)]];
    assert_eq!(
        check_nonlinear_system_q(3, &eqs, &bad_arity, &budget),
        Err(CertError::ProblemConclusionMismatch)
    );
}

#[test]
fn cert_3x3_vieta_symmetric_system_six_permutations() {
    let budget = Budget::default();
    // x + y + z - 6 = 0, xy + yz + zx - 11 = 0, xyz - 6 = 0
    let eqs = vec![
        vec![
            term(1, vec![1, 0, 0]),
            term(1, vec![0, 1, 0]),
            term(1, vec![0, 0, 1]),
            term(-6, vec![0, 0, 0]),
        ],
        vec![
            term(1, vec![1, 1, 0]),
            term(1, vec![0, 1, 1]),
            term(1, vec![1, 0, 1]),
            term(-11, vec![0, 0, 0]),
        ],
        vec![term(1, vec![1, 1, 1]), term(-6, vec![0, 0, 0])],
    ];
    let perms = vec![
        vec![r(1), r(2), r(3)],
        vec![r(1), r(3), r(2)],
        vec![r(2), r(1), r(3)],
        vec![r(2), r(3), r(1)],
        vec![r(3), r(1), r(2)],
        vec![r(3), r(2), r(1)],
    ];
    assert!(check_nonlinear_system_q(3, &eqs, &perms, &budget).is_ok());

    // Negative: one corrupted coordinate in the 6th permutation must fail.
    let mut bad = perms;
    bad[5][2] = r(4);
    assert_eq!(
        check_nonlinear_system_q(3, &eqs, &bad, &budget),
        Err(CertError::ConclusionMismatch)
    );
}

#[test]
fn cert_nested_radical_squaring_and_extraneous_filter() {
    let budget = Budget::default();
    // Squaring implication: (4 - x) = (x + 2) => (4 - x)^2 = (x + 2)^2
    let lhs = [r(4), r(-1)];
    let rhs = [r(2), r(1)];
    let lhs_sq = [r(16), r(-8), r(1)];
    let rhs_sq = [r(4), r(4), r(1)];
    assert!(
        check_implication_step_q(
            &ImplicationOpSpec::SquareBothSides,
            &lhs,
            &rhs,
            &lhs_sq,
            &rhs_sq,
            &budget,
        )
        .is_ok()
    );
    // Negative: tampered squared polynomial rejected
    let bad_sq = [r(16), r(-7), r(1)];
    assert_eq!(
        check_implication_step_q(
            &ImplicationOpSpec::SquareBothSides,
            &lhs,
            &rhs,
            &bad_sq,
            &rhs_sq,
            &budget,
        ),
        Err(CertError::ConclusionMismatch)
    );

    // Domain filter: candidates {2, 7} with exclusion guard (x - 7 != 0) keeps {2}, discards {7}.
    let guard = vec![vec![r(-7), r(1)]];
    assert!(check_domain_filter_q(&guard, &[r(2), r(7)], &[r(2)], &[r(7)], &budget).is_ok());
    // Negative: keeping forbidden root 7 rejected
    assert_eq!(
        check_domain_filter_q(&guard, &[r(2), r(7)], &[r(2), r(7)], &[], &budget),
        Err(CertError::ConclusionMismatch)
    );
    // Negative: wrongly discarding valid root 2 rejected
    assert_eq!(
        check_domain_filter_q(&guard, &[r(2), r(7)], &[], &[r(2), r(7)], &budget),
        Err(CertError::ConclusionMismatch)
    );
}

#[test]
fn cert_case_partition_rejects_missing_degenerate_branch() {
    let budget = Budget::default();
    let claim = Claim {
        problem: CertExpr::Var {
            name: "a".to_owned(),
        },
        targets: vec!["x".to_owned()],
        base_set: BaseSet::Reals,
        assumptions: vec![],
        domain_restrictions: vec![],
        completeness: Completeness::Complete,
        conclusion: Conclusion::CaseSplit {
            branches: vec![BranchSpec {
                param: "a".to_owned(),
                equals_zero: false,
            }],
        },
    };
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::CasePartition {
            covered_params: vec!["a".to_owned()],
        },
    };
    assert_eq!(
        verify_certificate(&env, &claim, &budget),
        Err(CertError::IncompleteCasePartition)
    );
}

fn bound(val: i64, closed: bool) -> CertBound {
    CertBound {
        value: Some(r(val)),
        closed,
    }
}

fn factor(root: i64) -> RootFactor {
    RootFactor {
        root: r(root),
        multiplicity: 1,
    }
}

#[test]
fn cert_inequality_sign_chart_accepts_and_rejects_openness() {
    let budget = Budget::default();
    let var = || {
        Box::new(CertExpr::Var {
            name: "x".to_owned(),
        })
    };
    let sub = |k| {
        Box::new(CertExpr::Sub {
            left: var(),
            right: Box::new(CertExpr::Rat { value: r(k) }),
        })
    };
    let lhs = CertExpr::Mul {
        left: sub(1),
        right: sub(3),
    };
    let rhs = CertExpr::Rat { value: r(0) };
    let factors = vec![factor(1), factor(3)];
    let closed_1_3 = vec![CertInterval {
        lower: bound(1, true),
        upper: bound(3, true),
    }];
    assert!(
        check_poly_ineq_q(
            CertRelOp::Le,
            &lhs,
            &rhs,
            "x",
            &closed_1_3,
            &r(1),
            &factors,
            &budget
        )
        .is_ok()
    );
    let open_1_3 = vec![CertInterval {
        lower: bound(1, false),
        upper: bound(3, true),
    }];
    assert_eq!(
        check_poly_ineq_q(
            CertRelOp::Le,
            &lhs,
            &rhs,
            "x",
            &open_1_3,
            &r(1),
            &factors,
            &budget
        ),
        Err(CertError::ConclusionMismatch)
    );
}

#[test]
fn cert_trig_unit_circle_and_number_theory_accept_and_reject_tampering() {
    let budget = Budget::default();
    // Unit-circle trig inequality witness: cos(x) >= 3/5 witnessed by (3/5, 4/5) on circle
    let three_fifths = CertRat::new(3, 5);
    let four_fifths = CertRat::new(4, 5);
    assert!(
        check_trig_cos_ge_q(
            &three_fifths,
            false,
            Some((&three_fifths, &four_fifths)),
            &budget
        )
        .is_ok()
    );
    // Negative: off-circle witness (3/5, 3/5) rejected
    assert_eq!(
        check_trig_cos_ge_q(
            &three_fifths,
            false,
            Some((&three_fifths, &three_fifths)),
            &budget
        ),
        Err(CertError::ConclusionMismatch)
    );
    // Elementary number theory: Bézout GCD + modular inverse
    assert!(check_bezout_gcd_q(48, 18, 6, -1, 3).is_ok());
    assert_eq!(
        check_bezout_gcd_q(48, 18, 6, 1, 3),
        Err(CertError::ConclusionMismatch)
    );
    assert!(check_mod_inverse_q(3, 13, 9).is_ok());
    assert_eq!(
        check_mod_inverse_q(3, 13, 8),
        Err(CertError::ConclusionMismatch)
    );
}
