//! Conformance tests for Micro-TCB Routes #26-#30:
//! `NonlinearSystemQ`, `PolyAreaSplitQ`, `MatrixRowStepQ`, `FuncExtremaQ`, and `RatLimitQ`.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertError, CertExpr, CertRat, CertificateEnvelope, Claim,
    Completeness, Conclusion, FuncFeatureKind, MvTerm, RatLimitTarget, RowOpSpec, Verdict, Witness,
    verify_certificate_json,
};

fn r(num: i64, den: i64) -> CertRat {
    CertRat::new(num, den)
}

fn term(num: i64, den: i64, exps: &[u32]) -> MvTerm {
    MvTerm {
        coeff: r(num, den),
        exps: exps.to_vec(),
    }
}

fn run_json(
    problem: CertExpr,
    conclusion: Conclusion,
    witness: Witness,
) -> Result<Verdict, CertError> {
    run_with_strength(problem, conclusion, witness, Completeness::Complete)
}

fn run_with_strength(
    problem: CertExpr,
    conclusion: Conclusion,
    witness: Witness,
    completeness: Completeness,
) -> Result<Verdict, CertError> {
    let claim = Claim {
        problem,
        targets: Vec::new(),
        base_set: BaseSet::Reals,
        domain_restrictions: Vec::new(),
        assumptions: Vec::new(),
        conclusion,
        completeness,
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
fn nonlinear_system_circle_and_line_accepts_and_rejects_duplicates_or_bad_tuple() {
    // x^2 + y^2 - 25 = 0, x - y + 1 = 0 -> (-4, -3) and (3, 4)
    let eqs = vec![
        vec![
            term(1, 1, &[2, 0]),
            term(1, 1, &[0, 2]),
            term(-25, 1, &[0, 0]),
        ],
        vec![
            term(1, 1, &[1, 0]),
            term(-1, 1, &[0, 1]),
            term(1, 1, &[0, 0]),
        ],
    ];
    let tuples = vec![vec![r(-4, 1), r(-3, 1)], vec![r(3, 1), r(4, 1)]];
    let problem = CertExpr::NonlinearPolySystem {
        arity: 2,
        equations: eqs,
    };
    assert_eq!(
        run_with_strength(
            problem.clone(),
            Conclusion::NonlinearTuples {
                tuples: tuples.clone(),
            },
            Witness::NonlinearSystemQ { tuples },
            Completeness::SoundOnly,
        ),
        Ok(Verdict::Accepted)
    );
    // Reject duplicate tuples
    let dup = vec![vec![r(3, 1), r(4, 1)], vec![r(3, 1), r(4, 1)]];
    assert_eq!(
        run_with_strength(
            problem.clone(),
            Conclusion::NonlinearTuples {
                tuples: dup.clone(),
            },
            Witness::NonlinearSystemQ { tuples: dup },
            Completeness::SoundOnly,
        ),
        Err(CertError::NonCanonicalWitness)
    );
    // Reject non-solution tuple (3, 5)
    let bad = vec![vec![r(3, 1), r(5, 1)]];
    assert_eq!(
        run_with_strength(
            problem,
            Conclusion::NonlinearTuples {
                tuples: bad.clone(),
            },
            Witness::NonlinearSystemQ { tuples: bad },
            Completeness::SoundOnly,
        ),
        Err(CertError::ConclusionMismatch)
    );
}

#[test]
fn poly_area_split_cubic_around_zero_accepts_and_rejects_signed_cancellation() {
    // integral_{-2}^{2} |x^3 - x| dx:
    // roots at -1, 0, 1; antideriv F(x) = x^4/4 - x^2/2
    // [-2,-1]: neg (9/4), [-1,0]: pos (1/4), [0,1]: neg (1/4), [1,2]: pos (9/4) -> total = 5
    let poly = vec![r(0, 1), r(-1, 1), r(0, 1), r(1, 1)];
    let antideriv = vec![r(0, 1), r(0, 1), r(-1, 2), r(0, 1), r(1, 4)];
    let nodes = vec![r(-2, 1), r(-1, 1), r(0, 1), r(1, 1), r(2, 1)];
    let signs = vec![false, true, false, true];
    let problem = CertExpr::PolyArea {
        poly,
        lower: r(-2, 1),
        upper: r(2, 1),
    };
    assert_eq!(
        run_json(
            problem.clone(),
            Conclusion::PolyAreaValue { area: r(5, 1) },
            Witness::PolyAreaSplitQ {
                antideriv: antideriv.clone(),
                nodes: nodes.clone(),
                signs: signs.clone(),
            },
        ),
        Ok(Verdict::Accepted)
    );
    // Reject wrong sign on [-2, -1]
    let bad_signs = vec![true, true, false, true];
    assert_eq!(
        run_json(
            problem.clone(),
            Conclusion::PolyAreaValue { area: r(5, 1) },
            Witness::PolyAreaSplitQ {
                antideriv: antideriv.clone(),
                nodes: nodes.clone(),
                signs: bad_signs,
            },
        ),
        Err(CertError::ConclusionMismatch)
    );
    // Reject forged signed-integral cancellation (0)
    assert_eq!(
        run_json(
            problem,
            Conclusion::PolyAreaValue { area: r(0, 1) },
            Witness::PolyAreaSplitQ {
                antideriv,
                nodes,
                signs,
            },
        ),
        Err(CertError::ConclusionMismatch)
    );
}

#[test]
fn matrix_row_steps_accept_swap_scale_addmul_and_reject_zero_scale() {
    let before = vec![vec![r(1, 1), r(2, 1)], vec![r(3, 1), r(4, 1)]];
    let after_add = vec![vec![r(1, 1), r(2, 1)], vec![r(0, 1), r(-2, 1)]];
    assert_eq!(
        run_json(
            CertExpr::MatrixRowOp {
                before: before.clone(),
                op_spec: RowOpSpec::AddMul {
                    src: 0,
                    dst: 1,
                    factor: r(-3, 1),
                },
            },
            Conclusion::MatrixRowTransformed {
                after: after_add.clone(),
            },
            Witness::MatrixRowStepQ { after: after_add },
        ),
        Ok(Verdict::Accepted)
    );
    // Reject non-invertible zero scaling
    let zero_row = vec![vec![r(0, 1), r(0, 1)], vec![r(3, 1), r(4, 1)]];
    assert_eq!(
        run_json(
            CertExpr::MatrixRowOp {
                before,
                op_spec: RowOpSpec::Scale {
                    row: 0,
                    factor: r(0, 1),
                },
            },
            Conclusion::MatrixRowTransformed {
                after: zero_row.clone(),
            },
            Witness::MatrixRowStepQ { after: zero_row },
        ),
        Err(CertError::ConclusionMismatch)
    );
}

#[test]
fn func_feature_classifies_cubic_min_max_inflection_and_rejects_swapped_kind() {
    // p(x) = x^3 - 3x: localMax (-1, 2), inflection (0, 0), localMin (1, -2)
    let problem = CertExpr::PolyFunction {
        poly: vec![r(0, 1), r(-3, 1), r(0, 1), r(1, 1)],
    };
    assert_eq!(
        run_json(
            problem.clone(),
            Conclusion::FuncFeaturePoint {
                x0: r(-1, 1),
                y0: r(2, 1),
                feature_kind: FuncFeatureKind::LocalMax,
            },
            Witness::FuncExtremaQ { x0: r(-1, 1) },
        ),
        Ok(Verdict::Accepted)
    );
    assert_eq!(
        run_json(
            problem.clone(),
            Conclusion::FuncFeaturePoint {
                x0: r(0, 1),
                y0: r(0, 1),
                feature_kind: FuncFeatureKind::Inflection,
            },
            Witness::FuncExtremaQ { x0: r(0, 1) },
        ),
        Ok(Verdict::Accepted)
    );
    assert_eq!(
        run_json(
            problem.clone(),
            Conclusion::FuncFeaturePoint {
                x0: r(1, 1),
                y0: r(-2, 1),
                feature_kind: FuncFeatureKind::LocalMin,
            },
            Witness::FuncExtremaQ { x0: r(1, 1) },
        ),
        Ok(Verdict::Accepted)
    );
    // Reject calling localMin a localMax
    assert_eq!(
        run_json(
            problem,
            Conclusion::FuncFeaturePoint {
                x0: r(1, 1),
                y0: r(-2, 1),
                feature_kind: FuncFeatureKind::LocalMax,
            },
            Witness::FuncExtremaQ { x0: r(1, 1) },
        ),
        Err(CertError::ConclusionMismatch)
    );
}

#[test]
fn rat_limit_finite_hole_and_infinity_ratio_accept_and_reject_forgeries() {
    // lim_{x -> 2} (x^2 - 4)/(x - 2) = 4, factor (x - 2)^1, n1 = x + 2, d1 = 1
    assert_eq!(
        run_json(
            CertExpr::RationalLimit {
                num: vec![r(-4, 1), r(0, 1), r(1, 1)],
                den: vec![r(-2, 1), r(1, 1)],
                target: RatLimitTarget::Finite { x0: r(2, 1) },
            },
            Conclusion::RatLimitValue { value: r(4, 1) },
            Witness::RatLimitQ {
                multiplicity: 1,
                reduced_num: vec![r(2, 1), r(1, 1)],
                reduced_den: vec![r(1, 1)],
            },
        ),
        Ok(Verdict::Accepted)
    );
    // lim_{x -> inf} (3x^2 + 5)/(2x^2 - x + 1) = 3/2
    assert_eq!(
        run_json(
            CertExpr::RationalLimit {
                num: vec![r(5, 1), r(0, 1), r(3, 1)],
                den: vec![r(1, 1), r(-1, 1), r(2, 1)],
                target: RatLimitTarget::Infinity,
            },
            Conclusion::RatLimitValue { value: r(3, 2) },
            Witness::RatLimitQ {
                multiplicity: 0,
                reduced_num: Vec::new(),
                reduced_den: Vec::new(),
            },
        ),
        Ok(Verdict::Accepted)
    );
    // Reject forged infinity limit when deg(num) > deg(den)
    assert_eq!(
        run_json(
            CertExpr::RationalLimit {
                num: vec![r(0, 1), r(0, 1), r(1, 1)],
                den: vec![r(1, 1), r(1, 1)],
                target: RatLimitTarget::Infinity,
            },
            Conclusion::RatLimitValue { value: r(1, 1) },
            Witness::RatLimitQ {
                multiplicity: 0,
                reduced_num: Vec::new(),
                reduced_den: Vec::new(),
            },
        ),
        Err(CertError::ConclusionMismatch)
    );
}

#[test]
fn tuple_membership_does_not_certify_an_exhaustive_set() {
    for tuples in [vec![], vec![vec![r(1, 1)]]] {
        assert_eq!(
            run_json(
                CertExpr::NonlinearPolySystem {
                    arity: 1,
                    equations: vec![vec![term(1, 1, &[2]), term(-1, 1, &[0])]]
                },
                Conclusion::NonlinearTuples {
                    tuples: tuples.clone()
                },
                Witness::NonlinearSystemQ { tuples },
            ),
            Err(CertError::CompletenessUnproved)
        );
    }
}

#[test]
fn area_requires_constant_sign_even_when_samples_and_integral_agree() {
    use math_cert_legacy::analysis_q::check_poly_area_split_q;
    let check = |p: &[CertRat], f: &[CertRat], a, b, value| {
        let nodes = [r(a, 1), r(b, 1)];
        check_poly_area_split_q(
            p,
            &nodes[0],
            &nodes[1],
            f,
            &nodes,
            &[true],
            &value,
            &Budget::default(),
        )
    };
    // Two roots at 1/2 and 3/2, but p(0), p(2), p(4) are all positive.
    assert_eq!(
        check(
            &[r(3, 4), r(-2, 1), r(1, 1)],
            &[r(0, 1), r(3, 4), r(-1, 1), r(1, 3)],
            0,
            4,
            r(25, 3)
        ),
        Err(CertError::ConclusionMismatch)
    );
    assert_eq!(
        check(
            &[r(0, 1), r(1, 1)],
            &[r(0, 1), r(0, 1), r(1, 2)],
            -1,
            1,
            r(0, 1)
        ),
        Err(CertError::ConclusionMismatch)
    );
    // Touching zero without changing sign must remain valid.
    assert_eq!(
        check(
            &[r(0, 1), r(0, 1), r(1, 1)],
            &[r(0, 1), r(0, 1), r(0, 1), r(1, 3)],
            -1,
            2,
            r(3, 1)
        ),
        Ok(())
    );
}

#[test]
fn area_respects_root_multiplicities_and_partition_budgets() {
    // x^2(x-1)^3. The lower endpoint is repeated and the interior root is odd.
    let p = [r(0, 1), r(0, 1), r(-1, 1), r(3, 1), r(-3, 1), r(1, 1)];
    let f = [
        r(0, 1),
        r(0, 1),
        r(0, 1),
        r(-1, 3),
        r(3, 4),
        r(-3, 5),
        r(1, 6),
    ];
    let nodes = [r(0, 1), r(1, 1), r(2, 1)];
    let check = |pts: &[CertRat], signs: &[bool], area, budget: &Budget| {
        math_cert_legacy::analysis_q::check_poly_area_split_q(
            &p, &nodes[0], &nodes[2], &f, pts, signs, &area, budget,
        )
    };
    assert_eq!(
        check(
            &[nodes[0].clone(), nodes[2].clone()],
            &[true],
            r(4, 5),
            &Budget::default()
        ),
        Err(CertError::ConclusionMismatch)
    );
    assert_eq!(
        check(&nodes, &[false, true], r(5, 6), &Budget::default()),
        Ok(())
    );
    assert_eq!(
        check(
            &nodes,
            &[false, true],
            r(5, 6),
            &Budget {
                max_nodes: 2,
                ..Budget::default()
            }
        ),
        Err(CertError::BudgetExceeded("nodes"))
    );
}
