//! Conformance tests for Micro-TCB Routes #21-#25:
//! `GradPartialQ`, `ImplicitDerivQ`, `TrigCircleQ`, `OdeSystemQ`, and `FiniteSumQ`.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertError, CertExpr, CertRat, CertificateEnvelope, Claim,
    Completeness, Conclusion, MvTerm, TrigCircleOp, Verdict, Witness, verify_certificate_json,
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
    let claim = Claim {
        problem,
        targets: Vec::new(),
        base_set: BaseSet::Reals,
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
fn gradient_3d_poly_accepts_and_rejects_corrupted_partial() {
    // P(x, y, z) = 3*x^2*y + 5*y*z^3 - 7
    let p_terms = vec![
        term(3, 1, &[2, 1, 0]),
        term(5, 1, &[0, 1, 3]),
        term(-7, 1, &[0, 0, 0]),
    ];
    let partials = vec![
        vec![term(6, 1, &[1, 1, 0])],
        vec![term(3, 1, &[2, 0, 0]), term(5, 1, &[0, 0, 3])],
        vec![term(15, 1, &[0, 1, 2])],
    ];
    let problem = CertExpr::MultivarPoly {
        arity: 3,
        terms: p_terms,
    };
    assert_eq!(
        run_json(
            problem.clone(),
            Conclusion::GradientPolys {
                partials: partials.clone(),
            },
            Witness::GradPartialQ {
                partials: partials.clone(),
            },
        ),
        Ok(Verdict::Accepted)
    );
    let mut bad = partials;
    bad[2][0].coeff = r(14, 1);
    assert_eq!(
        run_json(
            problem,
            Conclusion::GradientPolys {
                partials: bad.clone(),
            },
            Witness::GradPartialQ { partials: bad },
        ),
        Err(CertError::ConclusionMismatch)
    );
}

#[test]
fn implicit_deriv_circle_accepts_and_rejects_off_curve_and_vertical_tangent() {
    // F(x, y) = x^2 + y^2 - 25 = 0 at (3, 4) -> dy/dx = -3/4
    let circle = vec![
        term(1, 1, &[2, 0]),
        term(1, 1, &[0, 2]),
        term(-25, 1, &[0, 0]),
    ];
    assert_eq!(
        run_json(
            CertExpr::ImplicitCurve {
                terms: circle.clone(),
                x0: r(3, 1),
                y0: r(4, 1),
            },
            Conclusion::ImplicitSlope { slope: r(-3, 4) },
            Witness::ImplicitDerivQ { slope: r(-3, 4) },
        ),
        Ok(Verdict::Accepted)
    );
    // Reject wrong slope
    assert_eq!(
        run_json(
            CertExpr::ImplicitCurve {
                terms: circle.clone(),
                x0: r(3, 1),
                y0: r(4, 1),
            },
            Conclusion::ImplicitSlope { slope: r(3, 4) },
            Witness::ImplicitDerivQ { slope: r(3, 4) },
        ),
        Err(CertError::ConclusionMismatch)
    );
    // Reject point not on curve: (3, 5)
    assert_eq!(
        run_json(
            CertExpr::ImplicitCurve {
                terms: circle.clone(),
                x0: r(3, 1),
                y0: r(5, 1),
            },
            Conclusion::ImplicitSlope { slope: r(-3, 5) },
            Witness::ImplicitDerivQ { slope: r(-3, 5) },
        ),
        Err(CertError::ConclusionMismatch)
    );
    // Reject vertical tangent where F_y(5, 0) = 0
    assert_eq!(
        run_json(
            CertExpr::ImplicitCurve {
                terms: circle,
                x0: r(5, 1),
                y0: r(0, 1),
            },
            Conclusion::ImplicitSlope { slope: r(0, 1) },
            Witness::ImplicitDerivQ { slope: r(0, 1) },
        ),
        Err(CertError::ConclusionMismatch)
    );
}

#[test]
fn trig_circle_double_angle_and_addition_accept_and_reject_off_circle() {
    // (3/5, 4/5) -> double angle (-7/25, 24/25)
    assert_eq!(
        run_json(
            CertExpr::TrigCircle {
                op_kind: TrigCircleOp::DoubleAngle,
                first: (r(3, 5), r(4, 5)),
                second: None,
            },
            Conclusion::TrigCirclePair {
                cos_val: r(-7, 25),
                sin_val: r(24, 25),
            },
            Witness::TrigCircleQ {
                cos_val: r(-7, 25),
                sin_val: r(24, 25),
            },
        ),
        Ok(Verdict::Accepted)
    );
    // (3/5, 4/5) + (5/13, 12/13) -> (-33/65, 56/65)
    assert_eq!(
        run_json(
            CertExpr::TrigCircle {
                op_kind: TrigCircleOp::AngleAdd,
                first: (r(3, 5), r(4, 5)),
                second: Some((r(5, 13), r(12, 13))),
            },
            Conclusion::TrigCirclePair {
                cos_val: r(-33, 65),
                sin_val: r(56, 65),
            },
            Witness::TrigCircleQ {
                cos_val: r(-33, 65),
                sin_val: r(56, 65),
            },
        ),
        Ok(Verdict::Accepted)
    );
    // Reject off-unit-circle input (3/5, 3/5)
    assert_eq!(
        run_json(
            CertExpr::TrigCircle {
                op_kind: TrigCircleOp::DoubleAngle,
                first: (r(3, 5), r(3, 5)),
                second: None,
            },
            Conclusion::TrigCirclePair {
                cos_val: r(0, 1),
                sin_val: r(18, 25),
            },
            Witness::TrigCircleQ {
                cos_val: r(0, 1),
                sin_val: r(18, 25),
            },
        ),
        Err(CertError::ConclusionMismatch)
    );
}

#[test]
fn ode_system_2x2_poly_accepts_and_rejects_corrupted_component() {
    // x1(t) = t^2, x2(t) = t + 1; A = [[1, 2], [0, -1]]
    // x1' = 2t, A_0*x = t^2 + 2t + 2 -> f1 = -2 - t^2
    // x2' = 1,  A_1*x = -t - 1      -> f2 = 2 + t
    let matrix = vec![vec![r(1, 1), r(2, 1)], vec![r(0, 1), r(-1, 1)]];
    let forcing = vec![vec![r(-2, 1), r(0, 1), r(-1, 1)], vec![r(2, 1), r(1, 1)]];
    let solution = vec![vec![r(0, 1), r(0, 1), r(1, 1)], vec![r(1, 1), r(1, 1)]];
    let problem = CertExpr::OdeSystemConst { matrix, forcing };
    assert_eq!(
        run_json(
            problem.clone(),
            Conclusion::OdeSystemPolySolution {
                solution_polys: solution.clone(),
            },
            Witness::OdeSystemQ {
                solution_polys: solution.clone(),
            },
        ),
        Ok(Verdict::Accepted)
    );
    let mut bad = solution;
    bad[1][0] = r(2, 1);
    assert_eq!(
        run_json(
            problem,
            Conclusion::OdeSystemPolySolution {
                solution_polys: bad.clone(),
            },
            Witness::OdeSystemQ {
                solution_polys: bad,
            },
        ),
        Err(CertError::ConclusionMismatch)
    );
}

#[test]
fn finite_sum_faulhaber_squares_accepts_huge_range_and_rejects_bad_total() {
    // sum_{k = 0}^{9999} k^2 = (9999 * 10000 * 19999) / 6 = 333_283_335_000
    // Telescoping primitive G(k) = (2k^3 - 3k^2 + k)/6 = 1/6 k - 1/2 k^2 + 1/3 k^3
    // Verify G(k+1) - G(k) = k^2 identically!
    let term_poly = vec![r(0, 1), r(0, 1), r(1, 1)];
    let g_poly = vec![r(0, 1), r(1, 6), r(-1, 2), r(1, 3)];
    let expected_sum = r(333_283_335_000, 1);
    assert_eq!(
        run_json(
            CertExpr::FinitePolySum {
                term_poly: term_poly.clone(),
                start: 0,
                count: 10_000,
            },
            Conclusion::FiniteSumValue {
                total: expected_sum,
            },
            Witness::FiniteSumQ {
                telescoping_poly: g_poly.clone(),
            },
        ),
        Ok(Verdict::Accepted)
    );
    // Reject wrong total
    assert_eq!(
        run_json(
            CertExpr::FinitePolySum {
                term_poly: term_poly.clone(),
                start: 0,
                count: 10_000,
            },
            Conclusion::FiniteSumValue {
                total: r(333_283_335_001, 1),
            },
            Witness::FiniteSumQ {
                telescoping_poly: g_poly,
            },
        ),
        Err(CertError::ConclusionMismatch)
    );
    // Reject wrong telescoping primitive (G(k+1) - G(k) != k^2)
    assert_eq!(
        run_json(
            CertExpr::FinitePolySum {
                term_poly,
                start: 0,
                count: 10,
            },
            Conclusion::FiniteSumValue { total: r(285, 1) },
            Witness::FiniteSumQ {
                telescoping_poly: vec![r(0, 1), r(0, 1), r(1, 2)],
            },
        ),
        Err(CertError::ConclusionMismatch)
    );
}
