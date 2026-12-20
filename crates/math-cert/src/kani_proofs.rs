//! Bounded model-checking harnesses (Kani) for `math-cert` Micro-TCB invariants (`v5.3.0`).

use crate::check::verify_certificate;
use crate::json_guard::reject_duplicate_json_keys;
use crate::rat::CertRat;
use crate::rat_interval::ClosedRatInterval;
use crate::schema::{
    BaseSet, CertExpr, CertRelOp, CertificateEnvelope, Claim, Completeness, Conclusion,
    EqStepOpSpec, ImplicationOpSpec, IneqStepOpSpec, Witness,
};
use crate::{Budget, CERT_VERSION, CertError};

#[kani::proof]
#[kani::unwind(16)]
fn json_duplicate_key_scanner_is_panic_free_on_bounded_bytes() {
    let bytes: [u8; 8] = kani::any();
    if let Ok(text) = core::str::from_utf8(&bytes) {
        let _ = reject_duplicate_json_keys(text);
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn eq_step_zero_scale_always_fails_closed() {
    let c0: i8 = kani::any();
    let c1: i8 = kani::any();
    kani::assume((-3..=3).contains(&c0) && (-3..=3).contains(&c1));
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: Claim {
            problem: CertExpr::PolyEqStep {
                lhs: vec![
                    CertRat::from_int(i64::from(c0)),
                    CertRat::from_int(i64::from(c1)),
                ],
                rhs: Vec::new(),
            },
            targets: Vec::new(),
            base_set: BaseSet::Reals,
            domain_restrictions: Vec::new(),
            assumptions: Vec::new(),
            conclusion: Conclusion::EqStepResult {
                lhs_after: Vec::new(),
                rhs_after: Vec::new(),
            },
            completeness: Completeness::Complete,
        },
        witness: Witness::EqStepQ {
            op_spec: EqStepOpSpec::ScaleConst {
                factor: CertRat::from_int(0),
            },
        },
    };
    assert!(verify_certificate(&env, &env.claim, &Budget::default()).is_err());
}

#[kani::proof]
#[kani::unwind(4)]
fn implication_step_never_discharges_complete_claim() {
    let a: i8 = kani::any();
    kani::assume((-3..=3).contains(&a));
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: Claim {
            problem: CertExpr::PolyEqStep {
                lhs: vec![CertRat::from_int(i64::from(a))],
                rhs: vec![CertRat::from_int(i64::from(a))],
            },
            targets: Vec::new(),
            base_set: BaseSet::Reals,
            domain_restrictions: Vec::new(),
            assumptions: Vec::new(),
            conclusion: Conclusion::ImplicationResult {
                lhs_after: vec![CertRat::from_int(i64::from(a) * i64::from(a))],
                rhs_after: vec![CertRat::from_int(i64::from(a) * i64::from(a))],
            },
            completeness: Completeness::Complete,
        },
        witness: Witness::ImplicationStepQ {
            op_spec: ImplicationOpSpec::SquareBothSides,
        },
    };
    assert_eq!(
        verify_certificate(&env, &env.claim, &Budget::default()),
        Err(CertError::CompletenessUnproved)
    );
}

#[kani::proof]
#[kani::unwind(4)]
fn rat_interval_add_sub_mul_enclosure_soundness() {
    let a_lo: i8 = kani::any();
    let a_hi: i8 = kani::any();
    let b_lo: i8 = kani::any();
    let b_hi: i8 = kani::any();
    let x: i8 = kani::any();
    let y: i8 = kani::any();
    kani::assume(
        (-3..=3).contains(&a_lo)
            && (a_lo..=3).contains(&a_hi)
            && (-3..=3).contains(&b_lo)
            && (b_lo..=3).contains(&b_hi)
            && (a_lo..=a_hi).contains(&x)
            && (b_lo..=b_hi).contains(&y),
    );
    let budget = Budget::default();
    let (Ok(a_lo_q), Ok(a_hi_q), Ok(b_lo_q), Ok(b_hi_q), Ok(ex), Ok(ey)) = (
        CertRat::from_int(i64::from(a_lo)).to_exact(64),
        CertRat::from_int(i64::from(a_hi)).to_exact(64),
        CertRat::from_int(i64::from(b_lo)).to_exact(64),
        CertRat::from_int(i64::from(b_hi)).to_exact(64),
        CertRat::from_int(i64::from(x)).to_exact(64),
        CertRat::from_int(i64::from(y)).to_exact(64),
    ) else {
        return;
    };
    let (Ok(i), Ok(j)) = (
        ClosedRatInterval::new(a_lo_q, a_hi_q),
        ClosedRatInterval::new(b_lo_q, b_hi_q),
    ) else {
        return;
    };
    if let (Ok(sum), Ok(x_add_y)) = (i.checked_add(&j, &budget), ex.checked_add(&ey, 64)) {
        assert!(sum.contains(&x_add_y));
    }
    if let (Ok(diff), Ok(x_sub_y)) = (i.checked_sub(&j, &budget), ex.checked_sub(&ey, 64)) {
        assert!(diff.contains(&x_sub_y));
    }
    if let (Ok(prod), Ok(x_mul_y)) = (i.checked_mul(&j, &budget), ex.checked_mul(&ey, 64)) {
        assert!(prod.contains(&x_mul_y));
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn subst_check_never_discharges_complete_claim() {
    let r: i8 = kani::any();
    kani::assume((-3..=3).contains(&r));
    let root = CertRat::from_int(i64::from(r));
    let neg_root = CertRat::from_int(-i64::from(r));
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: Claim {
            problem: CertExpr::PolyEqStep {
                lhs: vec![neg_root, CertRat::from_int(1)],
                rhs: Vec::new(),
            },
            targets: Vec::new(),
            base_set: BaseSet::Reals,
            domain_restrictions: Vec::new(),
            assumptions: Vec::new(),
            conclusion: Conclusion::SubstRootsVerified {
                roots: vec![root.clone()],
            },
            completeness: Completeness::Complete,
        },
        witness: Witness::SubstCheckQ { roots: vec![root] },
    };
    assert_eq!(
        verify_certificate(&env, &env.claim, &Budget::default()),
        Err(CertError::CompletenessUnproved)
    );
}

#[kani::proof]
#[kani::unwind(4)]
fn ineq_step_unflipped_negative_scale_fails_closed() {
    let k: i8 = kani::any();
    kani::assume((-3..=-1).contains(&k));
    let factor = CertRat::from_int(i64::from(k));
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: Claim {
            problem: CertExpr::PolyIneqStep {
                rel: CertRelOp::Lt,
                lhs: vec![CertRat::from_int(0), CertRat::from_int(1)],
                rhs: vec![CertRat::from_int(2)],
            },
            targets: Vec::new(),
            base_set: BaseSet::Reals,
            domain_restrictions: Vec::new(),
            assumptions: Vec::new(),
            conclusion: Conclusion::IneqStepResult {
                rel_after: CertRelOp::Lt,
                lhs_after: vec![CertRat::from_int(0), factor.clone()],
                rhs_after: vec![CertRat::from_int(2 * i64::from(k))],
            },
            completeness: Completeness::Complete,
        },
        witness: Witness::IneqStepQ {
            op_spec: IneqStepOpSpec::ScaleConst { factor },
        },
    };
    assert!(verify_certificate(&env, &env.claim, &Budget::default()).is_err());
}

#[kani::proof]
#[kani::unwind(4)]
fn unknown_version_always_fails_closed() {
    let ver: u32 = kani::any();
    kani::assume(ver != CERT_VERSION);
    let env = CertificateEnvelope {
        version: ver,
        claim: Claim {
            problem: CertExpr::Rat {
                value: CertRat::from_int(0),
            },
            targets: Vec::new(),
            base_set: BaseSet::Rationals,
            domain_restrictions: Vec::new(),
            assumptions: Vec::new(),
            conclusion: Conclusion::Identity {
                lhs: CertExpr::Rat {
                    value: CertRat::from_int(0),
                },
                rhs: CertExpr::Rat {
                    value: CertRat::from_int(0),
                },
            },
            completeness: Completeness::Complete,
        },
        witness: Witness::PolyIdentityQ { coeffs: Vec::new() },
    };
    assert_eq!(
        verify_certificate(&env, &env.claim, &Budget::default()),
        Err(CertError::UnsupportedVersion(ver))
    );
}
