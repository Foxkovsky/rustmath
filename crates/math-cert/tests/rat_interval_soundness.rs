//! Exhaustive bounded soundness tests for certified exact rational interval arithmetic (`v5.3.0`).

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert::{Budget, CertError, CertRat, ClosedRatInterval, ExactRat};

fn half_int(k: i64) -> ExactRat {
    let cert = if k % 2 == 0 {
        CertRat::from_int(k / 2)
    } else {
        CertRat::new(k, 2)
    };
    cert.to_exact(64).unwrap()
}

#[test]
fn exhaustive_half_integer_enclosure_for_add_sub_mul_div_and_pow() {
    let budget = Budget::default();
    let grid: Vec<ExactRat> = (-4..=4).map(half_int).collect();
    for (i0, lo1) in grid.iter().enumerate() {
        for (i1, hi1) in grid.iter().enumerate().skip(i0) {
            let iv1 = ClosedRatInterval::new(lo1.clone(), hi1.clone()).unwrap();
            for x in &grid[i0..=i1] {
                assert!(iv1.contains(x));
                if iv1.is_disjoint_from_zero() {
                    assert!(!x.is_zero(), "disjoint-from-zero interval contained 0");
                }
                for exp in 0..=4_u32 {
                    let p_iv = iv1.checked_pow(exp, &budget).unwrap();
                    let mut x_pow = ExactRat::one();
                    for _ in 0..exp {
                        x_pow = x_pow.checked_mul(x, 64).unwrap();
                    }
                    assert!(p_iv.contains(&x_pow));
                }
            }
            for (j0, lo2) in grid.iter().enumerate() {
                for (j1, hi2) in grid.iter().enumerate().skip(j0) {
                    let iv2 = ClosedRatInterval::new(lo2.clone(), hi2.clone()).unwrap();
                    let sum = iv1.checked_add(&iv2, &budget).unwrap();
                    let diff = iv1.checked_sub(&iv2, &budget).unwrap();
                    let prod = iv1.checked_mul(&iv2, &budget).unwrap();
                    let quot = iv1.checked_div(&iv2, &budget);
                    assert_eq!(quot.is_ok(), iv2.is_disjoint_from_zero());
                    for x in &grid[i0..=i1] {
                        for y in &grid[j0..=j1] {
                            assert!(sum.contains(&x.checked_add(y, 64).unwrap()));
                            assert!(diff.contains(&x.checked_sub(y, 64).unwrap()));
                            assert!(prod.contains(&x.checked_mul(y, 64).unwrap()));
                            if let Ok(ref q_iv) = quot {
                                assert!(q_iv.contains(&x.checked_div(y, 64).unwrap()));
                            }
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn horner_poly_enclosure_certifies_root_free_intervals_and_rejects_bad_inputs() {
    let budget = Budget::default();
    // p(x) = x^2 + 1 has strictly positive enclosure on [1/2, 2] and [-2, -1/2]
    let poly = vec![half_int(2), half_int(0), half_int(2)];
    let pos_iv = ClosedRatInterval::new(half_int(1), half_int(4)).unwrap();
    let out = ClosedRatInterval::eval_poly_horner(&poly, &pos_iv, &budget).unwrap();
    assert!(out.is_disjoint_from_zero());
    for k in 1..=4 {
        let x = half_int(k);
        let px = x
            .checked_mul(&x, 64)
            .unwrap()
            .checked_add(&ExactRat::one(), 64)
            .unwrap();
        assert!(out.contains(&px));
    }
    // Inverted bounds must fail closed
    assert_eq!(
        ClosedRatInterval::new(half_int(4), half_int(1)),
        Err(CertError::MalformedEnvelope("inverted_interval_bounds"))
    );
    // Tight exponent budget must fail closed
    let tiny = Budget {
        max_exponent: 2,
        ..Budget::default()
    };
    assert_eq!(
        pos_iv.checked_pow(3, &tiny),
        Err(CertError::BudgetExceeded("interval_exponent"))
    );
}

#[test]
fn root_isolation_boxes_certify_irrational_roots_and_reject_nonmonotone_or_overlapping() {
    let budget = Budget::default();
    let q = |n: i64, d: i64| CertRat::new(n, d).to_exact(64).unwrap();
    // P(x) = x^2 - 2 has two irrational roots isolated in [-3/2, -1] and [1, 3/2]
    let p_sqrt2 = vec![q(-2, 1), q(0, 1), q(1, 1)];
    let left_box = ClosedRatInterval::new(q(-3, 2), q(-1, 1)).unwrap();
    let right_box = ClosedRatInterval::new(q(1, 1), q(3, 2)).unwrap();
    ClosedRatInterval::check_root_isolation_list(
        &p_sqrt2,
        &[left_box.clone(), right_box.clone()],
        &budget,
    )
    .unwrap();
    // P(x) = x^3 - 2 has real root cbrt(2) isolated in [5/4, 13/10]
    let p_cbrt2 = vec![q(-2, 1), q(0, 1), q(0, 1), q(1, 1)];
    let cbrt_box = ClosedRatInterval::new(q(5, 4), q(13, 10)).unwrap();
    ClosedRatInterval::check_root_isolation_box(&p_cbrt2, &cbrt_box, &budget).unwrap();
    // Non-monotone box [-2, 2] contains 0 where P'(0) = 0 (even though signs don't flip)
    let bad_wide = ClosedRatInterval::new(q(-2, 1), q(2, 1)).unwrap();
    assert_eq!(
        ClosedRatInterval::check_root_isolation_box(&p_sqrt2, &bad_wide, &budget),
        Err(CertError::ConclusionMismatch)
    );
    // Box [-1/2, 2] flips sign for x^3 - 2? Wait: (-1/2)^3 - 2 < 0 and 2^3 - 2 > 0,
    // YET P'(x) = 3x^2 vanishes at x = 0 inside [-1/2, 2], so monotone box MUST reject!
    let bad_nonmonotone = ClosedRatInterval::new(q(-1, 2), q(2, 1)).unwrap();
    assert_eq!(
        ClosedRatInterval::check_root_isolation_box(&p_cbrt2, &bad_nonmonotone, &budget),
        Err(CertError::ConclusionMismatch)
    );
    // Out-of-order / overlapping boxes MUST reject!
    assert_eq!(
        ClosedRatInterval::check_root_isolation_list(&p_sqrt2, &[right_box, left_box], &budget),
        Err(CertError::ConclusionMismatch)
    );
}
