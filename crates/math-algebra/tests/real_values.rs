use math_algebra::{Budget, Enclosure, Error, ExactReal, Limits, Partition, Poly, Q, Result};
use math_kernel::Resource;
use std::cmp::Ordering::{self, Equal, Greater, Less};

fn poly(coeff: &[i64]) -> Poly {
    Poly::from_coefficients(coeff.iter().copied().map(Q::from).collect())
}
fn root(p: &Poly, lo: i64, hi: i64, b: &mut Budget) -> Result<ExactReal> {
    ExactReal::isolated(p, Enclosure::new(lo.into(), hi.into())?, b)
}

#[test]
fn rejects_broad_isolators_even_with_a_sign_change() -> Result<()> {
    let b = &mut Budget::default();
    let cubic = poly(&[0, -1, 0, 1]);
    for (lo, hi) in [(-2, 2), (-2, 1), (-1, 1), (1, 1), (2, 3)] {
        assert!(root(&cubic, lo, hi, b).is_err());
    }
    for p in [Poly::zero(), Poly::one(), poly(&[1, 0, 1])] {
        assert!(root(&p, -1, 1, b).is_err());
    }
    let p = poly(&[-1, 2, -1, 2]).pow(4, b)?;
    let value = root(&p, -1, 1, b)?;
    assert_eq!(value.as_rational(), Some(&Q::ratio(1, 2)?));
    assert_eq!(value.enclose(80, b)?.width(b)?, Q::zero());
    Ok(())
}

#[test]
fn overlapping_boxes_need_root_identity_not_a_global_polynomial_match() -> Result<()> {
    let b = &mut Budget::default();
    let x = poly(&[-2, 0, 1]);
    let shared = poly(&[-5, 1]);
    let a = root(&x.mul(&shared, b)?, 1, 2, b)?;
    let c = root(&poly(&[-3, 0, 1]).mul(&shared, b)?, 1, 2, b)?;
    let same = ExactReal::isolated(
        &x.mul(&poly(&[3, 1]), b)?.pow(3, b)?,
        Enclosure::new(Q::ratio(4, 3)?, Q::ratio(3, 2)?)?,
        b,
    )?;
    let neg = root(&x, -2, 1, b)?;
    let pos = root(&x, -1, 2, b)?;
    let rational = ExactReal::rational(Q::ratio(3, 2)?);
    let list = [neg, pos, a, same, rational, c];
    let order = [0, 1, 1, 1, 2, 3];
    for (i, l) in list.iter().enumerate() {
        for (j, r) in list.iter().enumerate() {
            assert_eq!(l.try_cmp(r, b)?, order[i].cmp(&order[j]));
        }
    }
    Ok(())
}

#[test]
fn signs_need_zeros_inside_the_chosen_component() -> Result<()> {
    let b = &mut Budget::default();
    let p = poly(&[-2, 0, 1]).mul(&poly(&[-5, 1]), b)?;
    let x = root(&p, 1, 2, b)?;
    for (c, sign) in [
        (vec![15, -22, 8], Less), // positive at 1 and 2, negative at sqrt(2)
        (vec![-5, 1], Less),
        (vec![5, -1], Greater),
        (vec![-2, 0, 1], Equal),
        (vec![], Equal),
        (vec![9], Greater),
    ] {
        assert_eq!(x.sign_of(&poly(&c), b)?, sign);
    }
    assert_eq!(x.sign_of(&p.pow(5, b)?, b)?, Equal);
    Ok(())
}

#[test]
fn exact_nearby_roots_can_share_hundreds_of_bits() -> Result<()> {
    for bits in [7, 64, 256, 1024] {
        let b = &mut Budget::new(Limits::BATCH);
        let x = poly(&[-2, 0, 1]);
        let a = root(&x, 1, 2, b)?;
        let d = Q::from(2).pow(-i64::from(bits), b)?;
        let shifted = Poly::from_coefficients(vec![
            d.mul(&d, b)?.sub(&Q::from(2), b)?,
            Q::from(-2).mul(&d, b)?,
            Q::one(),
        ]);
        let y = root(&shifted, 1, 2, b)?;
        assert_eq!(a.try_cmp(&y, b)?, Less);
        assert_eq!(y.try_cmp(&a, b)?, Greater);
        let range = a.enclose(bits, b)?;
        assert!(range.width(b)? <= d);
        assert_eq!(x.eval(range.lower(), b)?.sign(), Less);
        assert_eq!(x.eval(range.upper(), b)?.sign(), Greater);
    }
    Ok(())
}

// Independent arithmetic in Z[sqrt(d)] with small, bounded operands.
fn surd_sign(a: i64, b: i64, d: i64) -> Ordering {
    match (a.cmp(&0), b.cmp(&0)) {
        (Equal, s) | (s, Equal) => s,
        (s, t) if s == t => s,
        (Greater, Less) => (a * a).cmp(&(b * b * d)),
        _ => (b * b * d).cmp(&(a * a)),
    }
}

#[test]
fn isolated_values_match_integer_quadratic_field_arithmetic() -> Result<()> {
    for d in [2, 3, 5, 7, 10] {
        for a in -3..=3 {
            for b in 1..=3 {
                let budget = &mut Budget::new(Limits::BATCH);
                let p = poly(&[a * a - d * b * b, -2 * a, 1]);
                let roots = Partition::isolate([&p], budget)?.roots;
                assert_eq!(roots.len(), 2);
                for (cut, c) in roots.iter().zip([-b, b]) {
                    let r = cut.exact_value(budget)?;
                    for n in -4..=4 {
                        let f = [n - 1, -3, n + 1, 2, -1];
                        let (u, v) = f
                            .iter()
                            .rev()
                            .fold((0, 0), |(u, v), k| (u * a + v * c * d + k, u * c + v * a));
                        assert_eq!(r.sign_of(&poly(&f), budget)?, surd_sign(u, v, d));
                        assert_eq!(
                            r.try_cmp(&ExactReal::rational(n.into()), budget)?,
                            surd_sign(a - n, c, d)
                        );
                    }
                }
            }
        }
    }
    Ok(())
}

#[test]
fn resource_failure_does_not_guess_a_sign_or_a_comparison() -> Result<()> {
    let b = &mut Budget::default();
    let x = root(&poly(&[-2, 0, 1]), 1, 2, b)?;
    let cancelled = &mut Budget::default();
    cancelled.cancellation().cancel();
    assert_eq!(
        x.sign_of(&Poly::zero(), cancelled),
        Err(Error::Resource(Resource::Cancelled))
    );
    let no_work = &mut Budget::new(Limits {
        operations: 0,
        ..Limits::BATCH
    });
    assert_eq!(
        x.try_cmp(&x, no_work),
        Err(Error::Resource(Resource::Operations))
    );
    assert_eq!(
        x.enclose(u32::MAX, b),
        Err(Error::Resource(Resource::IntegerBits))
    );
    Ok(())
}
