use math_algebra::{Budget, Enclosure, Error, Limits, Poly, Q, Result};
use math_kernel::Resource;
use std::cmp::Ordering;

fn interval(a: i64, b: i64) -> Result<Enclosure> {
    Enclosure::new(Q::from(a), Q::from(b))
}

#[test]
fn arithmetic_encloses_values_for_every_sign_pair() -> Result<()> {
    for lo in -3..=3 {
        for hi in lo..=3 {
            let x = interval(lo, hi)?;
            for a in -3..=3 {
                for d in a..=3 {
                    let b = &mut Budget::default();
                    let y = interval(a, d)?;
                    let sum = x.add(&y, b)?;
                    let diff = x.sub(&y, b)?;
                    let product = x.mul(&y, b)?;
                    let quotient = x.div(&y, b);
                    assert_eq!(quotient.is_err(), a <= 0 && d >= 0);
                    for l in [x.lower(), &x.midpoint(b)?, x.upper()] {
                        for r in [y.lower(), &y.midpoint(b)?, y.upper()] {
                            assert!(sum.contains(&l.add(r, b)?));
                            assert!(diff.contains(&l.sub(r, b)?));
                            assert!(product.contains(&l.mul(r, b)?));
                            if let Ok(q) = &quotient {
                                assert!(q.contains(&l.div(r, b)?));
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

#[test]
fn powers_preserve_singular_inputs_and_include_interior_extrema() -> Result<()> {
    let b = &mut Budget::default();
    let x = interval(-2, 3)?;
    assert_eq!(x.pow(2, b)?, interval(0, 9)?);
    assert_eq!(x.pow(3, b)?, interval(-8, 27)?);
    assert_eq!(x.pow(0, b), Err(Error::DivisionByZero));
    assert_eq!(x.pow(-3, b), Err(Error::DivisionByZero));
    let negative = interval(-4, -2)?;
    assert_eq!(
        negative.pow(-2, b)?,
        Enclosure::new(Q::ratio(1, 16)?, Q::ratio(1, 4)?)?
    );
    assert_eq!(
        negative.pow(-1, b)?,
        Enclosure::new(Q::ratio(-1, 2)?, Q::ratio(-1, 4)?)?
    );
    assert!(negative.sqrt(2, b).is_err());
    assert!(interval(1, -1).is_err());
    assert_eq!(
        x.intersection(&negative),
        Some(Enclosure::point(Q::from(-2)))
    );
    assert_eq!(x.intersection(&interval(4, 5)?), None);
    assert_eq!(interval(-3, 0)?.sign(), None);
    assert_eq!(interval(0, 0)?.sign(), Some(Ordering::Equal));
    Ok(())
}

#[test]
fn sqrt_is_outward_even_if_the_integral_part_is_a_square() -> Result<()> {
    let b = &mut Budget::default();
    assert_eq!(
        Enclosure::point(Q::ratio(5, 4)?).sqrt(0, b)?,
        interval(1, 2)?
    );
    assert_eq!(
        Enclosure::point(Q::ratio(1, 9)?).sqrt(2, b)?,
        Enclosure::point(Q::ratio(1, 3)?)
    );
    assert_eq!(interval(0, 4)?.sqrt(1, b)?, interval(0, 2)?);
    for n in 0..=32 {
        for bits in [0u32, 1, 7, 67, 255] {
            let b = &mut Budget::default();
            let q = Q::ratio(n, 13)?;
            let enclosure = Enclosure::point(q.clone()).sqrt(bits, b)?;
            assert!(!enclosure.lower().sign().is_lt());
            assert!(enclosure.lower().pow(2, b)? <= q);
            assert!(enclosure.upper().pow(2, b)? >= q);
            assert!(enclosure.width(b)? <= Q::from(2).pow(-i64::from(bits), b)?);
        }
    }
    Ok(())
}

#[test]
fn interval_horner_may_overestimate_but_cannot_miss_a_value() -> Result<()> {
    let b = &mut Budget::default();
    let p = Poly::from_coefficients(vec![Q::one(), Q::from(-2), Q::zero(), Q::from(3)]);
    let domain = interval(-1, 3)?;
    let enclosure = p.range(&domain, b)?;
    for n in -30..=90 {
        assert!(enclosure.contains(&p.eval(&Q::ratio(n, 30)?, b)?));
    }
    let b = &mut Budget::new(Limits {
        integer_bits: 20,
        ..Limits::default()
    });
    assert_eq!(
        interval(2, 2)?.sqrt(u32::MAX, b),
        Err(Error::Resource(Resource::IntegerBits))
    );
    Ok(())
}
