use math_algebra::{
    Binary, Budget, Enclosure, Error, ExactReal, Fraction, Limits, Poly, Q, Result,
};
use math_kernel::Resource;
use std::cmp::Ordering;

fn p(q: &[i64]) -> Poly {
    Poly::from_coefficients(q.iter().copied().map(Q::from).collect())
}
fn root(poly: &Poly, lo: i64, hi: i64, b: &mut Budget) -> Result<ExactReal> {
    ExactReal::isolated(poly, Enclosure::new(lo.into(), hi.into())?, b)
}
fn div(a: &Poly, d: &Poly, b: &mut Budget) -> Result<Fraction> {
    Fraction::polynomial(a.clone()).combine(Binary::Divide, &Fraction::polynomial(d.clone()), b)
}
fn at(f: &Fraction, x: &ExactReal, b: &mut Budget) -> Result<ExactReal> {
    f.value_at(x, b)?
        .ok_or(Error::Invariant("expected a value"))
}

#[test]
fn the_selected_root_survives_poles_on_other_components() -> Result<()> {
    let b = &mut Budget::default();
    let f = p(&[-2, 0, 1]);
    let g = p(&[-3, 0, 1]);
    let fg = f.mul(&g, b)?;
    let r = root(&fg, 1, 2, b);
    // Both positive roots are in the wider interval.
    assert!(r.is_err());
    let r = ExactReal::isolated(&fg, Enclosure::new(Q::one(), Q::ratio(3, 2)?)?, b)?;
    let image = at(&div(&Poly::variable(), &g, b)?, &r, b)?;
    let expected = root(&f, -2, -1, b)?;
    assert_eq!(image.try_cmp(&expected, b)?, Ordering::Equal);
    let g = p(&[-3, 1]);
    let root2 = root(&f.mul(&g, b)?, 1, 2, b)?;
    let reciprocal = at(&div(&Poly::one(), &g, b)?, &root2, b)?;
    // 1/(sqrt(2)-3) is the more negative root.
    let answer = p(&[1, 6, 7]);
    assert_eq!(reciprocal.sign_of(&answer, b)?, Ordering::Equal);
    assert!(
        reciprocal
            .try_cmp(&ExactReal::rational(Q::ratio(-1, 2)?), b)?
            .is_lt()
    );
    Ok(())
}

#[test]
fn coincident_images_and_extra_real_roots_from_complex_components() -> Result<()> {
    let b = &mut Budget::default();
    let f = p(&[-2, 0, 1]);
    let poly = f.mul(&p(&[1, 0, 1]), b)?;
    let square = Fraction::polynomial(p(&[0, 0, 1]));
    for (lo, hi) in [(-2, -1), (1, 2)] {
        let r = root(&poly, lo, hi, b)?;
        assert_eq!(at(&square, &r, b)?.as_rational(), Some(&Q::from(2)));
    }
    let poly = f.mul(&p(&[-3, 0, 1]), b)?;
    let g = Fraction::polynomial(p(&[0, -2, 0, 1]));
    for (lo, hi, d) in [(2, 3, 2), (3, 4, 3), (-4, -3, 3), (-3, -2, 2)] {
        let range = Enclosure::new(Q::ratio(lo, 2)?, Q::ratio(hi, 2)?)?;
        let r = ExactReal::isolated(&poly, range, b)?;
        let result = at(&g, &r, b)?;
        if d == 2 {
            assert_eq!(result.as_rational(), Some(&Q::zero()));
        } else {
            assert!(result.try_cmp(&r, b)?.is_eq());
        }
    }
    Ok(())
}

#[test]
fn guard_failures_survive_every_algebraic_cancellation() -> Result<()> {
    let b = &mut Budget::default();
    let f = p(&[-2, 0, 1]);
    let r = root(&f, 1, 2, b)?;
    let inverse = div(&Poly::one(), &f, b)?;
    for v in [
        div(&f, &f, b)?,
        inverse.pow(-1, b)?,
        inverse.pow(0, b)?,
        inverse,
    ] {
        assert!(v.value_at(&r, b)?.is_none());
    }
    let hole = div(&p(&[-1, 0, 1]), &p(&[-1, 1]), b)?;
    assert!(hole.value_at(&ExactReal::rational(Q::one()), b)?.is_none());
    assert_eq!(
        at(&hole, &ExactReal::rational(8.into()), b)?.as_rational(),
        Some(&Q::from(9))
    );
    Ok(())
}

#[test]
fn cubic_values_compose_with_their_exact_inverse_and_stop_on_budget_exhaustion() -> Result<()> {
    let b = &mut Budget::default();
    let r = root(&p(&[-2, 0, 0, 1]), 1, 2, b)?;
    let f = div(&p(&[-1, 2]), &p(&[3, 1]), b)?;
    let inverse = div(&p(&[1, 3]), &p(&[2, -1]), b)?;
    let t = at(&f, &r, b)?;
    let x = at(&inverse, &t, b)?;
    assert_eq!(x.try_cmp(&r, b)?, Ordering::Equal);
    let mut tiny = Budget::new(Limits {
        operations: 1,
        ..Limits::BATCH
    });
    assert!(matches!(
        f.value_at(&r, &mut tiny),
        Err(Error::Resource(Resource::Operations))
    ));
    Ok(())
}

#[test]
fn finite_limits_ignore_only_removable_guards() -> Result<()> {
    let b = &mut Budget::default();
    for (p, point) in [
        (p(&[-2, 0, 1]), root(&p(&[-2, 0, 1]), 1, 2, b)?),
        (p(&[1, 1]), ExactReal::rational(Q::from(-1))),
    ] {
        let hole = div(&p, &p, b)?;
        assert!(hole.value_at(&point, b)?.is_none());
        let y = hole
            .finite_limit_at(&point, b)?
            .ok_or(Error::Invariant("missing limit"))?;
        assert_eq!(y.as_rational(), Some(&Q::one()));
        for d in [p, Poly::zero()] {
            let f = div(&Poly::one(), &d, b)?;
            assert!(f.finite_limit_at(&point, b)?.is_none());
        }
    }
    Ok(())
}
