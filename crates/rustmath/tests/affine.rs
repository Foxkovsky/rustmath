use rustmath::{Affine, Rational, Result, Session};

#[test]
fn operands_are_independent_total_functions() -> Result<()> {
    let s = Session::default();
    let mut b = s.budget();
    let p = s
        .affine_equation(r"\frac{-(x-1)}{2}=3x-2", &mut b)?
        .ok_or(rustmath::Error::Invalid("expected a linear equation"))?;
    assert_eq!(
        p.left,
        Affine {
            slope: Rational::ratio(-1, 2)?,
            intercept: Rational::ratio(1, 2)?
        }
    );
    assert_eq!(p.right.at(&Rational::one(), &mut b)?, Rational::one());
    let q = p.equation(&p.left, &p.right, &mut b)?;
    let checked = s.check_equivalence(&p.source, &q, &mut b)?;
    assert_eq!(checked.conclusion().status, rustmath::Status::Certified);
    for other in [
        "x+y=1",
        "x^2=2",
        "x<2",
        r"\frac{x^2}{x}=2",
        r"\frac{x}{0}=3",
        "x^0=2",
        "1=2",
        r"\sin(x)=0",
        "x^2=x^2",
    ] {
        assert!(s.affine_equation(other, &mut b)?.is_none(), "{other}");
    }
    Ok(())
}

#[test]
fn the_drawing_projection_rounds_at_the_end_and_declines_overflow() -> Result<()> {
    let mut b = Session::default().budget();
    for (n, d, expected) in [
        (-3, 2, -2),
        (-5, 2, -2),
        (1, 3, 0),
        (2, 3, 1),
        (3, 2, 2),
        (5, 2, 2),
    ] {
        assert_eq!(Rational::ratio(n, d)?.nearest_i64(&mut b)?, Some(expected));
    }
    let too_large = Rational::from(i64::MAX).add(&Rational::one(), &mut b)?;
    assert_eq!(too_large.nearest_i64(&mut b)?, None);
    Ok(())
}
