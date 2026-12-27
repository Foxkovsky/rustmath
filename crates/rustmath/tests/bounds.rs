use rustmath::{Bound, Bounds, BoundsConclusion, Error, Rational, Result, Session, Status};

fn check(source: &str, premises: &[&str]) -> Result<BoundsConclusion> {
    let mut s = Session::default();
    let b = &mut s.budget();
    for a in premises {
        s = s.assuming(a, b)?;
    }
    let v = s.bounds(source, b)?;
    let wire = v.export(b)?;
    let expanded = &v.statement().left;
    assert_eq!(v.statement().goal, "bounds");
    assert_eq!(v, s.verify_bounds_certificate(expanded, &wire, b)?);
    assert!(s.verify_bounds_certificate("x+499", &wire, b).is_err());
    assert!(s.verify_analysis_certificate(expanded, &wire, b).is_err());
    Ok(v.conclusion().clone())
}

fn pair(c: BoundsConclusion) -> Result<(Bound, Bound)> {
    assert_eq!(c.status, Status::Certified);
    let Bounds::Nonempty { infimum, supremum } = c.result else {
        return Err(Error::Invariant("expected nonempty domain"));
    };
    Ok((infimum, supremum))
}

fn finite(bound: Bound, expected: &str, optimizers: &str) -> Result<()> {
    let Bound::Finite {
        value,
        exact,
        attained,
        optimizers: winners,
    } = bound
    else {
        return Err(Error::Invariant("expected finite bound"));
    };
    assert_eq!(value, expected);
    assert!(!exact.is_empty());
    assert_eq!(attained, optimizers != r"\varnothing");
    assert_eq!(winners, optimizers);
    Ok(())
}

#[test]
fn the_same_value_can_be_attained_on_another_component() -> Result<()> {
    let f = r"\frac{x^2(x-1)}{x-1}";
    let (a, b) = pair(check(f, &["x^2>0", "x^2<1"])?)?;
    finite(a, "0", r"\varnothing")?;
    finite(b, "1", r"\varnothing")?;
    let (a, b) = pair(check(f, &["x>0", r"x\le 1"])?)?;
    finite(a, "0", r"\varnothing")?;
    finite(b, "1", r"\varnothing")?;
    let (a, b) = pair(check(f, &[r"x^2\le 1"])?)?;
    finite(a, "0", r"\{0\}")?;
    finite(b, "1", r"\{-1\}")
}

#[test]
fn reachability_at_a_pole_and_both_tails() -> Result<()> {
    let (lo, hi) = pair(check("1/x^2", &[r"x^2\le1"])?)?;
    finite(lo, "1", r"\{-1,1\}")?;
    assert_eq!(hi, Bound::Unbounded);
    let (lo, hi) = pair(check("1/x^3", &["x<0"])?)?;
    assert_eq!(lo, Bound::Unbounded);
    finite(hi, "0", r"\varnothing")?;
    let (lo, hi) = pair(check("-x^4", &[])?)?;
    assert_eq!(lo, Bound::Unbounded);
    finite(hi, "0", r"\{0\}")?;
    let (lo, hi) = pair(check("-x^3", &[])?)?;
    assert_eq!((lo, hi), (Bound::Unbounded, Bound::Unbounded));
    let (lo, hi) = pair(check("1/(x^2-2)", &["x^2>3"])?)?;
    finite(lo, "0", r"\varnothing")?;
    finite(hi, "1", r"\varnothing")
}

#[test]
fn an_algebraic_bound_can_lose_all_attaining_points() -> Result<()> {
    let s = Session::default();
    let f = "x^2+2/x^2";
    let c = s.bounds(f, &mut s.budget())?;
    let b = &mut s.budget();
    let a = c.infimum(b)?.ok_or(Error::Invariant("missing infimum"))?;
    assert!(c.supremum(b)?.is_none());
    let sq = s.evaluate_at("x^2", &a, b)?;
    assert_eq!(
        sq.value(b)?.and_then(|v| v.as_rational().cloned()),
        Some(Rational::from(8))
    );
    assert!(a.try_cmp(&Rational::zero().into(), b)?.is_gt());
    let (lo, hi) = pair(c.conclusion().clone())?;
    assert_eq!(hi, Bound::Unbounded);
    let Bound::Finite {
        value,
        exact,
        attained,
        optimizers,
    } = lo
    else {
        return Err(Error::Invariant("missing minimum"));
    };
    assert!(attained);
    assert_eq!(optimizers.matches(r"\operatorname{Root}").count(), 2);
    assert_eq!(s.evaluate_at("x^2", exact.as_str(), b)?, sq);
    let (lo, _) = pair(check(f, &[r"x^4\ne 2"])?)?;
    finite(lo, &value, r"\varnothing")
}

#[test]
fn constant_singleton_nowhere_and_contradiction() -> Result<()> {
    let c = check("x/x", &["x^2>1"])?;
    let domain = c.domain.clone();
    let (lo, hi) = pair(c)?;
    assert_eq!(lo, hi);
    finite(lo, "1", &domain)?;
    let (lo, hi) = pair(check("x^2", &["x^2=2"])?)?;
    assert_eq!(lo, hi);
    finite(lo, "2", r"\{-\sqrt{2},\sqrt{2}\}")?;
    for (f, premises) in [("1/(x-x)", &[][..]), ("1/x", &["x=0"][..])] {
        let c = check(f, premises)?;
        assert_eq!(c.result, Bounds::Empty);
        assert_eq!(c.status, Status::Certified);
    }
    let c = check("x", &["x>0", "x<0"])?;
    assert_eq!(c.status, Status::Unknown);
    assert_eq!(c.reason, Some("inconsistent_assumptions"));
    Ok(())
}
