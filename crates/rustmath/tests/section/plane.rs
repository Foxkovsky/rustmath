//! Finite plane intersections on a separating coordinate.
use super::{Budget, Error, Limits, Query, Result, SectionQuery, Session, Status, XY, integers};
use rustmath::SectionSpace;

const SQUARE: &str = r"\begin{cases}x^2+y^2=2\\x^2+2y^2=3\end{cases}";

#[test]
fn four_corners_share_one_chart_without_losing_either_ordinate() -> Result<()> {
    let s = Session::default();
    let b = &mut s.budget();
    let q = Query::solve("x^2=1");
    let r = s.on_section(q, SQUARE, XY, b)?;
    assert_eq!(r.conclusion().status(), Status::Certified);
    let chart = r.conclusion().single()?;
    assert_eq!(chart.coordinate, "t");
    let SectionSpace::Plane {
        projection,
        definitions,
    } = &chart.space
    else {
        return Err(Error::Invariant("expected a separating form"));
    };
    assert!(projection.starts_with("t="));
    assert_eq!(definitions.len(), 2);
    let mut pts = integers(r.finite_solutions(b)?)?;
    pts.sort();
    assert_eq!(pts, [[-1, -1], [-1, 1], [1, -1], [1, 1]]);
    let export = r.export(b)?;
    assert_eq!(s.verify_section_certificate(q, SQUARE, XY, &export, b)?, r);
    Ok(())
}

#[test]
fn hidden_parameter_does_not_shadow_names_or_remove_domain_holes() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default().assuming("t>0", b)?;
    let eq = r"\begin{cases}t^2+s^2=2\\t^2+2s^2=3\end{cases}";
    let query = Query::solve(r"\frac{s+1}{s+1}=1");
    let r = s.on_section(query, eq, &["t", "s"], b)?;
    let chart = r.conclusion().single()?;
    assert!(!["t", "s"].contains(&chart.coordinate.as_str()));
    assert_ne!(chart.admissible_domain, chart.projection_domain);
    assert_eq!(integers(r.finite_solutions(b)?)?, [[1, 1]]);
    Ok(())
}

#[test]
fn two_independent_quadratics_lift_exactly_from_a_quartic() -> Result<()> {
    let s = Session::default();
    let b = &mut Budget::new(Limits::BATCH);
    let locus = r"\begin{cases}x^2+y^2=5\\2x^2+3y^2=13\end{cases}";
    let r = s.on_section(Query::solve("xy>0"), locus, XY, b)?;
    let selected = r
        .finite_solutions(b)?
        .ok_or(Error::Invariant("expected finite roots"))?;
    assert_eq!(selected.len(), 2);
    for pair in selected {
        assert!(pair.iter().all(|v| v.as_rational().is_none()));
    }
    Ok(())
}

#[test]
fn finite_extrema_and_winners_are_returned_in_the_requested_order() -> Result<()> {
    let s = Session::default();
    let b = &mut Budget::new(Limits::BATCH);
    let r = s.on_section(SectionQuery::Bounds("2x-y"), SQUARE, &["y", "x"], b)?;
    assert_eq!(integers(r.finite_minimizers(b)?)?, [[1, -1]]);
    assert_eq!(integers(r.finite_maximizers(b)?)?, [[-1, 1]]);
    Ok(())
}

#[test]
fn eliminate_a_spurious_real_fiber_and_a_multiple_point() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default();
    let squares = [
        (r"\begin{cases}x^2+y^2=1\\x^2-y^2=3\end{cases}", vec![]),
        (
            r"\begin{cases}x^3+(y-1)^2=0\\2x^3+3(y-1)^2=0\end{cases}",
            vec![[0, 1]],
        ),
        (
            r"\begin{cases}x^2+y^2=2\\x^2+2y^2=3\\(x-y)^2=0\end{cases}",
            vec![[-1, -1], [1, 1]],
        ),
        (
            r"\begin{cases}\frac{x^2+y^2}{2}=1\\\frac{x^2}{3}+\frac{2y^2}{3}=1\end{cases}",
            vec![[-1, -1], [-1, 1], [1, -1], [1, 1]],
        ),
    ];
    for (eq, expected) in &squares {
        let r = s.on_section(Query::solve("x=x"), eq, XY, b)?;
        let mut found = integers(r.finite_solutions(b)?)?;
        found.sort();
        assert_eq!(&found, expected);
    }
    Ok(())
}

#[test]
fn a_common_complex_curve_requires_a_different_proof() -> Result<()> {
    // One point over the reals, but no finite complex projection.
    let eq = r"\begin{cases}x^2+y^2=0\\x^4+2x^2y^2+y^4=0\end{cases}";
    let r = Session::default().on_section(Query::solve("x=x"), eq, XY, &mut Budget::default());
    assert!(matches!(r, Err(Error::Unsupported(_))));
    Ok(())
}
