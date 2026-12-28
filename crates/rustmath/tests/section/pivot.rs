//! Joint elimination, exceptional fibers and exact residual equations.
use super::{
    Budget, Error, Goal, Limits, Query, Rational, Result, SectionQuery, Session, Status, XY,
    integer, integers,
};

const JOINT: &str = r"\begin{cases}xy=x\\(x-1)y=x-1\end{cases}";

#[test]
fn two_singular_equations_together_determine_the_whole_line() -> Result<()> {
    for sys in [JOINT, r"\begin{cases}x-1=(x-1)y\\-xy=-x\end{cases}"] {
        let b = &mut Budget::default();
        let s = Session::default();
        let q = Query::compare(Goal::Strict, "y", "1");
        let r = s.on_section(q, sys, XY, b)?;
        assert_eq!(r.conclusion().status(), Status::Certified);
        assert_eq!(r.conclusion().single()?.parametrization, "y=1");
        assert_eq!(r.conclusion().single()?.coordinate, "x");
        assert_eq!(
            s.verify_section_certificate(q, sys, XY, &r.export(b)?, b)?,
            r
        );
        for x in [-2, 0, 1, 3] {
            let v = r
                .lift(&Rational::from(x).into(), b)?
                .ok_or(Error::Invariant("missing point"))?;
            assert_eq!(integer(&v[1]), Some(1));
        }
    }
    Ok(())
}

#[test]
fn one_row_keeps_a_pole_and_both_algebraic_solutions() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default();
    let q = Query::solve("x=2y");
    let r = s.on_section(q, "xy=1", XY, b)?;
    assert_eq!(r.conclusion().single()?.coordinate, "x");
    let points = r
        .finite_solutions(b)?
        .ok_or(Error::Invariant("expected isolated solutions"))?;
    assert_eq!(points.len(), 2);
    for p in points {
        assert!(p[0].as_rational().is_none());
        assert!(p[1].as_rational().is_none());
        let pair = r
            .lift(&p[0], b)?
            .ok_or(Error::Invariant("failed to lift"))?;
        assert!(p[1].try_cmp(&pair[1], b)?.is_eq());
    }
    assert!(r.lift(&Rational::zero().into(), b)?.is_none());
    let s = s.assuming("x>0", b)?;
    let min = s.on_section(SectionQuery::Bounds("x+y"), "xy=1", XY, b)?;
    assert_eq!(integers(min.finite_minimizers(b)?)?, [vec![1, 1]]);
    Ok(())
}

#[test]
fn change_the_axis_if_the_first_projection_loses_an_entire_fiber() -> Result<()> {
    let b = &mut Budget::default();
    let s = Session::default();
    let r = s.on_section(
        Query::solve("y^2=1"),
        r"\begin{cases}xy=0\\xy=x\end{cases}",
        XY,
        b,
    )?;
    assert_eq!(r.conclusion().single()?.coordinate, "y");
    assert_eq!(integers(r.finite_solutions(b)?)?, [vec![0, -1], vec![0, 1]]);
    let mixed = r"\begin{cases}xy=x\\zy=z\\z=x^2+1\end{cases}";
    let r = s.on_section(Query::solve("z=1"), mixed, &["x", "y", "z"], b)?;
    assert_eq!(integers(r.finite_solutions(b)?)?, [vec![0, 1, 1]]);
    Ok(())
}

#[test]
fn an_assumption_cannot_cover_up_a_missing_original_branch() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default().assuming("x^2>2", b)?;
    let covered = s.on_section(Query::solve("1=1"), "xy=x", XY, b)?;
    assert_eq!(covered.conclusion().charts().len(), 2);
    assert_eq!(covered.conclusion().charts()[1].status(), Status::Unknown);
    assert_eq!(covered.conclusion().status(), Status::Certified);
    for sys in ["(x^2-2)y=x^2-2", "(x^2-2)^2(y-2)=0"] {
        assert!(
            matches!(
                s.on_section(Query::solve("1=1"), sys, XY, b),
                Err(Error::Unsupported(_))
            ),
            "{sys}"
        );
    }
    let s = Session::default();
    let r = s.on_section(Query::solve("x^2=2"), "(x^2-2)y/(x^2-2)=1", XY, b)?;
    assert_eq!(r.conclusion().status(), Status::Certified);
    assert!(integers(r.finite_solutions(b)?)?.is_empty());
    let z = r"\begin{cases}(x^2-2)y=x^2-2\\z=1/(x^2-2)\end{cases}";
    let r = s.on_section(Query::solve("x^2=2"), z, &["x", "y", "z"], b)?;
    assert!(integers(r.finite_solutions(b)?)?.is_empty());
    Ok(())
}

#[test]
fn the_normal_equation_never_replaces_the_original_constraints() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default();
    // Subtraction gives y=1 on the locus. Each row then requires x²=1.
    let pair = r"\begin{cases}x\cdot(y-1)=x^2-1\\(x-1)(y-1)=x^2-1\end{cases}";
    let r = s.on_section(Query::solve("1=1"), pair, XY, b)?;
    assert_eq!(integers(r.finite_solutions(b)?)?, [vec![-1, 1], vec![1, 1]]);
    for sys in [
        r"\begin{cases}xy=1\\xy=2\end{cases}",
        r"\begin{cases}xy=1\\xy=x/x+1\end{cases}",
        r"\begin{cases}(x^2-2)y=0\\(x^2-2)y=x^2+1\end{cases}",
    ] {
        let r = s.on_section(Query::solve("1=1"), sys, XY, b)?;
        assert_eq!(r.conclusion().status(), Status::Certified);
        assert!(integers(r.finite_solutions(b)?)?.is_empty());
    }
    Ok(())
}

#[test]
fn prior_rows_and_prior_holes_restrict_later_elimination() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default();
    let vars = &["x", "y", "z"];
    for (sys, expected) in [
        (r"\begin{cases}y+0/x=0\\xz=y\end{cases}", vec![1, 0, 0]),
        (r"\begin{cases}y=0\\y=x-1\\xz=x\end{cases}", vec![1, 0, 1]),
        (r"\begin{cases}xz=x\\y=x^2\\y=1\end{cases}", vec![1, 1, 1]),
    ] {
        let q = Query::solve("x^2=x");
        let r = s.on_section(q, sys, vars, b)?;
        assert_eq!(r.conclusion().single()?.coordinate, "x");
        assert_eq!(integers(r.finite_solutions(b)?)?, [expected]);
        assert!(r.lift(&Rational::zero().into(), b)?.is_none());
        assert_eq!(
            s.verify_section_certificate(q, sys, vars, &r.export(b)?, b)?,
            r
        );
    }
    Ok(())
}
