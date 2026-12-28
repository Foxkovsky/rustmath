//! Exceptional fibers introduce a fresh coordinate at a fixed point.
use super::{
    Budget, Error, Goal, Limits, Query, Rational, Result, SectionQuery, Session, Status, XY,
    integer, integers,
};
use rustmath::{SectionBound, SectionBounds, SectionConclusion, SectionResult};

#[test]
fn the_crossing_is_owned_once_and_may_have_multiple_local_coordinates() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default();
    let q = Query::solve("x+y=1");
    for sys in ["xy=x", r"x\cdot(y-1)=0", "x^2 y=x^2"] {
        let r = s.on_section(q, sys, XY, b)?;
        assert_eq!(r.conclusion().status(), Status::Certified);
        let charts = r.conclusion().charts();
        assert_eq!(charts.len(), 2);
        assert_eq!(charts[0].coordinate, "x");
        assert_eq!(charts[1].coordinate, "y");
        assert_eq!(charts[1].parametrization, "x=0");
        assert!(r.lift(&Rational::zero().into(), b).is_err());
        assert!(r.lift_on(0, &Rational::zero().into(), b)?.is_none());
        assert!(r.lift_on(2, &Rational::zero().into(), b).is_err());
        for v in [-7, 0, 1, 6] {
            let lifted = r
                .lift_on(1, &Rational::from(v).into(), b)?
                .ok_or(Error::Invariant("no lift"))?;
            assert_eq!(integer(&lifted[0]), Some(0));
            assert_eq!(integer(&lifted[1]), Some(v));
        }
        assert_eq!(integers(r.finite_solutions(b)?)?, [[0, 1]]);
        assert_eq!(
            s.verify_section_certificate(q, sys, XY, &r.export(b)?, b)?,
            r
        );
    }
    Ok(())
}

#[test]
fn compare_on_the_whole_locus_even_when_a_quotient_loses_a_line() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default();
    for (goal, left, right, status) in [
        (Goal::Strict, "x/x", "1", Status::Disproved),
        (Goal::Common, "x/x", "1", Status::Certified),
        (Goal::Strict, "y", "1", Status::Disproved),
        (Goal::Solutions, "xy=x", "y=1", Status::Disproved),
        (Goal::Implies, "y=1", "xy=x", Status::Certified),
        (Goal::Implies, "xy=x", "y=1", Status::Disproved),
    ] {
        let q = Query::compare(goal, left, right);
        let r = s.on_section(q, "xy=x", XY, b)?;
        assert_eq!(r.conclusion().status(), status, "{goal:?}");
        let witness = r.counterexample_point(b)?;
        assert_eq!(witness.is_some(), status == Status::Disproved);
        if let Some(point) = witness {
            assert_eq!(integer(&point[0]), Some(0));
        }
        assert_eq!(
            s.verify_section_certificate(q, "xy=x", XY, &r.export(b)?, b)?,
            r
        );
    }
    let no_common = Query::compare(Goal::Common, "x/x", "(y-1)/(y-1)");
    let a = s.on_section(no_common, "xy=x", XY, b)?;
    assert_eq!(a.conclusion().status(), Status::Unknown);
    let t = s.on_section(Query::sign("y-1"), "xy=x", XY, b)?;
    let SectionResult::Real(a) = &t.conclusion().charts()[1].result else {
        return Err(Error::Invariant("no sign table"));
    };
    assert!(a.signs.is_some());
    Ok(())
}

#[test]
fn nested_splits_produce_disjoint_lifts_and_tied_extrema() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let mut s = Session::default();
    for t in ["x", "y", "z", "w"] {
        for predicate in [format!(r"{t}\ge0"), format!(r"{t}\le3")] {
            s = s.assuming(&predicate, b)?;
        }
    }
    let sys = r"\begin{cases}xy=0\\(x+y-1)z=0\\(x+y+z-2)w=0\end{cases}";
    let vars = &["x", "y", "z", "w"];
    let q = SectionQuery::Bounds("x+y+z+w");
    let r = s.on_section(q, sys, vars, b)?;
    assert_eq!(r.conclusion().charts().len(), 8);
    assert_eq!(integers(r.finite_minimizers(b)?)?, [[0, 0, 0, 0]]);
    let mut maxima = integers(r.finite_maximizers(b)?)?;
    maxima.sort();
    assert_eq!(
        maxima,
        [[0, 1, 1, 3], [0, 2, 0, 3], [1, 0, 1, 3], [2, 0, 0, 3]]
    );
    assert_eq!(
        s.verify_section_certificate(q, sys, vars, &r.export(b)?, b)?,
        r
    );
    Ok(())
}

#[test]
fn attainment_and_a_finite_limit_can_coexist_for_the_same_bound() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default().assuming(r"y\ge1", b)?;
    let q = SectionQuery::Bounds("x^2+y^2");
    let r = s.on_section(q, "xy=x", XY, b)?;
    assert_eq!(integers(r.finite_minimizers(b)?)?, [[0, 1]]);
    assert!(integers(r.finite_maximizers(b)?)?.is_empty());
    let SectionConclusion::Union(data) = r.conclusion() else {
        return Err(Error::Invariant("missing branches"));
    };
    let Some(SectionBounds::Nonempty {
        infimum:
            SectionBound::Finite {
                attained,
                charts,
                attaining_charts,
                ..
            },
        supremum: SectionBound::Unbounded,
    }) = &data.bounds
    else {
        return Err(Error::Invariant("missing endpoints"));
    };
    assert!(*attained);
    assert_eq!(charts.as_ref(), &[0, 1]);
    assert_eq!(attaining_charts.as_ref(), &[1]);
    let flat = s.on_section(SectionQuery::Bounds("x^2"), "xy=x", XY, b)?;
    assert!(flat.finite_minimizers(b)?.is_none());
    Ok(())
}

#[test]
fn prior_original_equations_and_poles_control_the_branch_set() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default();
    for sys in [
        r"\begin{cases}(x-1)(y-x)=0\\z=1/(x-1)\end{cases}",
        r"\begin{cases}(x-1)(y-x)=0\\x=2\\z=x^2\end{cases}",
    ] {
        let r = s.on_section(Query::solve("x=1"), sys, &["x", "y", "z"], b)?;
        assert_eq!(r.conclusion().charts().len(), 1);
        assert!(integers(r.finite_solutions(b)?)?.is_empty());
    }
    let many = r"\begin{cases}xy=0\\yz=0\end{cases}";
    assert!(
        s.on_section(Query::sign("1"), many, &["x", "y", "z"], b)
            .is_err()
    );
    Ok(())
}

#[test]
fn algebraic_ties_across_distinct_parameters_preserve_attainment() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default();
    let roots = s
        .run(Query::solve("x^2=8"), b)?
        .finite_solutions(b)?
        .ok_or(Error::Invariant("no isolated roots"))?;
    let s = s
        .assuming(r"x\ge0", b)?
        .assuming(r"x\le1", b)?
        .assuming(r"y\ge0", b)?
        .assuming(r"y\le2(1+x)", b)?
        .assuming(r"y^2\ne2", b)?;
    let system = r"(x^2-x)y=0";
    // The local variable t=y/(1+x) ranges from zero to two on either
    // vertical. Its objective 6t-t³ peaks at sqrt(2), which only the
    // second vertical can still reach.
    let q = SectionQuery::Bounds("6y/(1+x)-(y/(1+x))^3");
    let r = s.on_section(q, system, XY, b)?;
    let SectionConclusion::Union(data) = r.conclusion() else {
        return Err(Error::Invariant("missing cover"));
    };
    let Some(SectionBounds::Nonempty {
        supremum:
            SectionBound::Finite {
                charts,
                attaining_charts,
                ..
            },
        ..
    }) = &data.bounds
    else {
        return Err(Error::Invariant("missing supremum"));
    };
    assert_eq!(charts.as_ref(), &[1, 2]);
    assert_eq!(attaining_charts.as_ref(), &[2]);
    let maxima = r
        .finite_maximizers(b)?
        .ok_or(Error::Invariant("infinite optimizers"))?;
    assert_eq!(maxima.len(), 1);
    assert_eq!(integer(&maxima[0][0]), Some(1));
    assert!(maxima[0][1].try_cmp(&roots[1], b)?.is_eq());
    assert!(r.finite_minimizers(b)?.is_none());
    let open = s.assuming(r"y^2\ne8", b)?;
    let limit = open.on_section(q, system, XY, b)?;
    assert!(integers(limit.finite_maximizers(b)?)?.is_empty());
    assert_eq!(
        open.verify_section_certificate(q, system, XY, &limit.export(b)?, b)?,
        limit
    );
    Ok(())
}
