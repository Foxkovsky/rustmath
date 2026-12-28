//! Products in the next coordinate are certified even when expanded.
use super::{
    Budget, Error, Limits, Query, Rational, Result, SectionQuery, Session, Status, XY, integer,
    integers,
};
use rustmath::Goal;

#[test]
fn the_two_lines_share_one_origin_in_expanded_and_factored_forms() -> Result<()> {
    for sys in ["y^2=x^2", "(y-x)(y+x)=0", "(y-x)^3(y+x)=0"] {
        let s = Session::default();
        let b = &mut Budget::new(Limits::BATCH);
        let q = Query::solve("x=0");
        let r = s.on_section(q, sys, XY, b)?;
        assert_eq!(r.conclusion().charts().len(), 2);
        assert_eq!(integers(r.finite_solutions(b)?)?, [[0, 0]]);
        let zero = Rational::zero().into();
        assert!(r.lift_on(0, &zero, b)?.is_some());
        assert!(r.lift_on(1, &zero, b)?.is_none());
        assert_eq!(
            s.verify_section_certificate(q, sys, XY, &r.export(b)?, b)?,
            r
        );
        let q = Query::compare(Goal::Strict, "y", "x");
        let tuple = s.on_section(q, sys, XY, b)?;
        assert_eq!(tuple.conclusion().status(), Status::Disproved);
        let z = tuple
            .counterexample_point(b)?
            .ok_or(Error::Invariant("no point"))?;
        assert_ne!(integer(&z[0]), integer(&z[1]));
        let q = Query::solve("x=1");
        let mut v = integers(s.on_section(q, sys, XY, b)?.finite_solutions(b)?)?;
        v.sort();
        assert_eq!(v, [[1, -1], [1, 1]]);
    }
    Ok(())
}

#[test]
fn independent_holes_in_source_and_lifted_coordinates_keep_other_branches() -> Result<()> {
    let s = Session::default();
    let b = &mut Budget::new(Limits::BATCH);
    for sys in [
        "(xy-1)(y-2)/(x-1)=0",
        "(x y^2-2xy-y+2)/(x-1)=0",
        "(xy-1)(y-2)(x-1)/(x-1)=0",
    ] {
        let r = s.on_section(Query::solve("x=0"), sys, XY, b)?;
        assert_eq!(integers(r.finite_solutions(b)?)?, [[0, 2]]);
        let r = s.on_section(Query::solve("x=1"), sys, XY, b)?;
        assert!(integers(r.finite_solutions(b)?)?.is_empty());
        let r = s.on_section(Query::solve("y=x+1"), sys, XY, b)?;
        assert_eq!(r.finite_solutions(b)?.map(|v| v.len()), Some(2));
    }
    Ok(())
}

#[test]
fn products_may_both_create_and_consume_an_exceptional_line() -> Result<()> {
    let s = Session::default();
    let b = &mut Budget::new(Limits::BATCH);
    let xy = "x y^2=x^3";
    let r = s.on_section(Query::solve("y=1"), xy, XY, b)?;
    assert_eq!(r.conclusion().charts().len(), 3);
    let mut pts = integers(r.finite_solutions(b)?)?;
    pts.sort();
    assert_eq!(pts, [[-1, 1], [0, 1], [1, 1]]);
    let q = Query::solve("x^2+y^2+z^2=1");
    let sys = r"\begin{cases}y^2=x^2\\xz=0\end{cases}";
    let t = s.on_section(q, sys, &["x", "y", "z"], b)?;
    assert_eq!(t.conclusion().charts().len(), 3);
    assert_eq!(t.finite_solutions(b)?.map(|v| v.len()), Some(6));
    let sys = r"\begin{cases}xy=0\\z^2=(x+y)^2\end{cases}";
    let t = s.on_section(Query::solve("z=1"), sys, &["x", "y", "z"], b)?;
    let mut pts = integers(t.finite_solutions(b)?)?;
    pts.sort();
    assert_eq!(pts, [[-1, 0, 1], [0, -1, 1], [0, 1, 1], [1, 0, 1]]);
    Ok(())
}

#[test]
fn verify_all_tied_optimizers_in_the_original_coordinate_order() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default().assuming(r"x^2\le4", b)?;
    let q = SectionQuery::Bounds("y^2");
    let sys = "y^2=x^2";
    let r = s.on_section(q, sys, XY, b)?;
    let mut pts = integers(r.finite_maximizers(b)?)?;
    pts.sort();
    assert_eq!(pts, [[-2, -2], [-2, 2], [2, -2], [2, 2]]);
    assert_eq!(integers(r.finite_minimizers(b)?)?, [[0, 0]]);
    assert_eq!(
        s.verify_section_certificate(q, sys, XY, &r.export(b)?, b)?,
        r
    );
    Ok(())
}

#[test]
fn retry_after_a_nonlinear_residual_and_keep_unsplit_cases_open() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default();
    let q = Query::solve("y=0");
    let r = s.on_section(q, "x^2=(y^2-1)^2", XY, b)?;
    assert_eq!(r.conclusion().charts()[0].coordinate, "y");
    let mut pts = integers(r.finite_solutions(b)?)?;
    pts.sort();
    assert_eq!(pts, [[-1, 0], [1, 0]]);
    for sys in [
        "(y-1)(y^2+x^2-1)=0",
        "(x^2-2)(y^2-x^2)=0",
        "(x^2-y^2)/(x-y)=0",
        "(x-y)^0(y^2-x^2)=0",
    ] {
        assert!(
            matches!(s.on_section(q, sys, XY, b), Err(Error::Unsupported(_))),
            "{sys}"
        );
    }
    Ok(())
}

#[test]
fn two_products_and_a_rank_drop_give_nine_distinct_maximizers() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let mut s = Session::default();
    for (name, cap) in [("x", 3), ("y", 5), ("z", 9), ("w", 10)] {
        s = s
            .assuming(&format!(r"{name}\ge0"), b)?
            .assuming(&format!(r"{name}\le{cap}"), b)?;
    }
    let system =
        r"\begin{cases}x\cdot(y-x-1)(y-x-2)=0\\(x+y-3)(z-x-y)(z-x-y-1)=0\\(x+y+z-9)w=0\end{cases}";
    let vars = &["x", "y", "z", "w"];
    let goal = SectionQuery::Bounds("x+y+z+w");
    let a = s.on_section(goal, system, vars, b)?;
    assert_eq!(a.conclusion().charts().len(), 18);
    let points = a
        .finite_maximizers(b)?
        .ok_or(Error::Invariant("no finite maximum"))?;
    assert_eq!(points.len(), 9);
    assert_eq!(integers(a.finite_minimizers(b)?)?, [[0, 0, 0, 0]]);
    for point in points {
        assert_eq!(integer(&point[3]), Some(10));
    }
    assert_eq!(
        s.verify_section_certificate(goal, system, vars, &a.export(b)?, b)?,
        a
    );
    for hole in [r"x+y\ne4", r"x+y\ne3", r"2(x+y)\ne9"] {
        s = s.assuming(hole, b)?;
    }
    let r = s.on_section(goal, system, vars, b)?;
    assert_eq!(integers(r.finite_maximizers(b)?)?, [[3, 5, 9, 0]]);
    Ok(())
}

#[test]
fn a_large_degree_cannot_bypass_the_request_budget() {
    let b = &mut Budget::new(Limits {
        bytes: 512_000,
        ..Limits::BATCH
    });
    let q = Query::solve("y=1");
    let r = Session::default().on_section(q, "y^{1000000000}=x^{1000000000}", XY, b);
    assert!(matches!(r, Err(Error::Resource(_))));
}
