//! A parameter change belongs to one component. Other choices still
//! use their own poles, exclusions and continuation order.
use super::{
    Budget, Error, Limits, Query, Rational, Result, SectionQuery, Session, Status, XY, integer,
    integers,
};
use rustmath::Goal;

const PAIR: &str = "(y-x^2)(x-y^2)=0";

#[test]
fn the_two_parabolas_have_two_shared_points_and_opposite_extrema() -> Result<()> {
    for system in [PAIR, "x y-x^3-y^3+x^2 y^2=0", "(y-x^2)^2(x-y^2)^2=0"] {
        let b = &mut Budget::new(Limits::BATCH);
        let mut s = Session::default();
        for p in [r"x\ge0", r"x\le1", r"y\ge0", r"y\le1"] {
            s = s.assuming(p, b)?;
        }
        let q = Query::solve("x=y");
        let roots = s.on_section(q, system, XY, b)?;
        assert_eq!(roots.conclusion().status(), Status::Certified);
        let charts = roots.conclusion().charts();
        assert_eq!(charts.len(), 2);
        assert_eq!(charts[0].coordinate, "x");
        assert_eq!(charts[1].coordinate, "y");
        assert_eq!(integers(roots.finite_solutions(b)?)?, [[0, 0], [1, 1]]);
        for t in [Rational::zero(), Rational::one()] {
            let at = t.into();
            assert!(roots.lift_on(0, &at, b)?.is_some());
            assert!(roots.lift_on(1, &at, b)?.is_none());
        }
        let q = SectionQuery::Bounds("x-y");
        let r = s.on_section(q, system, XY, b)?;
        let p = Rational::ratio(1, 2)?;
        let h = Rational::ratio(1, 4)?;
        for (points, want) in [
            (r.finite_maximizers(b)?, [&p, &h]),
            (r.finite_minimizers(b)?, [&h, &p]),
        ] {
            let points = points.ok_or(Error::Invariant("no finite optimizers"))?;
            assert_eq!(points.len(), 1);
            let have = points[0]
                .iter()
                .map(super::ExactReal::as_rational)
                .collect::<Vec<_>>();
            assert_eq!(have, want.map(Some));
        }
        assert_eq!(
            s.verify_section_certificate(q, system, XY, &r.export(b)?, b)?,
            r
        );
    }
    Ok(())
}

#[test]
fn a_pole_belongs_to_its_own_component_and_a_source_hole_to_every_component() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default();
    let sys = "(xy-1)(x-y^2)=0";
    let at_zero = s.on_section(Query::solve("x=0"), sys, XY, b)?;
    assert_eq!(integers(at_zero.finite_solutions(b)?)?, [[0, 0]]);
    let q = Query::compare(Goal::Strict, "xy", "1");
    let r = s.on_section(q, sys, XY, b)?;
    assert_eq!(r.conclusion().status(), Status::Disproved);
    let p = r
        .counterexample_point(b)?
        .ok_or(Error::Invariant("no point"))?;
    assert_eq!(p.len(), 2);
    // x=1 maps to y=±1 on the reversed component. The crossing
    // removes y=1 only. The original pole must remove y=−1 too.
    let sys = r"\frac{(x-1)(xy-1)(x-y^2)}{x-1}=0";
    let r = s.on_section(Query::solve("x=1"), sys, XY, b)?;
    assert!(integers(r.finite_solutions(b)?)?.is_empty());
    assert!(r.lift_on(1, &Rational::from(-1).into(), b)?.is_none());
    Ok(())
}

#[test]
fn an_earlier_definition_and_its_hole_follow_the_new_axis() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default();
    let sys = r"\begin{cases}z=(x^2-1)/(x-1)\\(y-x^2)(x-y^2)=0\end{cases}";
    let vars = &["x", "z", "y"];
    let q = Query::solve("z=2");
    let r = s.on_section(q, sys, vars, b)?;
    assert!(integers(r.finite_solutions(b)?)?.is_empty());
    let r = s.on_section(Query::solve("z=5"), sys, vars, b)?;
    let mut pts = integers(r.finite_solutions(b)?)?;
    pts.sort();
    assert_eq!(pts, [[4, 5, -2], [4, 5, 2], [4, 5, 16]]);
    let z = r
        .lift_on(1, &Rational::from(2).into(), b)?
        .ok_or(Error::Invariant("lost branch"))?;
    assert_eq!(integer(&z[1]), Some(5));
    Ok(())
}

#[test]
fn a_vertical_turn_and_an_axis_reversal_can_follow_one_another() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default();
    let sys = r"\begin{cases}xz=0\\(y-z^2)(z-y^2)=0\end{cases}";
    let vars = &["x", "z", "y"];
    let q = Query::solve("x+z=4");
    let r = s.on_section(q, sys, vars, b)?;
    let mut pts = integers(r.finite_solutions(b)?)?;
    pts.sort();
    assert_eq!(pts, [[0, 4, -2], [0, 4, 2], [0, 4, 16], [4, 0, 0]]);
    assert_eq!(
        s.verify_section_certificate(q, sys, vars, &r.export(b)?, b)?,
        r
    );
    let sys = r"\begin{cases}(y-x^2)(x-y^2)=0\\(y-4)z=0\end{cases}";
    let q = Query::solve("z=1");
    let r = s.on_section(q, sys, vars, b)?;
    // y=4 at x=±2 on the direct graph and at x=16 on the reverse graph.
    let mut pts = integers(r.finite_solutions(b)?)?;
    pts.sort();
    assert_eq!(pts, [[-2, 1, 4], [2, 1, 4], [16, 1, 4]]);
    Ok(())
}

const CHAIN: &str = r"\begin{cases}(y-x^2)(x-y^2)=0\\(z-y^2)(y-z^2)=0\end{cases}";

#[test]
fn two_composed_changes_of_axis_preserve_common_owners_and_signs() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default();
    let vars = &["x", "y", "z"];
    for (j, a) in [(0, vec![0]), (1, vec![-1, 1]), (4, vec![-2, 2, 16])] {
        let q = format!("y={j}");
        let query = Query::solve(&q);
        let r = s.on_section(query, CHAIN, vars, b)?;
        let mut points = integers(r.finite_solutions(b)?)?;
        points.sort();
        let mut expected = Vec::new();
        for &x in &a {
            for &z in &a {
                expected.push(vec![x, j, z]);
            }
        }
        assert_eq!(points, expected);
        assert_eq!(
            s.verify_section_certificate(query, CHAIN, vars, &r.export(b)?, b)?,
            r
        );
    }
    let r = s.on_section(Query::solve("x=16"), CHAIN, vars, b)?;
    let mut pts = integers(r.finite_solutions(b)?)?;
    pts.sort();
    assert_eq!(
        pts,
        [
            [16, -4, 16],
            [16, 4, -2],
            [16, 4, 2],
            [16, 4, 16],
            [16, 256, -16],
            [16, 256, 16],
            [16, 256, 65536]
        ]
    );
    let r = s.on_section(Query::solve("x=z"), CHAIN, vars, b)?;
    assert!(r.finite_solutions(b)?.is_none());
    let r = s.on_section(Query::solve("x+y+z=0"), CHAIN, vars, b)?;
    assert_eq!(r.finite_solutions(b)?.map(|v| v.len()), Some(5));
    Ok(())
}

#[test]
fn every_preimage_of_an_excluded_earlier_value_is_missing() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default();
    let sys = r"\begin{cases}u=(x-1)/(x-1)\\(y-x^2)(x-y^2)=0\\(z-y^2)(y-z^2)=0\end{cases}";
    let vars = &["x", "u", "y", "z"];
    let r = s.on_section(Query::solve("x=1"), sys, vars, b)?;
    assert!(integers(r.finite_solutions(b)?)?.is_empty());
    let r = s.on_section(Query::solve("y=1"), sys, vars, b)?;
    let mut v = integers(r.finite_solutions(b)?)?;
    v.sort();
    assert_eq!(v, [[-1, 1, 1, -1], [-1, 1, 1, 1]]);
    Ok(())
}

#[test]
fn earlier_free_fibers_are_not_split_again_in_new_coordinates() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default();
    let vars = &["x", "u", "y"];
    // At x=4 every u is allowed. Only the free fiber owns these
    // solutions, even after the second coordinate change.
    let sys = r"\begin{cases}(x-4)(u-1)=0\\(y-x^2)(x-y^2)=0\end{cases}";
    let r = s.on_section(Query::solve("x=4"), sys, vars, b)?;
    assert!(r.finite_solutions(b)?.is_none());
    let r = s.on_section(Query::solve("u=7"), sys, vars, b)?;
    let mut pts = integers(r.finite_solutions(b)?)?;
    pts.sort();
    assert_eq!(pts, [[4, 7, -2], [4, 7, 2], [4, 7, 16]]);
    // At x=2 two components have irrational constant y=±√2 with
    // arbitrary u. Rational maps cannot represent those components.
    let sys = r"\begin{cases}(x-2)(u-1)=0\\(y-x^2)(x-y^2)=0\end{cases}";
    assert!(matches!(
        s.on_section(Query::solve("x=2"), sys, vars, b),
        Err(Error::Unsupported(_))
    ));
    Ok(())
}

#[test]
fn a_pure_reverse_product_can_become_available_after_substitution() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default();
    for vars in [&["x", "z", "y"], &["y", "z", "x"]] {
        for (sys, expected) in [
            (
                r"\begin{cases}z=x^2\\z+x=x^2+y^2\end{cases}",
                vec![[4, 16, 2]],
            ),
            (
                r"\begin{cases}z=x^2\\z-(2y^2+1)x+y^4+y^2=0\end{cases}",
                vec![[4, 16, 2], [5, 25, 2]],
            ),
        ] {
            let q = Query::solve("y=2");
            let r = s.on_section(q, sys, vars, b)?;
            let mut v = integers(r.finite_solutions(b)?)?;
            if vars[0] == "y" {
                for p in &mut v {
                    p.swap(0, 2);
                }
            }
            v.sort();
            assert_eq!(v, expected);
            assert_eq!(
                s.verify_section_certificate(q, sys, vars, &r.export(b)?, b)?,
                r
            );
        }
    }
    Ok(())
}
