use rustmath::{
    Bound, Bounds, Budget, Error, ExactReal, Goal, Interpretation, Limits, LinearSpace, Profile,
    Query, Rational, Result, SectionQuery, SectionResult, Session, Status, Timing,
};

const XY: &[&str] = &["x", "y"];
const LINE: &str = "x+y=1";

fn integer(x: &ExactReal) -> Option<i64> {
    x.as_rational()?.integer()
}

fn integers(xs: Option<Vec<Vec<ExactReal>>>) -> Result<Vec<Vec<i64>>> {
    xs.ok_or(Error::Invariant("infinite set"))?
        .into_iter()
        .map(|row| {
            row.iter()
                .map(|x| integer(x).ok_or(Error::Invariant("expected integers")))
                .collect()
        })
        .collect()
}

#[test]
fn the_extrema_of_a_segment_are_original_points_and_a_deleted_vertex_is_a_limit() -> Result<()> {
    let b = &mut Budget::default();
    let s = Session::default()
        .assuming(r"x\ge0", b)?
        .assuming(r"y\ge0", b)?
        .assuming(r"x\ne y", b)?;
    let q = SectionQuery::Bounds("xy");
    let r = s.on_section(q, LINE, XY, b)?;
    assert_eq!(r.conclusion().status(), Status::Certified);
    assert_eq!(r.conclusion().single()?.coordinate, "y");
    assert_eq!(integers(r.finite_minimizers(b)?)?, [vec![1, 0], vec![0, 1]]);
    assert!(integers(r.finite_maximizers(b)?)?.is_empty());
    let SectionResult::Bounds(bounds) = &r.conclusion().single()?.result else {
        return Err(Error::Invariant("expected bounds"));
    };
    let Bounds::Nonempty {
        supremum:
            Bound::Finite {
                value,
                attained,
                optimizers,
                ..
            },
        ..
    } = &bounds.result
    else {
        return Err(Error::Invariant("expected a finite supremum"));
    };
    assert_eq!(value, r"\frac{1}{4}");
    assert!(!attained);
    assert_eq!(optimizers, r"\varnothing");
    Ok(())
}

#[test]
fn replay_binds_the_original_affine_space_premises_and_question() -> Result<()> {
    let b = &mut Budget::default();
    let s = Session::default()
        .assuming(r"x\ge0", b)?
        .assuming(r"y\ge0", b)?
        .assuming(r"x\ne y", b)?;
    let q = SectionQuery::Bounds("xy");
    let r = s.on_section(q, LINE, XY, b)?;
    let wire = r.export(b)?;
    let claim = r.statement();
    assert_eq!(
        s.verify_section_certificate(
            SectionQuery::Bounds(&claim.left),
            &claim.section,
            XY,
            &wire,
            b
        )?,
        r
    );
    let bare = Session::default();
    assert!(
        bare.verify_section_certificate(q, LINE, XY, &wire, b)
            .is_err()
    );
    assert!(
        s.verify_section_certificate(q, LINE, &["y", "x"], &wire, b)
            .is_err()
    );
    assert!(
        s.verify_section_certificate(q, "x+y=2", XY, &wire, b)
            .is_err()
    );
    assert!(
        s.verify_section_certificate(SectionQuery::Bounds("x+y"), LINE, XY, &wire, b)
            .is_err()
    );
    assert!(
        s.verify_section_certificate(Query::sign("xy"), LINE, XY, &wire, b)
            .is_err()
    );
    assert!(s.verify_bounds_certificate("y(1-y)", &wire, b).is_err());
    Ok(())
}

#[test]
fn lifted_algebraic_solutions_follow_the_selected_coordinate_in_both_orders() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default();
    for names in [XY, &["y", "x"]] {
        let q = Query::solve("xy=-2");
        let r = s.on_section(q, "x+y=0", names, b)?;
        let points = r
            .finite_solutions(b)?
            .ok_or(Error::Invariant("expected two points"))?;
        assert_eq!(points.len(), 2);
        for (i, p) in points.iter().enumerate() {
            let [x, y] = p.as_slice() else {
                return Err(Error::Invariant("wrong dimension"));
            };
            assert_eq!(x.try_cmp(&Rational::zero().into(), b)?.is_gt(), i == 0);
            let minus = s
                .evaluate_at("-x", x, b)?
                .value(b)?
                .ok_or(Error::Invariant("missing negation"))?;
            assert!(y.try_cmp(&minus, b)?.is_eq());
            let square = s
                .evaluate_at("x^2", x, b)?
                .value(b)?
                .ok_or(Error::Invariant("missing square"))?;
            assert_eq!(integer(&square), Some(2));
        }
        let wire = r.export(b)?;
        assert_eq!(
            s.verify_section_certificate(q, "x+y=0", names, &wire, b)?,
            r
        );
    }
    Ok(())
}

#[test]
fn original_denominator_holes_give_a_full_witness_and_directional_differences() -> Result<()> {
    let s = Session::default();
    let b = &mut s.budget();
    let hole = r"\frac{x^2}{x}=0";
    for (goal, left, right, expected) in [
        (Goal::Strict, "x=0", hole, Status::Disproved),
        (Goal::Common, "x=0", hole, Status::Certified),
        (Goal::Solutions, "x=0", hole, Status::Disproved),
        (Goal::Implies, "x=0", hole, Status::Disproved),
        (Goal::Implies, hole, "x=0", Status::Certified),
    ] {
        let r = s.on_section(Query::compare(goal, left, right), LINE, XY, b)?;
        assert_eq!(r.conclusion().status(), expected);
        if expected == Status::Disproved {
            let v = r
                .counterexample_point(b)?
                .ok_or(Error::Invariant("missing point"))?;
            assert_eq!(
                v.iter().map(integer).collect::<Vec<_>>(),
                [Some(0), Some(1)]
            );
        } else {
            assert!(r.counterexample_point(b)?.is_none());
        }
    }
    let q = Query::compare(Goal::Strict, "(x^3-2)/(x^3-2)", "1");
    let r = s.on_section(q, "x+y=0", XY, b)?;
    let v = r
        .counterexample_point(b)?
        .ok_or(Error::Invariant("missing algebraic witness"))?;
    for (p, n) in v.iter().zip([2, -2]) {
        let cube = s
            .evaluate_at("x^3", p, b)?
            .value(b)?
            .ok_or(Error::Invariant("missing cube"))?;
        assert_eq!(integer(&cube), Some(n));
    }
    Ok(())
}

#[test]
fn a_point_a_contradiction_and_an_empty_expression_have_distinct_meanings() -> Result<()> {
    let s = Session::default();
    let b = &mut s.budget();
    let point = r"\begin{cases}x=3\\y=4\end{cases}";
    let q = SectionQuery::Bounds("x/x");
    let r = s.on_section(q, point, XY, b)?;
    assert_eq!(integers(r.finite_minimizers(b)?)?, [vec![3, 4]]);
    assert_eq!(integers(r.finite_maximizers(b)?)?, [vec![3, 4]]);
    assert!(r.lift(&Rational::from(4).into(), b)?.is_none());
    let impossible = r"\begin{cases}x+y=1\\x+y=2\end{cases}";
    let r = s.on_section(Query::solve("x=y"), impossible, XY, b)?;
    assert_eq!(
        r.conclusion().single()?.space,
        rustmath::SectionSpace::Linear(LinearSpace::Empty)
    );
    assert!(integers(r.finite_solutions(b)?)?.is_empty());
    assert_eq!(
        s.on_section(Query::compare(Goal::Strict, "x", "y"), impossible, XY, b)?
            .conclusion()
            .status(),
        Status::Unknown
    );
    let r = s.on_section(SectionQuery::Bounds("1/(x+y-1)"), LINE, XY, b)?;
    assert_eq!(r.conclusion().status(), Status::Certified);
    let SectionResult::Bounds(bound) = &r.conclusion().single()?.result else {
        return Err(Error::Invariant("missing bounds"));
    };
    assert_eq!(bound.result, Bounds::Empty);
    assert_eq!(bound.reason, None);
    let r = s.assuming("x+y>2", b)?.on_section(q, LINE, XY, b)?;
    assert_eq!(r.conclusion().status(), Status::Unknown);
    Ok(())
}

#[test]
fn strict_arguments_survive_projection_and_expanded_claims_need_no_session_program() -> Result<()> {
    let s = Session::new(Interpretation::Programmable, Profile::Interactive);
    let b = &mut s.budget();
    let f = s.define("f(z)", "3", Timing::Captured, b)?;
    let r = f.on_section(Query::solve("f(1/x)=3"), LINE, XY, b)?;
    let SectionResult::Real(a) = &r.conclusion().single()?.result else {
        return Err(Error::Invariant("missing solution"));
    };
    assert_eq!(a.solutions.as_ref(), Some(&a.domain));
    assert_ne!(a.domain, r"\mathbb{R}");
    assert!(r.finite_solutions(b)?.is_none());
    let c = r.statement();
    assert_eq!(
        s.verify_section_certificate(Query::solve(&c.left), &c.section, XY, &r.export(b)?, b)?,
        r
    );
    Ok(())
}

#[test]
fn no_coordinate_is_inferred_or_arbitrarily_fixed_in_a_higher_dimensional_space() -> Result<()> {
    let s = Session::default();
    let b = &mut s.budget();
    let q = Query::solve("xy=0");
    assert!(s.on_section(q, "x+y+z=1", &["x", "y", "z"], b).is_err());
    assert!(s.on_section(q, "x+y+z=1", XY, b).is_err());
    assert!(s.on_section(q, LINE, &["x", "x"], b).is_err());
    assert!(s.on_section(q, "xy=1", &["x", "y", "z"], b).is_err());
    assert!(
        s.on_section(Query::derivative("xy", "y"), LINE, XY, b)
            .is_err()
    );
    assert!(s.assuming("z>0", b)?.on_section(q, LINE, XY, b).is_err());
    assert!(s.for_variable("x", b)?.on_section(q, LINE, XY, b).is_err());
    Ok(())
}

#[test]
fn the_negative_slope_of_a_small_coordinate_preserves_the_correct_branch() -> Result<()> {
    // (x,y,z) = (u,1-u,2+u)/100. Only u = +sqrt(2) is admissible.
    let line = r"\begin{cases}100x+100y=1\\100z-100x=2\end{cases}";
    let question = SectionQuery::Bounds("(10000x^2-2)^2");
    let plain = Session::default();
    for vs in [
        ["x", "y", "z"],
        ["x", "z", "y"],
        ["y", "z", "x"],
        ["y", "x", "z"],
        ["z", "x", "y"],
        ["z", "y", "x"],
    ] {
        let b = &mut Budget::new(Limits::BATCH);
        let s = plain
            .assuming(r"50x\ge-1", b)?
            .assuming(r"50x\le1", b)?
            .assuming("y<0", b)?;
        let r = s.on_section(question, line, &vs, b)?;
        let rows = r
            .finite_minimizers(b)?
            .ok_or(Error::Invariant("infinite set"))?;
        let [point] = rows.as_slice() else {
            return Err(Error::Invariant("expected one minimum"));
        };
        assert_eq!(point.len(), 3);
        for (k, v) in vs.iter().zip(point) {
            let from_coordinate = match *k {
                "x" => "(100x)^2",
                "y" => "(1-100x)^2",
                _ => "(100x-2)^2",
            };
            let u2 = plain
                .evaluate_at(from_coordinate, v, b)?
                .value(b)?
                .ok_or(Error::Invariant("lost algebraic coordinate"))?;
            assert_eq!(integer(&u2), Some(2));
            let threshold = if *k == "z" { "1/50" } else { "0" };
            let delta = plain
                .evaluate_at(&format!("x-{threshold}"), v, b)?
                .value(b)?
                .ok_or(Error::Invariant("lost algebraic sign"))?;
            assert_eq!(
                delta.try_cmp(&Rational::zero().into(), b)?.is_gt(),
                *k != "y"
            );
        }
        let hole = SectionQuery::Bounds("(10000x^2-2)^3/(10000x^2-2)");
        let r = s.on_section(hole, line, &vs, b)?;
        assert!(integers(r.finite_minimizers(b)?)?.is_empty());
    }
    Ok(())
}

#[path = "section/graph.rs"]
mod graph;

#[path = "section/pivot.rs"]
mod pivot;

#[path = "section/cover.rs"]
mod cover;

#[path = "section/products.rs"]
mod products;

#[path = "section/reverse.rs"]
mod reverse;

#[path = "section/block.rs"]
mod block;

#[path = "section/plane.rs"]
mod plane;
