//! Projection, independent replay and original-coordinate lifting.
use super::{
    Bound, Bounds, Budget, Error, Goal, Limits, Query, Rational, Result, SectionQuery,
    SectionResult, Session, Status, XY, integer, integers,
};
use rustmath::SectionSpace;

const XYZ: &[&str] = &["x", "y", "z"];
const CURVE: &str = r"\begin{cases}y=x^2\\z=(y^2-1)/(y-1)\end{cases}";

#[test]
fn the_system_premises_and_objective_have_distinct_domains() -> Result<()> {
    let b = &mut Budget::default();
    let s = Session::default().assuming(r"x\ge0", b)?;
    let q = Query::sign("1/(y-3)");
    let locus = "y=(x^2-1)/(x-1)";
    let r = s.on_section(q, locus, XY, b)?;
    assert_eq!(r.conclusion().single()?.coordinate, "x");
    assert!(matches!(
        r.conclusion().single()?.space,
        SectionSpace::Graph { .. }
    ));
    let SectionResult::Real(a) = &r.conclusion().single()?.result else {
        return Err(Error::Invariant("expected signs"));
    };
    assert_ne!(
        r.conclusion().single()?.projection_domain,
        r.conclusion().single()?.admissible_domain
    );
    assert_ne!(a.domain, r.conclusion().single()?.admissible_domain);
    for (x, y) in [(-1, Some(0)), (1, None), (2, Some(3))] {
        let p = r.lift(&Rational::from(x).into(), b)?;
        assert_eq!(p.is_some(), y.is_some());
        assert_eq!(p.as_ref().and_then(|v| integer(&v[1])), y);
    }
    let proof = r.export(b)?;
    let claim = r.statement();
    assert_eq!(
        s.verify_section_certificate(Query::sign(&claim.left), &claim.section, XY, &proof, b)?,
        r
    );
    assert!(
        s.verify_section_certificate(q, "y=x+1", XY, &proof, b)
            .is_err()
    );
    Ok(())
}

#[test]
fn strict_holes_affect_every_coordinate_even_when_the_objective_is_constant() -> Result<()> {
    let b = &mut Budget::default();
    let s = Session::default();
    let locus = r"\begin{cases}y=1/x\\z=1/y\\w=(z-1)/(z-1)\end{cases}";
    let vars = &["z", "y", "w", "x"];
    let result = s.on_section(Query::sign("42"), locus, vars, b)?;
    for x in [0, 1] {
        assert!(result.lift(&Rational::from(x).into(), b)?.is_none());
    }
    let q = Query::compare(Goal::Strict, "z", "x");
    assert_eq!(
        s.on_section(q, locus, vars, b)?.conclusion().status(),
        Status::Certified
    );
    let q = Query::compare(Goal::Strict, "z", "x*(x-2)/(x-2)");
    let bad = s.on_section(q, locus, vars, b)?;
    assert_eq!(bad.conclusion().status(), Status::Disproved);
    Ok(())
}

#[test]
fn deleted_values_and_all_ties_are_reported_in_original_coordinates() -> Result<()> {
    let q = SectionQuery::Bounds("z");
    for curve in [CURVE, r"\begin{cases}(y^2-1)/(y-1)=z\\x^2=y\end{cases}"] {
        for order in [["x", "y", "z"], ["z", "x", "y"]] {
            let b = &mut Budget::new(Limits::BATCH);
            let s = Session::default().assuming(r"y\le 4", b)?;
            let r = s.on_section(q, curve, &order, b)?;
            assert_eq!(r.conclusion().single()?.coordinate, "x");
            let point = |x: i64| {
                order
                    .map(|n| match n {
                        "x" => x,
                        "y" => x * x,
                        _ => x * x + 1,
                    })
                    .to_vec()
            };
            assert_eq!(integers(r.finite_minimizers(b)?)?, [point(0)]);
            assert_eq!(integers(r.finite_maximizers(b)?)?, [point(-2), point(2)]);
            assert_eq!(
                s.verify_section_certificate(q, curve, &order, &r.export(b)?, b)?,
                r
            );
            let missing = s.on_section(Query::solve("z=2"), curve, &order, b)?;
            assert!(integers(missing.finite_solutions(b)?)?.is_empty());
        }
    }
    Ok(())
}

#[test]
fn an_algebraic_parameter_lifts_to_exact_dependent_coordinates() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default();
    let r = s.on_section(Query::solve("z=3"), CURVE, XYZ, b)?;
    let points = r
        .finite_solutions(b)?
        .ok_or(Error::Invariant("expected two points"))?;
    assert_eq!(points.len(), 2);
    for (i, p) in points.iter().enumerate() {
        assert_eq!(p[0].try_cmp(&Rational::zero().into(), b)?.is_gt(), i == 1);
        assert!(p[0].as_rational().is_none());
        assert_eq!(integer(&p[1]), Some(2));
        assert_eq!(integer(&p[2]), Some(3));
    }
    let q = Query::compare(Goal::Strict, "(z-3)/(z-3)", "1");
    let bad = s.on_section(q, CURVE, XYZ, b)?;
    let p = bad
        .counterexample_point(b)?
        .ok_or(Error::Invariant("missing counterexample"))?;
    assert_eq!((integer(&p[1]), integer(&p[2])), (Some(2), Some(3)));
    assert_eq!(
        s.on_section(
            Query::compare(Goal::Common, "(z-3)/(z-3)", "1"),
            CURVE,
            XYZ,
            b
        )?
        .conclusion()
        .status(),
        Status::Certified
    );
    Ok(())
}

#[test]
fn a_competing_definition_is_an_equation_including_its_holes() -> Result<()> {
    let b = &mut Budget::default();
    let s = Session::default();
    for (c, count) in [(3, 0), (5, 1)] {
        let expected = vec![vec![2, 3, 3]; count];
        for rows in [
            format!(r"y=x^2-1\\z=y/(x-1)\\z={c}-x"),
            format!(r"z={c}-x\\y=x^2-1\\y/(x-1)=z"),
        ] {
            let curve = format!(r"\begin{{cases}}{rows}\end{{cases}}");
            let r = s.on_section(Query::solve("1=1"), &curve, XYZ, b)?;
            assert_eq!(r.conclusion().status(), Status::Certified);
            assert_eq!(integers(r.finite_solutions(b)?)?, expected);
        }
    }
    Ok(())
}

#[test]
fn the_deleted_vertex_is_an_unattained_bound() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default()
        .assuming("x<2", b)?
        .assuming(r"x\ge0", b)?;
    let section = r"\begin{cases}y=(2-x)/(x+1)\\x=(2-y)/(y+1)\\z=(x-y)^4/(x-y)^2\end{cases}";
    for order in [["x", "y", "z"], ["y", "x", "z"]] {
        let r = s.on_section(SectionQuery::Bounds("z"), section, &order, b)?;
        assert_eq!(r.conclusion().single()?.coordinate, order[0]);
        let SectionResult::Bounds(a) = &r.conclusion().single()?.result else {
            return Err(Error::Invariant("missing range"));
        };
        let Bounds::Nonempty {
            infimum: Bound::Finite {
                value, attained, ..
            },
            ..
        } = &a.result
        else {
            return Err(Error::Invariant("missing infimum"));
        };
        assert_eq!(value, "0");
        assert!(!attained);
        let point = if order[0] == "x" {
            vec![0, 2, 4]
        } else {
            vec![2, 0, 4]
        };
        assert_eq!(integers(r.finite_maximizers(b)?)?, [point]);
        assert!(integers(r.finite_minimizers(b)?)?.is_empty());
    }
    Ok(())
}

#[test]
fn the_agenda_retries_a_different_coordinate_and_keeps_every_row() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default();
    let system = r"\begin{cases}x=yz\\y=x^2\\z=x+1\end{cases}";
    // Starting from y cannot bind z. The residual x=x²(x+1) has three zeros.
    let r = s.on_section(Query::solve("1=1"), system, &["y", "x", "z"], b)?;
    assert_eq!(r.conclusion().single()?.coordinate, "x");
    assert_eq!(r.finite_solutions(b)?.map(|v| v.len()), Some(3));
    for (sys, variables) in [
        (r"\begin{cases}y=1/z\\z=1/y\end{cases}", XYZ),
        ("y^2+x^2=1", XY),
    ] {
        assert!(matches!(
            s.on_section(Query::solve("x=0"), sys, variables, b),
            Err(Error::Unsupported(_))
        ));
    }
    Ok(())
}

#[test]
fn a_long_chain_retains_sharing_after_substitution_and_replay() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default();
    let names = (0..=56).map(|k| format!("x_{{{k}}}")).collect::<Vec<_>>();
    let variables = names.iter().map(String::as_str).collect::<Vec<_>>();
    let mut rows = vec![r"x_1=1/x_0".to_owned()];
    for pair in names[1..].windows(2) {
        rows.push(format!("{}={}+{}", pair[1], pair[0], pair[0]));
    }
    rows.reverse();
    let system = format!(r"\begin{{cases}}{}\end{{cases}}", rows.join(r"\\"));
    let q = Query::solve("x_{56}=36028797018963968");
    let r = s.on_section(q, &system, &variables, b)?;
    let v = integers(r.finite_solutions(b)?)?;
    assert_eq!(v.len(), 1);
    assert_eq!(v[0][0], 1);
    assert_eq!(v[0][56], 1 << 55);
    assert!(r.lift(&Rational::zero().into(), b)?.is_none());
    let proof = r.export(b)?;
    assert_eq!(
        r,
        s.verify_section_certificate(q, &system, &variables, &proof, b)?
    );
    let mut tiny = Budget::new(Limits {
        operations: 100,
        ..Limits::BATCH
    });
    assert!(matches!(
        s.on_section(q, &system, &variables, &mut tiny),
        Err(Error::Resource(_))
    ));
    Ok(())
}

#[test]
fn shared_terms_keep_their_own_masks_and_zero_denominators_exclude_every_point() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default();
    let empty = r"\begin{cases}y=1/(x-2)\\z=y-y\\w=1/z\end{cases}";
    let r = s.on_section(Query::solve("1=1"), empty, &["x", "y", "z", "w"], b)?;
    assert_eq!(r.conclusion().status(), Status::Certified);
    assert!(integers(r.finite_solutions(b)?)?.is_empty());
    let q = Query::compare(Goal::Strict, "1/y-1/y", "0/y^2+0/(x+1)");
    let r = s.on_section(q, "y=(x-1)/(x+2)", XY, b)?;
    assert_eq!(r.conclusion().status(), Status::Disproved);
    let pt = r
        .counterexample_point(b)?
        .ok_or(Error::Invariant("no domain witness"))?;
    assert_eq!(integer(&pt[0]), Some(-1));
    let s = s.assuming("x^2=1", b)?;
    for (goal, status) in [
        (Goal::Strict, Status::Disproved),
        (Goal::Common, Status::Unknown),
    ] {
        let r = s.on_section(Query::compare(goal, "(y-1)/(y-1)", "1"), "y=x^2", XY, b)?;
        assert_eq!(r.conclusion().status(), status);
    }
    Ok(())
}
