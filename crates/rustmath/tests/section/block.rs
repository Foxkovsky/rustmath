//! Joint elimination of several coordinates over one real parameter.
use super::{Budget, Error, Limits, Query, Result, Session, Status, integers};
use rustmath::CheckedSection;

const TXY: &[&str] = &["t", "x", "y"];
const PENCIL: &str = r"\begin{cases}t x+y=1\\x+t y=1\end{cases}";

fn points(c: &CheckedSection, b: &mut Budget) -> Result<Vec<Vec<i64>>> {
    let mut points = integers(c.finite_solutions(b)?)?;
    points.sort();
    Ok(points)
}

#[test]
fn canceling_a_common_factor_must_preserve_the_missing_line() -> Result<()> {
    let s = Session::default();
    let b = &mut s.budget();
    let r = s.on_section(Query::solve("x=1"), PENCIL, TXY, b)?;
    assert_eq!(r.conclusion().status(), Status::Certified);
    assert_eq!(points(&r, b)?, [[0, 1, 1], [1, 1, 0]]);
    let proof = r.export(b)?;
    let checked = s.verify_section_certificate(Query::solve("x=1"), PENCIL, TXY, &proof, b)?;
    assert_eq!(checked, r);
    let none = s.on_section(Query::solve("t=-1"), PENCIL, TXY, b)?;
    assert!(points(&none, b)?.is_empty());
    let fiber = s.on_section(Query::solve("t=1"), PENCIL, TXY, b)?;
    assert!(fiber.finite_solutions(b)?.is_none());
    Ok(())
}

#[test]
fn overdetermined_rows_avoid_spurious_singular_points_but_retain_source_poles() -> Result<()> {
    let s = Session::default();
    let b = &mut Budget::new(Limits::BATCH);
    let system = r"\begin{cases}
        x+y=2t \\
        x+y+(t^2-2)(x-y)=2t+\frac{2(t^2-2)}{t-2} \\
        x+y+t\cdot(x-y)=2t+\frac{2t}{t-2}
    \end{cases}";
    let q = Query::solve("(t-1)(t-2)(t-3)=0");
    let r = s.on_section(q, system, TXY, b)?;
    assert_eq!(r.conclusion().charts().len(), 1);
    assert_eq!(points(&r, b)?, [[1, 0, 2], [3, 4, 2]]);
    let roots = s.on_section(Query::solve("t^2=2"), system, TXY, b)?;
    assert_eq!(
        roots
            .finite_solutions(b)?
            .ok_or(Error::Invariant("expected points"))?
            .len(),
        2
    );
    Ok(())
}

#[test]
fn prefix_masks_exclude_a_singular_point_before_solving_the_remaining_block() -> Result<()> {
    let s = Session::default();
    let b = &mut Budget::new(Limits::BATCH);
    let system = r"\begin{cases}z=\frac{1}{t-1}\\t x+y=1\\x+t y=1\end{cases}";
    let r = s.on_section(Query::solve("x=1"), system, &["t", "x", "y", "z"], b)?;
    assert_eq!(points(&r, b)?, [[0, 1, 1, -1]]);
    assert_eq!(r.conclusion().charts().len(), 1);
    Ok(())
}

#[test]
fn each_singular_value_can_have_a_different_free_column() -> Result<()> {
    let s = Session::default();
    let b = &mut Budget::new(Limits::BATCH);
    let system = r"\begin{cases}
        (t+1)(x-t)+t\cdot(y-t^2)+(t-1)(z-1+t)=0\\
        (t+1)(x-t)+2t\cdot(y-t^2)+4(t-1)(z-1+t)=0\\
        (t+1)(x-t)+3t\cdot(y-t^2)+9(t-1)(z-1+t)=0
    \end{cases}";
    let names = &["t", "x", "y", "z"];
    let q = Query::solve("x+y+z=1");
    let r = s.on_section(q, system, names, b)?;
    // The usual sum is 1+t². Each exceptional line intersects this plane once.
    assert_eq!(
        points(&r, b)?,
        [[-1, -2, 1, 2], [0, 0, 0, 1], [1, 1, 1, -1]]
    );
    assert_eq!(r.conclusion().charts().len(), 4);
    let json = r.export(b)?;
    assert_eq!(r, s.verify_section_certificate(q, system, names, &json, b)?);
    Ok(())
}

#[test]
fn a_free_plane_cannot_be_covered_by_a_line() {
    let s = Session::default();
    let b = &mut Budget::new(Limits::BATCH);
    let system = r"\begin{cases}t\cdot(x+y)=0\\t\cdot(x-y)=0\end{cases}";
    assert!(s.on_section(Query::solve("t=0"), system, TXY, b).is_err());
}

#[test]
fn attainment_can_depend_on_just_one_exceptional_line() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default()
        .assuming(r"-4\le t", b)?
        .assuming(r"t\le0", b)?
        .assuming(r"0\le y", b)?
        .assuming(r"y\le2", b)?;
    let q = rustmath::SectionQuery::Bounds("-(x-2)^2");
    let system = r"\begin{cases}x+2y=3\\(t+1)x+(t-1)y=2t\end{cases}";
    let r = s.on_section(q, system, TXY, b)?;
    assert_eq!(integers(r.finite_minimizers(b)?)?, [[-3, -1, 2]]);
    let p = r
        .finite_maximizers(b)?
        .ok_or(Error::Invariant("no isolated optimizer"))?;
    assert_eq!(p.len(), 1);
    assert_eq!(super::integer(&p[0][0]), Some(-3));
    assert_eq!(super::integer(&p[0][1]), Some(2));
    assert_eq!(
        p[0][2].as_rational().map(ToString::to_string).as_deref(),
        Some("1/2")
    );
    let punctured = s.assuming(r"2y\ne1", b)?;
    let r = punctured.on_section(q, system, TXY, b)?;
    assert!(integers(r.finite_maximizers(b)?)?.is_empty());
    assert_eq!(
        r,
        punctured.verify_section_certificate(q, system, TXY, &r.export(b)?, b)?
    );
    Ok(())
}

#[test]
fn only_a_zero_of_one_minor_can_satisfy_an_extra_row() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default();
    let system = r"\begin{cases}x+2y=1\\t x+(t-1)y=t\\x+(t+4)y=2\end{cases}";
    let r = s.on_section(Query::solve("x+2y=1"), system, TXY, b)?;
    assert_eq!(points(&r, b)?, [[-1, -1, 1]]);
    let consistent = system.replace("y=2", "y=1");
    let r = s.on_section(Query::solve("(t+1)(t+2)=0"), &consistent, TXY, b)?;
    assert_eq!(points(&r, b)?, [[-2, 1, 0], [-1, 1, 0]]);
    Ok(())
}

#[test]
fn a_lost_solution_with_a_valid_sibling_at_the_same_projection() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default()
        .assuming(r"u\le4", b)?
        .assuming(r"x\ge0", b)?
        .assuming(r"x\le1", b)?;
    let system = r"\begin{cases}u=t^2\\x+y=2\\(t+1)x+(3-t)y=4\end{cases}";
    let q = Query::compare(rustmath::Goal::Solutions, r"x\cdot(x-1)=0", "x=1");
    let names = &["u", "t", "x", "y"];
    let result = s.on_section(q, system, names, b)?;
    let witness = result
        .counterexample_point(b)?
        .ok_or(Error::Invariant("no counterexample"))?;
    assert_eq!(integers(Some(vec![witness]))?, [[1, 1, 0, 2]]);
    assert_eq!(result.conclusion().status(), Status::Disproved);
    Ok(())
}

#[test]
fn product_branches_keep_their_own_poles_and_block_fibers() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default();
    let system = r"\begin{cases}
       (z-t)(t-z^2)=0\\ w=2/(z-1)\\
       (t-1)u+v-u-z=0\\(t-1)u-v+u+z=0
    \end{cases}";
    let q = Query::solve("u=1");
    let names = &["t", "z", "w", "u", "v"];
    let result = s.on_section(q, system, names, b)?;
    assert_eq!(points(&result, b)?, [[1, -1, -1, 1, 0]]);
    assert_eq!(
        s.verify_section_certificate(q, system, names, &result.export(b)?, b)?,
        result
    );
    let nested = r"\begin{cases}
        t z=0\\(z-1)u+v-u-z=t\\(z-1)u-v+u+z=t
    \end{cases}";
    let result = s.on_section(q, nested, &["t", "z", "u", "v"], b)?;
    assert_eq!(points(&result, b)?, [[-1, 0, 1, 1], [0, 1, 1, 2]]);
    Ok(())
}
