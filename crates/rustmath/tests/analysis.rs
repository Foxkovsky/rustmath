use rustmath::{
    AnalysisConclusion, Direction::*, Error, Infinity::*, Result, Session, Status, Variation,
};

fn check(source: &str, assumptions: &[&str]) -> Result<AnalysisConclusion> {
    let mut s = Session::default();
    let b = &mut s.budget();
    for a in assumptions {
        s = s.assuming(a, b)?;
    }
    let v = s.analyze(source, b)?;
    let wire = v.export(b)?;
    let expanded = &v.statement().left;
    assert_eq!(v, s.verify_analysis_certificate(expanded, &wire, b)?);
    assert!(s.verify_analysis_certificate("x+499", &wire, b).is_err());
    Ok(v.conclusion().clone())
}

fn intervals(a: &AnalysisConclusion) -> Vec<(rustmath::Direction, &str)> {
    a.variation
        .iter()
        .map(
            |Variation {
                 direction,
                 interval,
             }| (*direction, interval.as_str()),
        )
        .collect()
}

#[test]
fn separate_poles_holes_and_exclusions_by_premise() -> Result<()> {
    let empty = r"\varnothing";
    let c = check("1/(1/x)", &[])?;
    assert_eq!(c.intrinsic_holes, r"\{0\}");
    assert_eq!(c.intrinsic_poles, empty);
    assert_eq!(
        intervals(&c),
        [(Increasing, r"(-\infty,0)"), (Increasing, r"(0,\infty)")]
    );
    let plain = check("x", &[r"x\ne0"])?;
    assert_eq!(plain.domain, c.domain);
    assert_eq!(plain.intrinsic_holes, empty);
    assert_eq!(plain.intrinsic_domain, r"\mathbb{R}");
    let pole = check("x/x^2", &[])?;
    assert_eq!(pole.intrinsic_poles, r"\{0\}");
    assert_eq!(pole.intrinsic_holes, empty);
    let mut list = pole.vertical_asymptotes.iter();
    let item = list.next().ok_or(Error::Invariant("no pole"))?;
    assert_eq!((item.left, item.right), (Some(Negative), Some(Positive)));
    assert!(list.next().is_none());
    let right = check("1/x^2", &["x>0"])?;
    assert_eq!(
        (
            right.vertical_asymptotes[0].left,
            right.vertical_asymptotes[0].right
        ),
        (None, Some(Positive))
    );
    let far = check("1/x", &[r"x\ge1"])?;
    assert!(far.vertical_asymptotes.is_empty());
    assert_eq!(far.strict_local_maxima, r"\{1\}");
    Ok(())
}

#[test]
fn zero_derivative_need_not_indicate_a_turn() -> Result<()> {
    let c = check("x^3", &[])?;
    assert_eq!(c.derivative_signs.zero, r"\{0\}");
    assert_eq!(intervals(&c), [(Increasing, r"\mathbb{R}")]);
    assert_eq!(c.strict_local_minima, r"\varnothing");
    assert_eq!(c.strict_local_maxima, r"\varnothing");
    let r = check("x^3/x", &[])?;
    assert_eq!(r.derivative_signs.zero, r"\varnothing");
    assert_eq!(r.strict_local_minima, r"\varnothing");
    let flat = check("0/x", &[])?;
    assert_eq!(flat.derivative_signs.zero, flat.domain);
    assert_eq!(flat.strict_local_maxima, r"\varnothing");
    assert_eq!(
        intervals(&flat),
        [(Constant, r"(-\infty,0)"), (Constant, r"(0,\infty)")]
    );
    Ok(())
}

#[test]
fn turning_points_belong_to_both_pieces_even_under_boundaries() -> Result<()> {
    let c = check("x+1/x", &[])?;
    assert_eq!(c.derivative_signs.zero, r"\{-1,1\}");
    assert_eq!(c.strict_local_maxima, r"\{-1\}");
    assert_eq!(c.strict_local_minima, r"\{1\}");
    assert_eq!(
        intervals(&c),
        [
            (Increasing, r"(-\infty,-1]"),
            (Decreasing, "[-1,0)"),
            (Decreasing, "(0,1]"),
            (Increasing, r"[1,\infty)")
        ]
    );
    let tail = c
        .end_behavior
        .ok_or(Error::Invariant("missing polynomial part"))?;
    assert!(tail.negative_tail && tail.positive_tail && !tail.exact);
    assert_eq!(tail.polynomial, "x");
    let h = check("x+1/x", &[r"-2\le x\le 2"])?;
    assert_eq!(h.strict_local_minima, r"\{-2,1\}");
    assert_eq!(h.strict_local_maxima, r"\{-1,2\}");
    assert!(h.end_behavior.is_none());
    let point = check("x", &["x=1"])?;
    assert_eq!(point.isolated_points, r"\{1\}");
    assert!(point.variation.is_empty());
    assert_eq!(point.strict_local_maxima, r"\varnothing");
    assert_eq!(point.strict_local_minima, r"\varnothing");
    Ok(())
}

#[test]
fn inconsistent_premises_and_nowhere_defined_functions_are_distinct() -> Result<()> {
    let c = check("1/(x-x)+1/x", &[])?;
    assert_eq!(c.domain, r"\varnothing");
    assert_eq!(c.intrinsic_domain, c.domain);
    assert_eq!(c.intrinsic_holes, c.domain);
    assert!(c.variation.is_empty() && c.end_behavior.is_none());
    assert_eq!(c.status, Status::Certified);
    let h = check("x", &["x>0", "x<0"])?;
    assert_eq!(h.status, Status::Unknown);
    assert_eq!(h.reason, Some("inconsistent_assumptions"));
    let s = Session::default();
    for expr in [r"\sqrt{x}", r"\sqrt{x}^2", r"\lvert x\rvert", "x=y"] {
        assert!(s.analyze(expr, &mut s.budget()).is_err());
    }
    Ok(())
}

#[test]
fn irrational_boundaries_and_negative_leading_terms() -> Result<()> {
    let a = check("-x^3+6x", &[])?;
    assert_eq!(a.strict_local_minima, r"\{-\sqrt{2}\}");
    assert_eq!(a.strict_local_maxima, r"\{\sqrt{2}\}");
    let k = a
        .end_behavior
        .ok_or(Error::Invariant("missing end behavior"))?;
    assert!(k.exact && k.degree == 3);
    let b = check("1/(x^2-2)", &[])?;
    assert_eq!(b.intrinsic_poles, r"\{-\sqrt{2},\sqrt{2}\}");
    assert_eq!(b.strict_local_maxima, r"\{0\}");
    Ok(())
}
