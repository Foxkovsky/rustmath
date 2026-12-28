//! Exact order and original domains in arithmetic with several real radicals.
use super::*;

#[test]
fn signed_sums_and_conjugates_keep_only_the_selected_roots() -> Result<()> {
    solves(&[
        (r"\sqrt{x}+\sqrt{x+3}=1", r"[0,\infty)", EMPTY),
        (r"\sqrt{x}+\sqrt{x+3}=3", r"[0,\infty)", r"\{1\}"),
        (r"\sqrt{x+1}+\sqrt{3-x}\ge 2", "[-1,3]", "[-1,3]"),
        (r"\sqrt{x+1}+\sqrt{3-x}=2", "[-1,3]", r"\{-1,3\}"),
        (r"\sqrt{x}+\sqrt{x+3}<\sqrt{2x+7}", r"[0,\infty)", "[0,1)"),
        (r"-\sqrt{x}+\sqrt{x+3}\le 1", r"[0,\infty)", r"[1,\infty)"),
    ])
}

#[test]
fn formal_dependence_and_shared_zeros_do_not_break_order() -> Result<()> {
    solves(&[
        (r"2\sqrt{x}+\sqrt{4x}=0", r"[0,\infty)", r"\{0\}"),
        (
            r"\sqrt{x^2(x+2)}-x\sqrt{x+2}=0",
            r"[-2,\infty)",
            r"\{-2\} \cup [0,\infty)",
        ),
        (r"\sqrt{x}\sqrt{x-1}\ge 0", r"[1,\infty)", r"[1,\infty)"),
        (r"|x+1|+|x-1|=2", REAL, "[-1,1]"),
        (r"(x-1)(\sqrt{(x^3-2)^2}+1)\ge0", REAL, r"[1,\infty)"),
    ])
}

#[test]
fn a_zero_denominator_is_excluded_before_any_cancellation() -> Result<()> {
    solves(&[
        (
            r"\frac{x-1}{\sqrt{x}-1}=\sqrt{x}+1",
            r"[0,1) \cup (1,\infty)",
            r"[0,1) \cup (1,\infty)",
        ),
        (r"\frac{1}{\sqrt{x^2}+x}>0", r"(0,\infty)", r"(0,\infty)"),
        (r"\frac{1}{\sqrt{x^2}-x}<0", r"(-\infty,0)", EMPTY),
        (
            r"\frac{\sqrt{x}-1}{1-\sqrt{x}}=-1",
            r"[0,1) \cup (1,\infty)",
            r"[0,1) \cup (1,\infty)",
        ),
        (
            r"\sqrt{\frac{x-1}{x+1}}-1>0",
            r"(-\infty,-1) \cup [1,\infty)",
            r"(-\infty,-1)",
        ),
        (r"\sqrt{\frac{1}{\sqrt{x}-1}}-1=0", r"(1,\infty)", r"\{4\}"),
    ])
}

#[test]
fn nested_radicals_retain_inner_and_outer_conditions() -> Result<()> {
    solves(&[
        (r"\sqrt{2+\sqrt{x}}-\sqrt{x}>0", r"[0,\infty)", "[0,4)"),
        (r"\sqrt{2-\sqrt{x}}-\sqrt{x}=0", "[0,4]", r"\{1\}"),
        (r"\sqrt{(\sqrt{x^2}-1)^2}-1=0", REAL, r"\{-2,0,2\}"),
        (r"|\sqrt{x}-2|+\sqrt{x}=2", r"[0,\infty)", "[0,4]"),
        (
            r"(\sqrt{x}-2)^0=1",
            r"[0,4) \cup (4,\infty)",
            r"[0,4) \cup (4,\infty)",
        ),
        (
            r"(\sqrt{x}-2)^{-2}<1",
            r"[0,4) \cup (4,\infty)",
            r"[0,1) \cup (9,\infty)",
        ),
        (r"x^{3/2}+\sqrt{x}=10", r"[0,\infty)", r"\{4\}"),
    ])
}

#[test]
fn strict_domain_and_sign_queries_check_the_same_original_terms() -> Result<()> {
    let s = Session::default();
    let b = &mut s.budget();
    let l = r"\frac{(\sqrt{x}-1)(\sqrt{x}+1)}{\sqrt{x}-1}";
    let r = r"\sqrt{x}+1";
    assert_eq!(
        s.check_equivalence(l, r, b)?.conclusion().status,
        Status::Disproved
    );
    let common = s.run(Query::compare(Goal::Common, l, r), b)?;
    assert_eq!(common.conclusion().status, Status::Certified);
    let evidence = common.export(b)?;
    assert!(
        s.verify_certificate(Query::compare(Goal::Strict, l, r), &evidence, b)
            .is_err()
    );
    let sign = s.run(Query::sign(r"1-\sqrt{x}-\sqrt{x+3}"), b)?;
    let sets = sign
        .conclusion()
        .signs
        .as_ref()
        .ok_or(Error::Invalid("missing signs"))?;
    assert_eq!(sets.negative, r"[0,\infty)");
    assert_eq!(sets.zero, EMPTY);
    assert_eq!(sets.positive, EMPTY);
    Ok(())
}

#[test]
fn section_replays_with_the_constrained_variable_on_either_radical() -> Result<()> {
    let s = Session::default();
    let b = &mut s.budget();
    let query = Query::solve(r"\sqrt{y}+\sqrt{y+3}=3");
    let checked = s.on_section(query, "y=x^2", &["x", "y"], b)?;
    let solutions = checked
        .finite_solutions(b)?
        .ok_or(Error::Invalid("missing finite list"))?;
    assert_eq!(solutions.len(), 2);
    let wire = checked.export(b)?;
    assert_eq!(
        s.verify_section_certificate(query, "y=x^2", &["x", "y"], &wire, b)?,
        checked
    );
    Ok(())
}

#[test]
fn repeated_radicals_share_algebra_and_retain_denominator_orientation() -> Result<()> {
    solves(&[
        (
            r"\frac{\sqrt{x}-2}{\sqrt{x}+4}=\frac{\sqrt{x}+1}{\sqrt{x}+13}",
            r"[0,\infty)",
            r"\{25\}",
        ),
        (
            r"\frac{\sqrt{x}-2}{\sqrt{x}+2}=\frac{2\sqrt{x}-5}{2\sqrt{x}-1}",
            r"[0,\frac{1}{4}) \cup (\frac{1}{4},\infty)",
            r"\{9\}",
        ),
        (r"|\frac{1}{x}|+\sqrt{1}=2", PUNCTURED, r"\{-1,1\}"),
        (
            r"\sqrt{\frac{x^2-4}{x-2}}-\sqrt{x+2}=0",
            r"[-2,2) \cup (2,\infty)",
            r"[-2,2) \cup (2,\infty)",
        ),
        (r"\sqrt{x}+\sqrt{x+3}+\sqrt{x}=4", r"[0,\infty)", r"\{1\}"),
    ])
}

#[test]
fn nested_sized_bars_agree_with_the_intended_absolute_values() -> Result<()> {
    solves(&[
        (
            r"\left|x^2-3\left|x\right|+1\right|=1",
            REAL,
            r"\{-3,-2,-1,0,1,2,3\}",
        ),
        (r"\left|x^2-3|x|+1\right|=1", REAL, r"\{-3,-2,-1,0,1,2,3\}"),
    ])
}
