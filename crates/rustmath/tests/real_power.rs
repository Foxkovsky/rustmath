//! Exact real rational powers, including nested branches and original poles.
use rustmath::{Error, Goal, Query, Result, Session, Status};

const REAL: &str = r"\mathbb{R}";
const EMPTY: &str = r"\varnothing";
const PUNCTURED: &str = r"(-\infty,0) \cup (0,\infty)";

fn solves(cases: &[(&str, &str, &str)]) -> Result<()> {
    let s = Session::default();
    for &(expr, domain, result) in cases {
        let b = &mut s.budget();
        let checked = s.solve(expr, b).inspect_err(|e| eprintln!("{expr}: {e}"))?;
        let c = checked.conclusion();
        assert_eq!(c.status, Status::Certified, "{expr}");
        assert_eq!(c.domain, domain, "{expr}");
        assert_eq!(c.solutions.as_deref(), Some(result), "{expr}");
        let wire = checked.export(b)?;
        let q = Query::solve(&checked.statement().left);
        assert_eq!(s.verify_certificate(q, &wire, b)?, checked, "{expr}");
    }
    Ok(())
}

#[test]
fn odd_and_even_roots_preserve_signs_and_reduced_exponents() -> Result<()> {
    solves(&[
        (r"\sqrt[3]{x}=-2", REAL, r"\{-8\}"),
        (r"x^{2/6}=-2", REAL, r"\{-8\}"),
        (r"x^{\frac{2}{3}}=4", REAL, r"\{-8,8\}"),
        (r"x^{3/2}=-1", r"[0,\infty)", EMPTY),
        (r"x^{-2/3}=1", PUNCTURED, r"\{-1,1\}"),
        (r"x^{-3/2}=1", r"(0,\infty)", r"\{1\}"),
        (r"\sqrt[5]{x}<-1", REAL, r"(-\infty,-1)"),
        (r"-\sqrt[3]{x}\le -2", REAL, r"[8,\infty)"),
    ])
}

#[test]
fn comparison_boundaries_include_both_signs_and_the_denominator() -> Result<()> {
    solves(&[
        (r"x^{1/3}<x^{1/5}", REAL, r"(-\infty,-1) \cup (0,1)"),
        (r"(x-1)^{2/3}=(2x-4)^{2/3}", REAL, r"\{\frac{5}{3},3\}"),
        (
            r"\sqrt[3]{\frac{x-1}{2x-5}}<\sqrt[3]{\frac{2x-4}{2x-5}}",
            r"(-\infty,\frac{5}{2}) \cup (\frac{5}{2},\infty)",
            r"(-\infty,\frac{5}{2}) \cup (3,\infty)",
        ),
        (r"\sqrt[3]{x^2}=|x|^{2/3}", REAL, REAL),
        (
            r"x^{1000000/3}<x^{2000000/3}",
            REAL,
            r"(-\infty,-1) \cup (1,\infty)",
        ),
        (r"(x^2-1)^{1/3}=x^{2/3}", REAL, EMPTY),
    ])
}

#[test]
fn composition_does_not_restore_invalid_points() -> Result<()> {
    solves(&[
        (r"(\sqrt[4]{x})^4=x", r"[0,\infty)", r"[0,\infty)"),
        (r"(\sqrt[3]{x})^3-x=0", REAL, REAL),
        (r"(\sqrt{x})^0=1", r"(0,\infty)", r"(0,\infty)"),
        (r"(x^{-1/3})^{-3}=x", PUNCTURED, PUNCTURED),
        (r"(x^{2/3})^{3/2}=x", REAL, r"[0,\infty)"),
        (r"\sqrt[6]{x^2}=x^{1/3}", REAL, r"[0,\infty)"),
        (r"\sqrt[3]{\sqrt{x}}=1", r"[0,\infty)", r"\{1\}"),
        (
            r"(\frac{x^2-1}{x-1})^{1/3}=\sqrt[3]{x+1}",
            r"(-\infty,1) \cup (1,\infty)",
            r"(-\infty,1) \cup (1,\infty)",
        ),
    ])
}

#[test]
fn certificate_binds_the_original_power_and_its_domain() -> Result<()> {
    let s = Session::default();
    let b = &mut s.budget();
    let original = r"(\sqrt[4]{x})^4";
    let strict = s.check_equivalence(original, "x", b)?;
    assert_eq!(strict.conclusion().status, Status::Disproved);
    let common = s.run(Query::compare(Goal::Common, original, "x"), b)?;
    assert_eq!(common.conclusion().status, Status::Certified);
    let wire = common.export(b)?;
    assert!(
        s.verify_certificate(
            Query::compare(Goal::Common, r"(\sqrt[3]{x})^3", "x"),
            &wire,
            b
        )
        .is_err()
    );
    let sign = s.run(Query::sign("x^{-1/3}"), b)?;
    let sets = sign
        .conclusion()
        .signs
        .as_ref()
        .ok_or(Error::Invalid("expected a sign partition"))?;
    assert_eq!(sets.positive, r"(0,\infty)");
    assert_eq!(sets.negative, r"(-\infty,0)");
    assert_eq!(sets.zero, EMPTY);
    Ok(())
}

#[test]
fn section_substitution_and_comparison_share_power_semantics() -> Result<()> {
    let s = Session::default();
    let b = &mut s.budget();
    let q = Query::solve(r"\sqrt[3]{y}=4");
    let checked = s.on_section(q, "y=x^2", &["x", "y"], b)?;
    assert_eq!(checked.conclusion().status(), Status::Certified);
    let points = checked
        .finite_solutions(b)?
        .ok_or(Error::Invalid("expected points"))?;
    assert_eq!(points.len(), 2);
    let wire = checked.export(b)?;
    assert_eq!(
        s.verify_section_certificate(q, "y=x^2", &["x", "y"], &wire, b)?,
        checked
    );
    Ok(())
}

#[test]
fn power_domains_do_not_cross_the_rational_calculus_boundary() -> Result<()> {
    let s = Session::default();
    for input in [
        r"\sqrt[0]{x}=0",
        r"\sqrt[-3]{x}=1",
        r"\sqrt[x]{3}=1",
        "x^x=1",
    ] {
        assert!(s.solve(input, &mut s.budget()).is_err(), "{input}");
    }
    assert!(
        s.run(Query::derivative(r"(\sqrt[4]{x})^4", "1"), &mut s.budget())
            .is_err()
    );
    Ok(())
}

#[test]
fn constant_levels_reduce_before_expanding_and_keep_the_sign_of_a_quotient() -> Result<()> {
    solves(&[
        (r"x^{4/3}=4", REAL, r"\{-\sqrt{8},\sqrt{8}\}"),
        (r"x^{7/20}=128", r"[0,\infty)", r"\{1048576\}"),
        (
            r"(2x-1)^{10/3}=32",
            REAL,
            r"\{\frac{1}{2}-\sqrt{2},\frac{1}{2}+\sqrt{2}\}",
        ),
        (r"x^{1000000/3}=1", REAL, r"\{-1,1\}"),
        (r"-1<x^{9999991/3}", REAL, r"(-1,\infty)"),
        (r"\frac{1}{-128}=x^{7/5}", REAL, r"\{-\frac{1}{32}\}"),
        (r"x^{-7/5}=\frac{1}{-128}", PUNCTURED, r"\{-32\}"),
    ])
}

#[test]
fn shared_and_inverse_bases_compare_at_unit_magnitude_with_holes_intact() -> Result<()> {
    solves(&[
        (
            r"(\frac{x+4}{x+2}\frac{x-6}{x-6})^{-14/9}=(\frac{x+4}{x+2})^{4/5}",
            r"(-\infty,-4) \cup (-4,-2) \cup (-2,6) \cup (6,\infty)",
            r"\{-3\}",
        ),
        (
            r"x^{1000000007/3}<x^{1000000009/5}",
            REAL,
            r"(-\infty,-1) \cup (0,1)",
        ),
        (
            r"(-x)^{2000000014/3}>x^{2000000018/5}",
            REAL,
            r"(-\infty,-1) \cup (1,\infty)",
        ),
        (
            r"(\frac{2}{3x})^{4/3}<(3x/2)^{1000000007/5}",
            PUNCTURED,
            r"(\frac{2}{3},\infty)",
        ),
        (r"(\sqrt{x})^{7/5}>x^{9/7}", r"[0,\infty)", r"(0,1)"),
    ])
}

#[path = "real_power/tower.rs"]
mod tower;

#[path = "real_power/logarithm.rs"]
mod logarithm;

#[path = "real_power/log_arithmetic.rs"]
mod log_arithmetic;
