//! Checked real-line order for exponential expressions, rational functions of
//! a primitive exponential base, homogeneous exponential sums, variable-base
//! exponentials, and mixed factored products/quotients.
use rustmath::{Query, Result, Session, Status};

const REAL: &str = r"\mathbb{R}";
const EMPTY: &str = r"\varnothing";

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
fn single_base_non_affine_and_polynomial_exponentials() -> Result<()> {
    solves(&[
        (r"2^{x^2-5}>4^{x-1}", REAL, r"(-\infty,-1) \cup (3,\infty)"),
        (
            r"2^{x^2-5}-4^{x-1}>0",
            REAL,
            r"(-\infty,-1) \cup (3,\infty)",
        ),
        (
            r"2^{x^2-3}>4^{x-1}",
            REAL,
            r"(-\infty,1-\sqrt{2}) \cup (1+\sqrt{2},\infty)",
        ),
        (r"2^{x^2}\cdot 4^x=8", REAL, r"\{-3,1\}"),
        (r"(1/2)^x<4", REAL, r"(-2,\infty)"),
        (
            r"4^x-5\cdot 2^x+4\ge 0",
            REAL,
            r"(-\infty,0] \cup [2,\infty)",
        ),
        (r"2^{2x+1}-5\cdot 2^x+2=0", REAL, r"\{-1,1\}"),
        (r"4^{x+1/2}-3\cdot 2^{x+1}+4=0", REAL, r"\{0,1\}"),
        (r"2^{x+1/2}-2^{x-1/2}=2", REAL, r"\{\frac{3}{2}\}"),
        (r"2^x\le 0", REAL, EMPTY),
        (r"4^x-2^x+1>0", REAL, REAL),
        (r"(2^x-2)^2>0", REAL, r"(-\infty,1) \cup (1,\infty)"),
        (r"(2^x-2)^2\le 0", REAL, r"\{1\}"),
        (r"(2^x)^{1000}>0", REAL, REAL),
        (r"2^x\cdot 3^x=36", REAL, r"\{2\}"),
    ])
}

#[test]
fn rational_homogeneous_and_algebraic_exponent_exponentials() -> Result<()> {
    solves(&[
        (
            r"\frac{4^x-4}{2^x-2}=4",
            r"(-\infty,1) \cup (1,\infty)",
            EMPTY,
        ),
        (
            r"\frac{3}{2^x-2}\le\frac{2}{2^x-4}",
            r"(-\infty,1) \cup (1,2) \cup (2,\infty)",
            r"(-\infty,1) \cup (2,3]",
        ),
        (
            r"2\cdot 9^x-5\cdot 6^x+3\cdot 4^x>0",
            REAL,
            r"(-\infty,0) \cup (1,\infty)",
        ),
        (r"8^x-12^x+18^x-27^x=0", REAL, r"\{0\}"),
        (
            r"4^{\sqrt{x+1}}-5\cdot 2^{\sqrt{x+1}}+4\le 0",
            r"[-1,\infty)",
            r"[-1,3]",
        ),
        (
            r"2^{\sqrt{x+1}+1}-2^{\sqrt{x+1}}=2",
            r"[-1,\infty)",
            r"\{0\}",
        ),
        (r"2^{|x-1|}>4", REAL, r"(-\infty,-1) \cup (3,\infty)"),
        (
            r"3^{1/(x-2)}\ge 9",
            r"(-\infty,2) \cup (2,\infty)",
            r"(2,\frac{5}{2}]",
        ),
    ])
}

#[test]
fn roots_of_exponentials_and_domain_counterexamples() -> Result<()> {
    solves(&[
        (
            r"1^{1/x}=1",
            r"(-\infty,0) \cup (0,\infty)",
            r"(-\infty,0) \cup (0,\infty)",
        ),
        (r"1^{\sqrt{x}}=1", r"[0,\infty)", r"[0,\infty)"),
        (r"(2^x-2^x)^0=1", EMPTY, EMPTY),
        (
            r"(2^x-2)^0=1",
            r"(-\infty,1) \cup (1,\infty)",
            r"(-\infty,1) \cup (1,\infty)",
        ),
        (r"\sqrt{4^x}=8", REAL, r"\{3\}"),
        (r"\sqrt[3]{8^x}=4", REAL, r"\{2\}"),
        (r"(2^{x+1})^{1/2}=4", REAL, r"\{3\}"),
        (r"(2^x)^{x-1}=4", REAL, r"\{-1,2\}"),
        // Regression tests from independent review and archive:
        (r"\frac{2^{x^2}}{6^{x^2}}-\frac{2^x}{6^x}>0", REAL, r"(0,1)"),
        (
            r"2^{\frac{x^2-1}{x-1}}+2^{x+1}=8",
            r"(-\infty,1) \cup (1,\infty)",
            EMPTY,
        ),
        (
            r"2^{\frac{x^2-1}{x-1}}(2^{x+1}+1)=6",
            r"(-\infty,1) \cup (1,\infty)",
            r"\{0\}",
        ),
        (r"4^x-2^x=56", REAL, r"\{3\}"),
        (r"2^{2x+1}-1<2^{x+1}-1", REAL, r"(-\infty,0)"),
        (r"7^{-x}-3\cdot 7^{1+x}>4", REAL, r"(-\infty,-1)"),
        (r"5^x-3^{x+1}>2(5^{x-1}-3^{x-2})", REAL, r"(3,\infty)"),
        (r"10^{1+x^2}-10^{1-x^2}=99", REAL, r"\{-1,1\}"),
        (
            r"((((x-1)(2^x-4))^2)^2)^2>0",
            REAL,
            r"(-\infty,1) \cup (1,2) \cup (2,\infty)",
        ),
        (r"x^x=1", r"(0,\infty)", r"\{1\}"),
        (r"x^{2x}=1", r"(0,\infty)", r"\{1\}"),
    ])?;
    let s = Session::default();
    for unsupported in [r"(-2)^x=4", r"(-2)^{2x}=4", r"0^x=0"] {
        let b = &mut s.budget();
        assert!(
            s.solve(unsupported, b).is_err(),
            "ambiguous non-positive base power must decline fail-closed: {unsupported}"
        );
    }
    Ok(())
}

#[test]
fn mixed_factored_and_transcendental_declines_fail_closed() -> Result<()> {
    solves(&[
        (r"(x^2-4)(2^x-8)\le 0", REAL, r"(-\infty,-2] \cup [2,3]"),
        (
            r"\frac{2^x-4}{x-1}\ge 0",
            r"(-\infty,1) \cup (1,\infty)",
            r"(-\infty,1) \cup [2,\infty)",
        ),
        (r"(2^x-4)(3^x-9)\ge 0", REAL, REAL),
        (r"x^2\cdot 3^x-3^{x+1}\le 0", REAL, r"[-\sqrt{3},\sqrt{3}]"),
        (r"x^2\cdot 3^x\le 3^{x+1}", REAL, r"[-\sqrt{3},\sqrt{3}]"),
        (
            r"\frac{x^2-1}{x-1}\cdot 2^x-2^{x+1}=0",
            r"(-\infty,1) \cup (1,\infty)",
            EMPTY,
        ),
    ])?;
    let s = Session::default();
    for unsupported in [
        r"4^{x+1/2}-3\cdot 2^{x+1}+2=0",
        r"2^{2x}-5\cdot 2^x+6=0",
        r"\frac{2^x-3}{2^x-3}=1",
        r"2^{x+1/2}+2^x=3",
        r"2^x+3^x=5",
        r"\sqrt{5}\cdot 4^x\le \sqrt{2}\cdot 9^x",
        r"(x\cdot 2^x)^3-x\cdot 2^x=0",
    ] {
        let b = &mut s.budget();
        assert!(
            s.solve(unsupported, b).is_err(),
            "transcendental root must decline fail-closed: {unsupported}"
        );
    }
    Ok(())
}

#[test]
fn factored_const_power_ratios_and_domain_holes() -> Result<()> {
    solves(&[
        (
            r"\sqrt{3}\cdot 4^x\le \sqrt{2}\cdot 9^x",
            REAL,
            r"[\frac{1}{4},\infty)",
        ),
        (
            r"\sqrt{3}\cdot 4^x-\sqrt{2}\cdot 9^x\le 0",
            REAL,
            r"[\frac{1}{4},\infty)",
        ),
        (r"-\sqrt{3}\cdot 4^x\le \sqrt{2}\cdot 9^x", REAL, REAL),
        (
            r"3\cdot\sqrt{3}\cdot 4^x\le 2\cdot\sqrt{2}\cdot 9^x",
            REAL,
            r"[\frac{3}{4},\infty)",
        ),
        (r"\sqrt{2}\cdot 2^x=8", REAL, r"\{\frac{5}{2}\}"),
        (r"2^x=\sqrt{8}", REAL, r"\{\frac{3}{2}\}"),
        (
            r"\sqrt{3}\cdot 4^{1/x}\le \sqrt{2}\cdot 9^{1/x}",
            r"(-\infty,0) \cup (0,\infty)",
            r"(0,4]",
        ),
        (
            r"3\cdot(x\cdot 2^x)-6\cdot(x\cdot 2^x)>0",
            REAL,
            r"(-\infty,0)",
        ),
        (
            r"\sqrt{x}\cdot 2^x-\sqrt{x}\cdot 2^x\le 0",
            r"[0,\infty)",
            r"[0,\infty)",
        ),
        (
            r"2^x-2^{\frac{x^2-x}{x-1}}\le 0",
            r"(-\infty,1) \cup (1,\infty)",
            r"(-\infty,1) \cup (1,\infty)",
        ),
        (
            r"2^{\frac{1}{x-1}}\cdot 2^{-\frac{1}{x-1}}-2^x\le 0",
            r"(-\infty,1) \cup (1,\infty)",
            r"[0,1) \cup (1,\infty)",
        ),
        (r"\sqrt{2}\cdot 2^x-2^{x+1/2}=0", REAL, REAL),
        (
            r"(2^{x+1/2}\cdot 2^{-x+1/2}-2^x)+2^{x-1}\le 0",
            REAL,
            r"[2,\infty)",
        ),
        (
            r"\frac{1}{\sqrt[5]{32}}\cdot 2^{2x}>2^{x+3}",
            REAL,
            r"(4,\infty)",
        ),
    ])?;
    Ok(())
}

#[test]
fn tampered_exponential_certificates_are_rejected() -> Result<()> {
    let s = Session::default();
    let cases = [
        (r"2^x-4>0", "\"2\"", "\"3\""),
        (r"\frac{4^x-4}{2^x-2}=4", "\"1\"", "\"5\""),
        (
            r"(2^x-2^x)^0=1",
            "\"left\":\"undefined\"",
            "\"left\":\"true\"",
        ),
        (r"2\cdot 9^x-5\cdot 6^x+3\cdot 4^x>0", "\"1\"", "\"2\""),
    ];
    for (expr, needle, replacement) in cases {
        let b = &mut s.budget();
        let checked = s.solve(expr, b)?;
        let wire = checked.export(b)?;
        let tampered = wire.replacen(needle, replacement, 1);
        assert_ne!(tampered, wire, "test must actually mutate witness: {expr}");
        let q = Query::solve(&checked.statement().left);
        assert!(
            s.verify_certificate(q, &tampered, b).is_err(),
            "tampered witness must be rejected: {expr}"
        );
    }
    Ok(())
}

#[test]
fn fractional_power_roots_in_exponential_polynomials_and_radicals() -> Result<()> {
    solves(&[
        (r"(4^x-2)(2^x-4)\le 0", REAL, r"[\frac{1}{2},2]"),
        (r"(4^x-2)^2\le 0", REAL, r"\{\frac{1}{2}\}"),
        (
            r"(8^x-2)(4^x-8)(2^x-\frac{1}{2})=0",
            REAL,
            r"\{-1,\frac{1}{3},\frac{3}{2}\}",
        ),
        (r"(4^x-\frac{1}{8})(2^x-1)<0", REAL, r"(-\frac{3}{2},0)"),
        (r"16^x-4\le 0", REAL, r"(-\infty,\frac{1}{2}]"),
        (
            r"\frac{4^x-2}{(4^x-2)(2^x-4)}<0",
            r"(-\infty,\frac{1}{2}) \cup (\frac{1}{2},2) \cup (2,\infty)",
            r"(-\infty,\frac{1}{2}) \cup (\frac{1}{2},2)",
        ),
        (
            r"\sqrt{4^x-2}\cdot (x-2)\le 0",
            r"[\frac{1}{2},\infty)",
            r"[\frac{1}{2},2]",
        ),
        (
            r"\sqrt{4^x-2}\cdot (2^x-4)\le 0",
            r"[\frac{1}{2},\infty)",
            r"[\frac{1}{2},2]",
        ),
        (r"|4^x-2|\le 2", REAL, r"(-\infty,1]"),
    ])?;
    let s = Session::default();
    let b = &mut s.budget();
    let checked = s.solve(r"(4^x-2)(2^x-4)\le 0", b)?;
    let wire = checked.export(b)?;
    let tampered = wire.replacen("\"1/2\"", "\"1/3\"", 1);
    assert_ne!(tampered, wire);
    assert!(
        s.verify_certificate(Query::solve(&checked.statement().left), &tampered, b)
            .is_err()
    );
    for bad in [r"(4^x-3)(2^x-4)=0", r"(8^x-3)(2^x-1)\le 0", r"4^x+2^x-3=0"] {
        assert!(s.solve(bad, &mut s.budget()).is_err(), "{bad}");
    }
    Ok(())
}
