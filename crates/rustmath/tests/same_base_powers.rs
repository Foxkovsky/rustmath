//! General rational functions of fractional powers of a single rational base,
//! covering mixed indices, reciprocals, Mobius/polynomial plain terms, domain
//! preservation, promotion to quadratic towers, limits, and tampered proofs.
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
fn mixed_fractional_powers_and_reciprocals_on_one_base() -> Result<()> {
    solves(&[
        (r"x^{1/2}+x^{1/3}=2", r"[0,\infty)", r"\{1\}"),
        (r"\sqrt[4]{x+1}+\sqrt{x+1}=6", r"[-1,\infty)", r"\{15\}"),
        (
            r"x^{2/3}-3x^{1/3}+2\ge 0",
            REAL,
            r"(-\infty,1] \cup [8,\infty)",
        ),
        (r"\sqrt[5]{x}-\sqrt[3]{x}=0", REAL, r"\{-1,0,1\}"),
        (
            r"\sqrt{\frac{3x-2}{3}}+\sqrt{\frac{3}{3x-2}}=4",
            r"(\frac{2}{3},\infty)",
            r"\{\frac{23}{3}-\sqrt{48},\frac{23}{3}+\sqrt{48}\}",
        ),
        (r"x^{-1/2}+x^{-1/3}=2", r"(0,\infty)", r"\{1\}"),
        (r"\sqrt[3]{-x}+\sqrt{x}=0", r"[0,\infty)", r"\{0,1\}"),
    ])
}

#[test]
fn mobius_and_polynomial_plain_terms_combine_with_roots() -> Result<()> {
    let s = Session::default();
    let b = &mut s.budget();
    // x + cbrt(2x + 1) = 2 has a unique irrational real root near 0.625...
    let cubic = s.solve(r"x+\sqrt[3]{2x+1}=2", b)?;
    assert_eq!(cubic.conclusion().status, Status::Certified);
    assert_eq!(cubic.conclusion().domain, REAL);
    let pts = cubic.finite_solutions(b)?.unwrap_or_default();
    assert_eq!(pts.len(), 1);
    let wire = cubic.export(b)?;
    assert_eq!(
        s.verify_certificate(Query::solve(&cubic.statement().left), &wire, b)?,
        cubic
    );

    // Exact rational root with affine base: x + cbrt(3x - 2) = 4 => x = 3
    // Wait: 3 + cbrt(7) != 4; pick x = 3 -> 3x-1 = 8, cbrt(8) = 2, 3 + 2 = 5!
    solves(&[
        (r"x+\sqrt[3]{3x-1}=5", REAL, r"\{3\}"),
        (r"x^2+2x+\sqrt[3]{x^2+2x+1}=1", REAL, r"\{-2,0\}"),
    ])?;

    // Non-affine Mobius base: x + sqrt((x+1)/(x-1)) = 3 (domain (-inf,-1] U (1,inf))
    let mob = s.solve(r"x+\sqrt{\frac{x+1}{x-1}}=3", b)?;
    assert_eq!(mob.conclusion().status, Status::Certified);
    let wire = mob.export(b)?;
    assert_eq!(
        s.verify_certificate(Query::solve(&mob.statement().left), &wire, b)?,
        mob
    );
    Ok(())
}

#[test]
fn domain_holes_zero_branch_and_even_multiplicity_are_exact() -> Result<()> {
    solves(&[
        (
            r"\frac{x^{1/3}-1}{x^{1/3}-1}=1",
            r"(-\infty,1) \cup (1,\infty)",
            r"(-\infty,1) \cup (1,\infty)",
        ),
        (
            r"0\cdot\frac{1}{x^{1/3}-1}=0",
            r"(-\infty,1) \cup (1,\infty)",
            r"(-\infty,1) \cup (1,\infty)",
        ),
        (
            r"\frac{1}{\frac{1}{x^{1/3}-1}}=0",
            r"(-\infty,1) \cup (1,\infty)",
            EMPTY,
        ),
        (
            r"(x^{1/3}-1)^0=1",
            r"(-\infty,1) \cup (1,\infty)",
            r"(-\infty,1) \cup (1,\infty)",
        ),
        (r"x\cdot x^{-1/2}=0", r"(0,\infty)", EMPTY),
        (r"(x^{1/3}-1)^2=0", REAL, r"\{1\}"),
        (r"(x^{1/3}-1)^2>0", REAL, r"(-\infty,1) \cup (1,\infty)"),
        (r"|x|^{1/3}+x^{1/3}=0", REAL, r"(-\infty,0]"),
        (r"\sqrt{x}-\sqrt{x}=0", r"[0,\infty)", r"[0,\infty)"),
        (r"\sqrt{x}+2=0", r"[0,\infty)", EMPTY),
        (r"x^{2/3}+x^{1/3}+1=0", REAL, EMPTY),
        (r"\sqrt[3]{1-x}+\sqrt[3]{x-1}=0", REAL, REAL),
    ])
}

#[test]
fn promotes_seamlessly_to_quadratic_tower_and_enforces_index_limits() -> Result<()> {
    solves(&[
        (r"(\sqrt{x}+1)+\sqrt{x+3}=4", r"[0,\infty)", r"\{1\}"),
        (r"x+\sqrt{x^2+1}=2", REAL, r"\{\frac{3}{4}\}"),
        (r"\sqrt{\sqrt{x}+1}=2", r"[0,\infty)", r"\{9\}"),
        (r"\sqrt[3]{2}+\sqrt[3]{2}>2", REAL, REAL),
    ])?;
    let s = Session::default();
    assert!(
        s.solve(r"\sqrt[7]{x}+\sqrt[11]{x}=1", &mut s.budget())
            .is_err(),
        "lcm(7,11)=77 should cleanly exceed the same-base index limit"
    );
    Ok(())
}

#[test]
fn tampered_same_base_certificate_is_rejected() -> Result<()> {
    let s = Session::default();
    let b = &mut s.budget();
    let checked = s.solve(r"x^{1/2}+x^{1/3}=2", b)?;
    let wire = checked.export(b)?;
    // Wrong claim against valid certificate must fail.
    assert!(
        s.verify_certificate(Query::solve(r"x^{1/2}+x^{1/3}=3"), &wire, b)
            .is_err()
    );
    // Tampering a cell state inside the JSON certificate must fail.
    let tampered = wire.replacen("\"true\"", "\"false\"", 1);
    assert_ne!(tampered, wire);
    assert!(
        s.verify_certificate(Query::solve(&checked.statement().left), &tampered, b)
            .is_err()
    );
    Ok(())
}

#[test]
fn reviewer_counterexamples_preserve_denominators_domains_and_logs() -> Result<()> {
    solves(&[
        // Division must retain rhs.den from an embedded Mobius fraction.
        (
            r"\frac{1}{\frac{x}{x-2}+x^{1/3}-x^{1/3}}=1",
            r"(-\infty,0) \cup (0,2) \cup (2,\infty)",
            EMPTY,
        ),
        // Zero power and negative integer power must retain br.den.
        (
            r"\left(\frac{x}{x-2}+x^{1/3}-x^{1/3}\right)^0=1",
            r"(-\infty,0) \cup (0,2) \cup (2,\infty)",
            r"(-\infty,0) \cup (0,2) \cup (2,\infty)",
        ),
        (
            r"\left(\frac{x}{x-2}+x^{1/3}-x^{1/3}\right)^{-1}=1",
            r"(-\infty,0) \cup (0,2) \cup (2,\infty)",
            EMPTY,
        ),
        // 0^0 on an open SameBase branch must stay Undefined everywhere.
        (r"(\sqrt{x}-\sqrt{x})^0=1", EMPTY, EMPTY),
        // Promotion of zero SameBase to quadratic tower must retain x >= 0 domain.
        (
            r"(\sqrt{x}-\sqrt{x})+\sqrt{x+3}=\sqrt{x+3}",
            r"[0,\infty)",
            r"[0,\infty)",
        ),
        // Logarithm of a SameBase expression works end-to-end.
        (r"\log_{2}(x^{1/2}+x^{1/3})>1", r"(0,\infty)", r"(1,\infty)"),
        // SameBase compared against a plain rational whose numerator is not in the basis.
        (r"2\sqrt{x+5}=x+2", r"[-5,\infty)", r"\{4\}"),
        (
            r"5\sqrt{1-\frac{1}{x}}>\frac{7x-1}{x}",
            r"(-\infty,0) \cup [1,\infty)",
            r"(-\frac{1}{3},-\frac{1}{8})",
        ),
        // Power-related bases H_2 = c H_1^m (both operand orders, even & odd m).
        (
            r"x\sqrt[3]{x}-4\sqrt[3]{x^2}+4=0",
            REAL,
            r"\{-\sqrt{8},\sqrt{8}\}",
        ),
        (
            r"4\sqrt[3]{x^2}-x\sqrt[3]{x}=4",
            REAL,
            r"\{-\sqrt{8},\sqrt{8}\}",
        ),
        (
            r"\frac{1}{\sqrt[4]{x}+2}+\frac{1}{\sqrt{x}-2\sqrt[4]{x}}=\frac{8}{\sqrt[4]{x^3}-4\sqrt[4]{x}}",
            r"(0,16) \cup (16,\infty)",
            r"\{81\}",
        ),
        // Negative scale c < 0 with even/odd m and negative-power reciprocal pole at x = 0.
        (r"\sqrt[3]{-x^2}+\sqrt[3]{x}=0", REAL, r"\{0,1\}"),
        (r"\sqrt[3]{-x^3}+\sqrt[3]{x}=0", REAL, r"\{-1,0,1\}"),
        (
            r"(x^{-2})^{-1/2}-x^{1/3}=0",
            r"(-\infty,0) \cup (0,\infty)",
            r"\{1\}",
        ),
    ])
}

#[test]
fn perfect_power_base_root_extraction_preserves_domains_and_signs() -> Result<()> {
    solves(&[
        (r"3\sqrt{x}=7-4\sqrt[28]{x^7}", r"[0,\infty)", r"\{1\}"),
        (
            r"5\sqrt{x+1}=6-\sqrt[12]{x^3+3x^2+3x+1}",
            r"[-1,\infty)",
            r"\{0\}",
        ),
        (r"\sqrt[4]{x^2}=\sqrt[6]{x^3}", r"[0,\infty)", r"[0,\infty)"),
        (r"\sqrt[4]{x^2}=2", REAL, r"\{-4,4\}"),
        (r"\sqrt[6]{-x^2}=0", r"\{0\}", r"\{0\}"),
        (
            r"\sqrt[4]{x^{-2}}=2",
            r"(-\infty,0) \cup (0,\infty)",
            r"\{-\frac{1}{4},\frac{1}{4}\}",
        ),
    ])?;
    // Huge exponent denominators must never overflow or panic in SameBase align or power.
    let s = Session::default();
    for expr in [
        r"x^{1/4}-x^{1/1073741825}=0",
        r"(x^{1/4}\cdot x^{3/4})^{1/1073741825}=1",
        r"(x^{1/4})^{1/1073741825}=1",
        r"(x^{1/4}\cdot x^{3/4})^{3/1073741825}=1",
        r"(x^{1/3}\cdot x^{2/3})^{1/1431655766}=1",
    ] {
        let b = &mut s.budget();
        assert!(
            s.solve(expr, b).is_err(),
            "huge denominator must fail closed without panicking: {expr}"
        );
    }
    Ok(())
}
