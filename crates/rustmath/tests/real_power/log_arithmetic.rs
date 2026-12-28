//! Checked same-base logarithmic rational arithmetic, commensurate-base sums,
//! algebraic-logarithmic products, and nested logarithmic towers.
use super::*;

#[test]
fn nested_logarithms_preserve_full_domain_chain() -> Result<()> {
    solves(&[
        (r"\log_2(\log_3(\log_2(x)))<0", r"(2,\infty)", "(2,8)"),
        (r"\log_{1/2}(\log_3(x))\ge 0", r"(1,\infty)", "(1,3]"),
        (r"\log_{1/2}(\log_3(x))\le -1", r"(1,\infty)", r"[9,\infty)"),
        (r"\ln(\log_2(x))<0", r"(1,\infty)", "(1,2)"),
        (
            r"\log_x(\log_2(x+1))>0",
            r"(0,1) \cup (1,\infty)",
            r"(0,1) \cup (1,\infty)",
        ),
        (
            r"\log_2(\log_3(x))\le \log_2(\log_3(2x-3))",
            r"(2,\infty)",
            r"[3,\infty)",
        ),
        (
            r"\log_2(|\log_3(x)|)\ge 1",
            r"(0,1) \cup (1,\infty)",
            r"(0,\frac{1}{9}] \cup [9,\infty)",
        ),
        (r"|\log_2(\log_3(x))|\le 1", r"(1,\infty)", r"[\sqrt{3},9]"),
    ])?;

    // Known regression from docs/known-gaps.md: log_2(log_{4/3}(log_2(x))) < 0 => (2, cbrt(16)).
    let s = Session::default();
    let b = &mut s.budget();
    let reg = r"\log_2(\log_{4/3}(\log_2(x)))<0";
    let checked = s.solve(reg, b)?;
    assert_eq!(checked.conclusion().status, Status::Certified);
    assert_eq!(checked.conclusion().domain, r"(2,\infty)");
    let wire = checked.export(b)?;
    assert_eq!(
        s.verify_certificate(Query::solve(&checked.statement().left), &wire, b)?,
        checked
    );
    // Exact boundary check via equation form: unique root x^3 = 16 near 2.5198...
    let eq = s.solve(r"\log_2(\log_{4/3}(\log_2(x)))=0", b)?;
    assert_eq!(eq.conclusion().status, Status::Certified);
    assert_eq!(eq.conclusion().domain, r"(2,\infty)");
    let pts = eq
        .finite_solutions(b)?
        .ok_or(Error::Invalid("expected unique root"))?;
    assert_eq!(pts.len(), 1);
    assert!(pts[0].latex(b)?.contains("16"));
    Ok(())
}

#[test]
fn same_base_log_polynomials_rationals_and_abs() -> Result<()> {
    solves(&[
        (
            r"(\log_2(x))^2-3\log_2(x)+2\ge 0",
            r"(0,\infty)",
            r"(0,2] \cup [4,\infty)",
        ),
        (
            r"\log^2_3(x)-\log_3(x)-2=0",
            r"(0,\infty)",
            r"\{\frac{1}{3},9\}",
        ),
        (r"(\log_2(x))^2+\log_2(x)+1>0", r"(0,\infty)", r"(0,\infty)"),
        (r"\ln^3(x)+\ln(x)\ge 0", r"(0,\infty)", r"[1,\infty)"),
        (
            r"\log_4(x)+\log_x(4)\le \frac{5}{2}",
            r"(0,1) \cup (1,\infty)",
            r"(0,1) \cup [2,16]",
        ),
        (
            r"\log_2(x)+\log_{2x}(4)=2",
            r"(0,\frac{1}{2}) \cup (\frac{1}{2},\infty)",
            r"\{1,2\}",
        ),
        (
            r"\frac{1}{\log_2(x)-1}+\frac{1}{\log_2(x)-2}\le 0",
            r"(0,2) \cup (2,4) \cup (4,\infty)",
            r"(0,2) \cup [\sqrt{8},4)",
        ),
        (
            r"\log_2(4x)\cdot\log_2(x/2)=4",
            r"(0,\infty)",
            r"\{\frac{1}{8},4\}",
        ),
        (r"\log_2(x^2)+\log_2(x)=3", r"(0,\infty)", r"\{2\}"),
        (r"\log_2(x^2)+\log_2(x^4)=6", PUNCTURED, r"\{-2,2\}"),
        (
            r"|\log_2(x)-\frac{1}{2}|\le \frac{3}{2}",
            r"(0,\infty)",
            r"[\frac{1}{2},4]",
        ),
        (r"|(\log_2(x))^2-2|\le 2", r"(0,\infty)", r"[\frac{1}{4},4]"),
        (r"|(\log_2(x))^2-2|<-1", r"(0,\infty)", EMPTY),
        (
            r"\frac{\log_2(x)-1}{(\log_2(x))^2-1}=\frac{1}{\log_2(x)+1}",
            r"(0,\frac{1}{2}) \cup (\frac{1}{2},2) \cup (2,\infty)",
            r"(0,\frac{1}{2}) \cup (\frac{1}{2},2) \cup (2,\infty)",
        ),
        (
            r"(\log_2(x)-1)^0=1",
            r"(0,2) \cup (2,\infty)",
            r"(0,2) \cup (2,\infty)",
        ),
    ])
}

#[test]
fn log_sums_and_algebraic_products_preserve_domains() -> Result<()> {
    solves(&[
        (r"\log_2(x)+\log_2(x-2)=3", r"(2,\infty)", r"\{4\}"),
        (r"\log_2(x)+\log_2(x-2)\le 3", r"(2,\infty)", "(2,4]"),
        (r"\log_2(x-1)-\log_4(x+5)>0", r"(1,\infty)", r"(4,\infty)"),
        (r"\ln(x)+\ln(x+3)\ge \ln(4)", r"(0,\infty)", r"[1,\infty)"),
        (r"\ln(x)+1\ge \ln(4)+1", r"(0,\infty)", r"[4,\infty)"),
        (
            r"\log_2(x-1)+1\ge \log_2(x+3)",
            r"(1,\infty)",
            r"[5,\infty)",
        ),
        (r"2\log_x(x-1)+\log_x(2)=1", r"(1,\infty)", r"\{2\}"),
        (r"(x-3)\log_2(x-1)\le 0", r"(1,\infty)", "[2,3]"),
        (
            r"\frac{\log_2(x-1)}{x-3}\le 0",
            r"(1,3) \cup (3,\infty)",
            "[2,3)",
        ),
        (r"x\log_2(x)=x\log_4(x+6)", r"(0,\infty)", r"\{3\}"),
    ])
}

#[test]
fn log_arithmetic_equivalence_signs_and_fail_closed() -> Result<()> {
    let s = Session::default();
    let b = &mut s.budget();
    let lhs = r"\frac{\log_2(x)-1}{(\log_2(x))^2-1}";
    let rhs = r"\frac{1}{\log_2(x)+1}";
    assert_eq!(
        s.check_equivalence(lhs, rhs, b)?.conclusion().status,
        Status::Disproved
    );
    assert_eq!(
        s.run(Query::compare(Goal::Common, lhs, rhs), b)?
            .conclusion()
            .status,
        Status::Certified
    );
    assert_eq!(
        s.check_equivalence(r"\log_2(x-1)-\log_2(x-1)", "0", b)?
            .conclusion()
            .status,
        Status::Disproved
    );
    assert_eq!(
        s.run(
            Query::compare(Goal::Common, r"\log_2(x-1)-\log_2(x-1)", "0"),
            b
        )?
        .conclusion()
        .status,
        Status::Certified
    );

    let sign = s.run(Query::sign(r"(\log_2(x))^2-3\log_2(x)+2"), b)?;
    let sets = sign
        .conclusion()
        .signs
        .as_ref()
        .ok_or(Error::Invalid("expected sign partition"))?;
    assert_eq!(sets.positive, r"(0,2) \cup (4,\infty)");
    assert_eq!(sets.negative, "(2,4)");
    assert_eq!(sets.zero, r"\{2,4\}");

    for bad in [
        r"(\log_2(x))^2-2=0",
        r"\frac{(\log_2(x))^2-2}{(\log_2(x))^2-2}=1",
        r"\ln(x)+1=\ln(4)",
        r"\ln(\log_2(x))=1",
        r"\log_2(x)+\log_3(x+1)=1",
        r"x\log_2(x)=1",
    ] {
        assert!(s.solve(bad, &mut s.budget()).is_err(), "{bad}");
    }
    assert!(
        s.run(Query::derivative(r"\log_2(x)", "1"), &mut s.budget())
            .is_err()
    );
    Ok(())
}
