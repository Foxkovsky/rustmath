//! Checked real-line order for variable-base exponentials `u(x)^{f(x)}`
//! on the school real domain `u(x) > 0` (`VarExp`).
use rustmath::{Query, Result, Session, Status};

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
fn varexp_unit_comparison_and_tangent_boundary() -> Result<()> {
    solves(&[
        (
            r"(x^2-2x+2)^{x-5}\ge 1",
            r"\mathbb{R}",
            r"\{1\} \cup [5,\infty)",
        ),
        (
            r"(x^2-2x+2)^{x-5}<1",
            r"\mathbb{R}",
            r"(-\infty,1) \cup (1,5)",
        ),
        (r"(x^2-2x+2)^{x-5}>1", r"\mathbb{R}", r"(5,\infty)"),
        (
            r"x^{\frac{1}{x-1}}\ge 1",
            r"(0,1) \cup (1,\infty)",
            r"(0,1) \cup (1,\infty)",
        ),
        (
            r"x^{\frac{1}{x-1}}=1",
            r"(0,1) \cup (1,\infty)",
            r"\varnothing",
        ),
        (r"(x^2-x+1)^x<1", r"\mathbb{R}", r"(-\infty,0) \cup (0,1)"),
        (r"(x^2+x+1)^x<1", r"\mathbb{R}", r"(-\infty,-1)"),
        (r"|x|^{x^2-x-2}<1", r"(-\infty,0) \cup (0,\infty)", r"(1,2)"),
        (
            r"|x|^{x^2-x-2}>1",
            r"(-\infty,0) \cup (0,\infty)",
            r"(-\infty,-1) \cup (-1,0) \cup (0,1) \cup (2,\infty)",
        ),
    ])
}

#[test]
fn varexp_school_domain_and_hole_preservation() -> Result<()> {
    solves(&[
        (r"x^{x+2}\ge 0", r"(0,\infty)", r"(0,\infty)"),
        (r"(x-2)x^{x+1}\le 0", r"(0,\infty)", r"(0,2]"),
        (r"0\cdot x^x=0", r"(0,\infty)", r"(0,\infty)"),
        (
            r"x^{\frac{1}{x-2}}\cdot x^{-\frac{1}{x-2}}=1",
            r"(0,2) \cup (2,\infty)",
            r"(0,2) \cup (2,\infty)",
        ),
        (
            r"\left(x^{\frac{1}{x-2}}\right)^{x-2}\ge 2",
            r"(0,2) \cup (2,\infty)",
            r"(2,\infty)",
        ),
        (
            r"x^{\frac{2}{\log_2 x}}=4",
            r"(0,1) \cup (1,\infty)",
            r"(0,1) \cup (1,\infty)",
        ),
    ])
}

#[test]
fn varexp_same_base_log_and_cross_family_comparisons() -> Result<()> {
    solves(&[
        (r"x^{\sqrt{x}}=\sqrt{x^x}", r"(0,\infty)", r"\{1,4\}"),
        (r"-3(x-1)^{x^2-4}\ge -3(x-1)^{3x}", r"(1,\infty)", r"[2,4]"),
        (
            r"(2x-1)^{x-1}\ge (x+1)^{x-1}",
            r"(\frac{1}{2},\infty)",
            r"(\frac{1}{2},1] \cup [2,\infty)",
        ),
        (
            r"-2\cdot x^{-\frac{2}{\log_2 x-2}}\ge -1",
            r"(0,4) \cup (4,\infty)",
            r"(0,\frac{1}{4}] \cup (4,\infty)",
        ),
        (r"x^{\log_2 x+2}=256", r"(0,\infty)", r"\{\frac{1}{16},4\}"),
        (r"x^{\log_3(3x)}=9", r"(0,\infty)", r"\{\frac{1}{9},3\}"),
        (
            r"x^{\frac{1}{\log_2 x}}\le 4\cdot\left(\frac{1}{2}\right)^x",
            r"(0,1) \cup (1,\infty)",
            r"(0,1)",
        ),
        (r"-x^x<2^x", r"(0,\infty)", r"(0,\infty)"),
    ])
}

#[test]
fn varexp_reviewer_soundness_and_domain_edge_cases() -> Result<()> {
    solves(&[
        (
            r"x^{\log_2 x}\ge \left(\frac{1}{2}\right)^{\log_2 x}",
            r"(0,\infty)",
            r"(0,\frac{1}{2}] \cup [1,\infty)",
        ),
        (
            r"x^{\log_2 x}\ge 4^{\log_2 x}",
            r"(0,\infty)",
            r"(0,1] \cup [4,\infty)",
        ),
        (
            r"x^{\log_2 x}\ge 4\cdot\left(\frac{1}{2}\right)^{\log_2 x}",
            r"(0,\infty)",
            r"(0,\frac{1}{4}] \cup [2,\infty)",
        ),
        (
            r"x^x\ge 1^{\frac{1}{x-2}}",
            r"(0,2) \cup (2,\infty)",
            r"[1,2) \cup (2,\infty)",
        ),
        (
            r"(x^{\log_2 x})^3\ge 8",
            r"(0,\infty)",
            r"(0,\frac{1}{2}] \cup [2,\infty)",
        ),
        (r"x^x\ge (x-2)^x", r"(2,\infty)", r"(2,\infty)"),
        (r"x^x\ge x", r"(0,\infty)", r"(0,\infty)"),
        (
            r"x^x\ge \frac{x-2}{x-2}",
            r"(0,2) \cup (2,\infty)",
            r"[1,2) \cup (2,\infty)",
        ),
        (
            r"\frac{\log_2(x-2)}{\log_2(x-2)}\ge \log_3 x",
            r"(2,3) \cup (3,\infty)",
            r"(2,3)",
        ),
    ])
}
