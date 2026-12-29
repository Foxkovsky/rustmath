//! Checked real-line order for orthogonal `Exp`/`LogRat` composition
//! (`Exp(LogRat)`, `Exp(Exp)`, `LogRat(Exp)`, `LogRat(LogRat)`, non-constant
//! `Alg` lifting into `LogRat`) and scale-difference exponential alignment.
use rustmath::{Query, Result, Session, Status};

const REAL: &str = r"\mathbb{R}";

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
fn log_of_exp_cases() -> Result<()> {
    solves(&[
        (
            r"\log_{5x-4x^2}(4^{-x})>0",
            r"(0,\frac{1}{4}) \cup (\frac{1}{4},1) \cup (1,\frac{5}{4})",
            r"(0,\frac{1}{4}) \cup (1,\frac{5}{4})",
        ),
        (
            r"\log_{5x-4x^2}(4^{-x})\ge 0",
            r"(0,\frac{1}{4}) \cup (\frac{1}{4},1) \cup (1,\frac{5}{4})",
            r"(0,\frac{1}{4}) \cup (1,\frac{5}{4})",
        ),
        (
            r"\log_{-5x^2-6x}(6^x)>0",
            r"(-\frac{6}{5},-1) \cup (-1,-\frac{1}{5}) \cup (-\frac{1}{5},0)",
            r"(-\frac{6}{5},-1) \cup (-\frac{1}{5},0)",
        ),
        (
            r"2\log_{\sqrt{2}} 2+\log_{\sqrt{2}}\left(2^{x^2-1}-\frac{1}{4}\right)<\log_{\sqrt{2}} 31",
            REAL,
            r"(-2,2)",
        ),
        (
            r"\log_2(4^x+2^x)=x+\log_2(2^{x+1}-1)",
            r"(-1,\infty)",
            r"\{1\}",
        ),
        (
            r"\log_2(4^{1/x})=2",
            r"(-\infty,0) \cup (0,\infty)",
            r"\{1\}",
        ),
        (
            r"\log_2(4^{1/x})=\frac{2}{x}",
            r"(-\infty,0) \cup (0,\infty)",
            r"(-\infty,0) \cup (0,\infty)",
        ),
        (
            r"\log_4(3^x-1)\cdot\log_{1/4}(\frac{3^x-1}{16})\le\frac{3}{4}",
            r"(0,\infty)",
            r"(0,1] \cup [2,\infty)",
        ),
    ])
}

#[test]
fn nested_log_cases() -> Result<()> {
    solves(&[
        (r"\log_{x/6}(\log_x(\sqrt{6-x}))>0", r"(1,5)", r"(2,5)"),
        (
            r"\log_{10}(3\log_2 x-(\log_2 x)^2+4)>\log_{10}(8-2\log_2 x)",
            r"(\frac{1}{2},16)",
            r"(2,16)",
        ),
        (
            r"\log_2(\log_2 x)=\log_4(\log_4(2x))",
            r"(1,\infty)",
            r"\{2\}",
        ),
        (
            r"2\log_2(\log_2 x)+\log_{1/2}(\log_2(2\sqrt{2}x))=1",
            r"(1,\infty)",
            r"\{8\}",
        ),
        (
            r"\log_2(\log_3(\frac{x-1}{x+1}))<\log_{1/8}(\log_{1/9}(\frac{x^2+2x+1}{x^2-2x+1}))",
            r"(-\infty,-1)",
            r"(-\infty,-2)",
        ),
        (
            r"\log_{\log_{1/2} x}(\log_{1/7} x)>0",
            r"(0,\frac{1}{2}) \cup (\frac{1}{2},1)",
            r"(0,\frac{1}{7}) \cup (\frac{1}{2},1)",
        ),
        (
            r"11^{\log_{1/11}(\log_7 x)}<7^{\log_{1/7}(\log_{11} x)}",
            r"(1,\infty)",
            r"(1,\infty)",
        ),
        (
            r"11^{\log_{1/11}(\log_7 x)}<0",
            r"(1,\infty)",
            r"\varnothing",
        ),
        (
            r"11^{\log_{1/11}(\log_7 x)}=-1",
            r"(1,\infty)",
            r"\varnothing",
        ),
        (
            r"11^{\log_{11}(\log_7 x)}+5>0",
            r"(1,\infty)",
            r"(1,\infty)",
        ),
    ])
}

#[test]
fn exp_of_log_exp_and_scale_diff_alignment() -> Result<()> {
    solves(&[
        (
            r"\left(\frac{1}{2}\right)^{\log_3(x-1)}>-5",
            r"(1,\infty)",
            r"(1,\infty)",
        ),
        (
            r"\left(\frac{1}{81}\right)^{8+\log_3 x}>\left(\frac{1}{3}\right)^{(\log_3 x)^2}",
            r"(0,\infty)",
            r"(0,\frac{1}{81}) \cup (6561,\infty)",
        ),
        (
            r"4^x\le 3\cdot 2^{\sqrt{x}+x}+4^{1+\sqrt{x}}",
            r"[0,\infty)",
            r"[0,4]",
        ),
        (
            r"2^{\frac{\log_2 x-1}{\log_2 x-1}}=2",
            r"(0,2) \cup (2,\infty)",
            r"(0,2) \cup (2,\infty)",
        ),
        (
            r"\log_2(2^x-1)-\log_2(2^{x+1}-2)=-1",
            r"(0,\infty)",
            r"(0,\infty)",
        ),
        (
            r"3^{3^x}+\left(\frac{1}{3}\right)^{3^x-1}=4",
            REAL,
            r"\{0\}",
        ),
        (r"2^{\sqrt{x}}-2^{1-\sqrt{x}}=1", r"[0,\infty)", r"\{1\}"),
    ])
}

#[test]
fn exp_log_radical_cuts_and_depth_guard() -> Result<()> {
    let s = Session::default();
    let b = &mut s.budget();
    for expr in [
        r"\left(\frac{1}{3}\right)^{\log_{1/4}(x^2-3x+1)}<9",
        r"8\cdot 3^{\sqrt{x}+\sqrt[3]{x}}+9^{\sqrt[3]{x}+1}\ge 9^{\sqrt{x}}",
        r"\left(\frac{1}{2}\right)^{\log_3(\log_{1/5}(x^2-\frac{4}{5}))}>1",
    ] {
        let checked = s.solve(expr, b).inspect_err(|e| eprintln!("{expr}: {e}"))?;
        assert_eq!(checked.conclusion().status, Status::Certified, "{expr}");
        let wire = checked.export(b)?;
        let q = Query::solve(&checked.statement().left);
        assert_eq!(s.verify_certificate(q, &wire, b)?, checked, "{expr}");
    }
    assert!(s.solve(r"\log_2(\log_2(\log_2(\log_2 x)))>0", b).is_err());
    Ok(())
}

#[test]
fn reviewer_domain_hole_counterexamples() -> Result<()> {
    solves(&[
        // 2^{log_2(3^x - 1)} must preserve 3^x - 1 > 0 => x > 0
        (r"2^{\log_2(3^x-1)}>0", r"(0,\infty)", r"(0,\infty)"),
        (r"2^{\log_2(3^x-1)}=-1", r"(0,\infty)", r"\varnothing"),
        // 3^{log_2 x} + 3^{(log_2 x + 1)(log_2 x - 1)/(log_2 x - 1)} must keep x != 2 hole
        (
            r"3^{\log_2 x}+3^{\frac{(\log_2 x+1)(\log_2 x-1)}{\log_2 x-1}}>0",
            r"(0,2) \cup (2,\infty)",
            r"(0,2) \cup (2,\infty)",
        ),
        // 2^{log_2(x^2)} + 2^{2 log_2 x} must keep x > 0 (not x != 0)
        (
            r"2^{\log_2(x^2)}+2^{2\log_2 x}>0",
            r"(0,\infty)",
            r"(0,\infty)",
        ),
        // Cancelled guard inside LogRat must keep x != 2
        (
            r"\frac{\log_2 x\cdot(\log_2 x-1)}{\log_2 x-1}=1",
            r"(0,2) \cup (2,\infty)",
            r"\varnothing",
        ),
        // Non-constant Alg with hole + LogRat(Exp) must preserve x != 0
        (
            r"\log_2(2^x)+\frac{1}{x}=x+\frac{1}{x}",
            r"(-\infty,0) \cup (0,\infty)",
            r"(-\infty,0) \cup (0,\infty)",
        ),
        // log_x(x) = 1 must keep x > 0 and x != 1
        (
            r"\log_x x=1",
            r"(0,1) \cup (1,\infty)",
            r"(0,1) \cup (1,\infty)",
        ),
        // Radical constant_rational must preserve cancelled pole sqrt(x) - 1 = 0
        (
            r"2^{\sqrt{x}}+2^{\frac{(\sqrt{x}+1)(\sqrt{x}-1)}{\sqrt{x}-1}}=6",
            r"[0,1) \cup (1,\infty)",
            r"\varnothing",
        ),
        // Negative quadratic ratio in match_align_gamma must yield EmptySet cleanly
        (
            r"\log_2 x-\log_2(-2\sqrt{2}x)=-\frac{3}{2}",
            r"\varnothing",
            r"\varnothing",
        ),
        // Cancelled log guard preserved across LinCombo x-cancellation: hole at x = 2 excludes root x = 2.
        (
            r"\frac{\log_2 x\cdot(\log_2 x-1)}{\log_2 x-1}+x=x+1",
            r"(0,2) \cup (2,\infty)",
            r"\varnothing",
        ),
    ])?;
    let s = Session::default();
    let b = &mut s.budget();
    // Unfactorable guarded log + x must still fail closed (lift_alg_add never shifts stale guards).
    assert!(
        s.solve(r"\frac{\log_2 x\cdot(\log_2 x-1)}{\log_2 x-1}+x=2", b)
            .is_err()
    );
    Ok(())
}
