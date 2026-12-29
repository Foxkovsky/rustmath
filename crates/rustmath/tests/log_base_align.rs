//! Stage 9d integration tests (`crates/rustmath/tests/log_base_align.rs`):
//! Power-aligned variable bases, Prim-to-Alg un-inversion, reciprocal variable-base logs,
//! base-factor extraction `log_b(b^k * rem)`, logarithm chain-rule products,
//! rational-multiple-power base reduction, and VarExp power-aligned RHS + power-log collapse.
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
fn power_aligned_and_reciprocal_variable_base_logs() -> Result<()> {
    solves(&[
        // Rule 1: power-aligned variable bases + even-power domain preservation
        (
            r"\log_{x^2} 2 + \log_x 2 = 3",
            r"(0,1) \cup (1,\infty)",
            r"\{\sqrt{2}\}",
        ),
        (
            r"\log_{x^2}(x+1) - \frac{1}{2}\log_x(x+1) = 0",
            r"(0,1) \cup (1,\infty)",
            r"(0,1) \cup (1,\infty)",
        ),
        (
            r"\log_{x^2}(x+1) + \log_{(x+1)^2}(x) = 1",
            r"(0,1) \cup (1,\infty)",
            r"\varnothing",
        ),
        // Rule 1 Prim-to-Alg un-inversion + merge_linear
        (
            r"\log_{5-x^2}(2x^2-8x-2) = 1 + \log_{5-x^2} 2",
            r"(-\sqrt{5},-2) \cup (-2,2-\sqrt{5})",
            r"\{-1\}",
        ),
        // Rule 2 + base-factor extraction: log_b(b * rem) = 1 + log_b(rem)
        (
            r"\frac{1}{2}\log_{x+4}(x^2+2x+1)+\log_{-x-1}(-x^2-5x-4)\le 3",
            r"(-4,-3) \cup (-3,-2) \cup (-2,-1)",
            r"(-4,-3) \cup \{-\frac{5}{2}\} \cup (-2,-1)",
        ),
        (
            r"\log_{1-2x}(6x^2-5x+1)-\log_{1-3x}(4x^2-4x+1)=2",
            r"(-\infty,0) \cup (0,\frac{1}{3})",
            r"\{\frac{1}{4}\}",
        ),
    ])
}

#[test]
fn log_chain_rule_and_rational_power_reduction() -> Result<()> {
    solves(&[
        // Rule 2b: chain-rule product (must NOT be shadowed by Rule 1 Prim-to-Alg!)
        (
            r"\log_2 x \cdot \log_x(x+2) = 3",
            r"(0,1) \cup (1,\infty)",
            r"\{6\}",
        ),
        (
            r"\log_x(x+2) \cdot \log_2 x = 3",
            r"(0,1) \cup (1,\infty)",
            r"\{6\}",
        ),
        // Rule 2b: Prim(r) with constant PrimPower arg v = 8
        (
            r"\log_2 x \cdot \log_x 8 = 3",
            r"(0,1) \cup (1,\infty)",
            r"(0,1) \cup (1,\infty)",
        ),
        // Rule 2b: Alg(bx) constant collapse in chain product
        (
            r"\log_x(x+1) \cdot \log_{x+1}(x^2) = 2",
            r"(0,1) \cup (1,\infty)",
            r"(0,1) \cup (1,\infty)",
        ),
        // Rule 4: rational-multiple-power base reduction
        (
            r"\log_{x/4}(x^2) - \log_{8x}(x^3) = 0",
            r"(0,\frac{1}{8}) \cup (\frac{1}{8},4) \cup (4,\infty)",
            r"\{1,4096\}",
        ),
        // Adversarial Rule 4 even-root / negative-arg / empty-domain cases (Pre-Reviewer ae998ccb)
        (
            r"\log_x(-\sqrt{x}) = \frac{1}{2}",
            r"\varnothing",
            r"\varnothing",
        ),
        (r"\log_{-\sqrt{x}}(x) = 2", r"\varnothing", r"\varnothing"),
        (
            r"\log_{x^2}(-x) = \frac{1}{2}",
            r"(-\infty,-1) \cup (-1,0)",
            r"(-\infty,-1) \cup (-1,0)",
        ),
        (
            r"\log_{x^2}(2\sqrt{x}) = 1",
            r"(0,1) \cup (1,\infty)",
            r"\{\operatorname{Root}\left(t^{3} - 4,(\frac{47}{32},\frac{103}{64})\right)\}",
        ),
        (
            r"\log_{x^2}(-2\sqrt{x}) = 1",
            r"\varnothing",
            r"\varnothing",
        ),
        (
            r"\log_{\sqrt{1-x}}(\sqrt{x-1}) = 1",
            r"\varnothing",
            r"\varnothing",
        ),
    ])
}

#[test]
fn varexp_power_aligned_rhs_and_power_log_collapse() -> Result<()> {
    solves(&[
        // VarExp variable-base power-log collapse (incl. c0 != 0 & base > 0 domain preservation)
        (
            r"x^{\log_{x^2} 4} = 2",
            r"(0,1) \cup (1,\infty)",
            r"(0,1) \cup (1,\infty)",
        ),
        (
            r"x^{\log_{\sqrt{x}} x} = x^2",
            r"(0,1) \cup (1,\infty)",
            r"(0,1) \cup (1,\infty)",
        ),
        (
            r"x^{\log_{\sqrt{x}}(2x)} = 4",
            r"(0,1) \cup (1,\infty)",
            r"\varnothing",
        ),
        (
            r"x^{\log_{\sqrt{x}}(2x)} = 16",
            r"(0,1) \cup (1,\infty)",
            r"\{2\}",
        ),
        (
            r"(x-2)^{2\log_{(x-2)^2}(x+1)} = 5",
            r"(2,3) \cup (3,\infty)",
            r"\{4\}",
        ),
        (
            r"x^{1+\log_{x^2}(x+2)} = x+2",
            r"(0,1) \cup (1,\infty)",
            r"\{2\}",
        ),
        // VarExp power-aligned algebraic RHS (incl. |p| <= 16 & negative even root)
        (
            r"x^{3x+7} > x^{12}",
            r"(0,\infty)",
            r"(0,1) \cup (\frac{5}{3},\infty)",
        ),
        (r"x^x \ge -\sqrt{x}", r"(0,\infty)", r"(0,\infty)"),
        (
            r"\frac{1}{\sqrt{3x-5}} = (3x-5)^{\log_{1/25}(2+5x-x^2)}",
            r"(\frac{5}{3},\frac{5}{2}+\sqrt{\frac{33}{4}})",
            r"\{2,\frac{5}{2}+\sqrt{\frac{13}{4}}\}",
        ),
    ])
}
