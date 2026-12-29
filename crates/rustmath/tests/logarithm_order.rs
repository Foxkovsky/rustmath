//! Checked real-line order for generalized logarithms (`LogRat`: linear sums,
//! rational functions `P(log_r(u))/Q(log_r(u))`, affine argument alignment,
//! radical/commensurable bases, reciprocal variable-base `log_{u(x)}(b)`,
//! mixed `Factored` products with `Log`), constant-radical exponential bases,
//! and commensurable `a^{k*log_b(u)+c}` identities.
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
fn linear_log_sums_and_commensurable_or_radical_bases() -> Result<()> {
    solves(&[
        // tka_14_dup17: decreasing base 1/3, linear log sum
        (
            r"\log_{1/3}(x^2-6x+18)-2\log_{1/3}(x-4)<0",
            r"(4,\infty)",
            r"(4,\infty)",
        ),
        // tka_1_dup16: fractional coefficient + even-power argument domain
        (
            r"\frac{1}{2}\log_2(x^2)+\log_2(x-6)=4",
            r"(6,\infty)",
            r"\{8\}",
        ),
        // tka_2_dup20: commensurable bases 49 and 1/7 -> primitive 7
        (
            r"\log_{49}(2x^2+x-5)+\log_{1/7}(1+x)=0",
            r"(-\frac{1}{4}+\sqrt{\frac{41}{16}},\infty)",
            r"\{3\}",
        ),
        // tka_12_dup16: punctured point x=8 from (x-8)^2 > 0
        (
            r"\log_5((x-8)^2)=2+2\log_5(x-2)",
            r"(2,8) \cup (8,\infty)",
            r"\{3\}",
        ),
        // tka_28_dup4: radical base sqrt(3) + constant log_3(4)
        (
            r"\log_{\sqrt{3}}(x+1)-\log_{\sqrt{3}}(x-1)>\log_3 4",
            r"(1,\infty)",
            r"(1,3)",
        ),
        // Radical base 1/sqrt(2)
        (
            r"\log_{1/\sqrt{2}}(x-1)+\log_2(x+1)\le 0",
            r"(1,\infty)",
            r"[3,\infty)",
        ),
        // Same-variable base linear subtraction
        (
            r"\log_x(x+2)-\log_x(2x-1)\ge 0",
            r"(\frac{1}{2},1) \cup (1,\infty)",
            r"(1,3]",
        ),
    ])
}

#[test]
fn rational_log_polynomials_affine_alignment_and_reciprocal_base() -> Result<()> {
    solves(&[
        // Polynomial with non-sign-constant intermediate t^2 - 3t
        (
            r"(\log_2 x)^2-3\log_2 x+2\ge 0",
            r"(0,\infty)",
            r"(0,2] \cup [4,\infty)",
        ),
        // Intermediate irrational roots t^2 - 2 + 1 = t^2 - 1
        (r"(\log_2 x)^2-2+1=0", r"(0,\infty)", r"\{\frac{1}{2},2\}"),
        // Positive cofactor t^2 + 1 > 0 certified by Sturm
        (r"(\log_2 x)^2+1>0", r"(0,\infty)", r"(0,\infty)"),
        (
            r"(\log_2 x)^4-5(\log_2 x)^2+4<0",
            r"(0,\infty)",
            r"(\frac{1}{4},\frac{1}{2}) \cup (2,4)",
        ),
        // tka_19_dup12: rational P(t)/Q(t) with pole at t = 2 (x = 1/4)
        (
            r"\frac{3\log_{0.5} x}{2-\log_{0.5} x}\ge 2\log_{0.5} x+1",
            r"(0,\frac{1}{4}) \cup (\frac{1}{4},\infty)",
            r"(\frac{1}{4},\frac{1}{2}] \cup [2,\infty)",
        ),
        // tka_1972: affine argument alignment log_{100}(x^2) + (log_{10} x)^2 < 2
        (
            r"\log_{100}(x^2)+(\log_{10} x)^2<2",
            r"(0,\infty)",
            r"(\frac{1}{100},10)",
        ),
        // tka_584_2: radical constant log + affine align + cubic with double root
        (
            r"((\log_2 x)^2+2\log_{1/2}(\frac{1}{2\sqrt{2}}))(3\log_8 x-1)=2(\log_2\frac{x}{2})\cdot\log_2(x^2)",
            r"(0,\infty)",
            r"\{2,8\}",
        ),
        // Reciprocal variable base log_x(2) + log_2(x) <= 5/2
        (
            r"\log_2(x)+\log_x(2)\le \frac{5}{2}",
            r"(0,1) \cup (1,\infty)",
            r"(0,1) \cup [\sqrt{2},4]",
        ),
        // Cancellation of reciprocal log must preserve x != 1 hole
        (
            r"\log_x(2)\cdot\log_2(x)-1\ge 0",
            r"(0,1) \cup (1,\infty)",
            r"(0,1) \cup (1,\infty)",
        ),
    ])
}

#[test]
fn mixed_factored_log_radical_exp_base_and_exp_log_collapse() -> Result<()> {
    solves(&[
        // tka_626_soil_4: algebraic * Log via Factored
        (
            r"(4x^2-16x+7)\log_2(x-3)>0",
            r"(3,\infty)",
            r"(3,\frac{7}{2}) \cup (4,\infty)",
        ),
        // Radical numerator over linear log sum denominator
        (
            r"\frac{x-1-\sqrt{\frac{1}{2}+x-x^2}}{\log_{10}(4x+1)-\log_{10} 5}\ge 0",
            r"(-\frac{1}{4},1) \cup (1,\frac{1}{2}+\sqrt{\frac{3}{4}}]",
            r"(-\frac{1}{4},1) \cup [\frac{3}{4}+\sqrt{\frac{5}{16}},\frac{1}{2}+\sqrt{\frac{3}{4}}]",
        ),
        // Constant-radical exponential base: (8th-root(7))^{x^2} = 7^{1/4}
        (
            r"(\sqrt[8]{7})^{x^2}=\sqrt[4]{7}",
            REAL,
            r"\{-\sqrt{2},\sqrt{2}\}",
        ),
        // Commensurable a^{k*log_b(u)+c} collapse
        (r"7^x-14\cdot 7^{-x}=3^{\log_3 2}+3", REAL, r"\{1\}"),
        (
            r"9^{\log_{1/3}(x+2)}=7^{\log_{1/7}(2x^2+3x+2)}",
            r"(-2,\infty)",
            r"\{-1,2\}",
        ),
    ])
}

#[test]
fn log_domain_hole_and_cancellation_counterexamples() -> Result<()> {
    solves(&[
        // Even-power phantom domain trap: 2 log_2(x) = log_2(4) => only x = 2, NOT -2
        (r"2\log_2(x)-\log_2(4)=0", r"(0,\infty)", r"\{2\}"),
        // Cancellation of identical logs must preserve x > 0
        (r"\log_2(x)-\log_2(x)\ge 0", r"(0,\infty)", r"(0,\infty)"),
        (r"0\cdot\log_2(x)=0", r"(0,\infty)", r"(0,\infty)"),
        // Cancelled rational pole (t-1)/(t-1) = 1 must keep x != 2
        (
            r"\frac{\log_2(x)-1}{\log_2(x)-1}=1",
            r"(0,2) \cup (2,\infty)",
            r"(0,2) \cup (2,\infty)",
        ),
        // Nested double reciprocal 1/(1/(t-1)) = 0 must exclude t = 1 (x = 2)
        (
            r"\frac{1}{\frac{1}{\log_2(x)-1}}=0",
            r"(0,2) \cup (2,\infty)",
            EMPTY,
        ),
        // 0/0 trap in Factored(Log)
        (
            r"\frac{\log_2(x)-\log_2(x)}{\log_2(x)-1}=0",
            r"(0,2) \cup (2,\infty)",
            r"(0,2) \cup (2,\infty)",
        ),
        // Reviewer counterexamples: phantom root on invalid cell, lc(rem) < 0, even mult, var base p < 0
        (r"2\log_2(x)-1\le 0", r"(0,\infty)", r"(0,\sqrt{2}]"),
        (
            r"-(\log_2(x)-1)^2<0",
            r"(0,\infty)",
            r"(0,2) \cup (2,\infty)",
        ),
        (r"-((\log_2(x))^2+1)<0", r"(0,\infty)", r"(0,\infty)"),
        (
            r"\log_x(2x)+1\le 0",
            r"(0,1) \cup (1,\infty)",
            r"[\sqrt{\frac{1}{2}},1)",
        ),
        (
            r"\log_x(1/2)\le 1",
            r"(0,1) \cup (1,\infty)",
            r"(0,\frac{1}{2}] \cup (1,\infty)",
        ),
        (r"\log_2(x^2)-2\log_2(x)=0", r"(0,\infty)", r"(0,\infty)"),
        (
            r"\log_2(x)+\log_2(\frac{1}{4x^2})\ge 0",
            r"(0,\infty)",
            r"(0,\frac{1}{4}]",
        ),
    ])
}

#[test]
fn log_exp_collapse_and_pole_preservation_counterexamples() -> Result<()> {
    solves(&[
        (
            r"2^{\frac{1}{2}\log_2(x^2)}\le -x",
            r"(-\infty,0) \cup (0,\infty)",
            r"(-\infty,0)",
        ),
        (
            r"2^{\log_2(x^2-1)-\log_2(x-1)}\le 3",
            r"(1,\infty)",
            r"(1,2]",
        ),
        (
            r"2^{-\frac{1}{2}+\log_2(x)}\le 1",
            r"(0,\infty)",
            r"(0,\sqrt{2}]",
        ),
        (
            r"\log_x(1)\le 0",
            r"(0,1) \cup (1,\infty)",
            r"(0,1) \cup (1,\infty)",
        ),
        (r"\log_2(x)\cdot\log_3(x-1)=0", r"(1,\infty)", r"\{2\}"),
        // Exponent with domain hole must preserve hole on LogRat::int_power
        (
            r"(\log_2(x))^{\log_x(x)}=1",
            r"(0,1) \cup (1,\infty)",
            r"\{2\}",
        ),
        (
            r"(\log_2(x))^{\frac{2(x-3)}{x-3}}=1",
            r"(0,3) \cup (3,\infty)",
            r"\{\frac{1}{2},2\}",
        ),
        // 1^{LogRat} must keep den/guards poles
        (
            r"1^{\frac{1}{\log_2(x)-1}}=1",
            r"(0,2) \cup (2,\infty)",
            r"(0,2) \cup (2,\infty)",
        ),
        (
            r"1^{\frac{(\log_2(x))^2-1}{\log_2(x)-1}}=1",
            r"(0,2) \cup (2,\infty)",
            r"(0,2) \cup (2,\infty)",
        ),
        // Div and negative power must keep den != 0 guard
        (
            r"\frac{\log_2(x)}{\frac{1}{\log_2(x)-1}}=0",
            r"(0,2) \cup (2,\infty)",
            r"\{1\}",
        ),
        (
            r"\left(\frac{1}{\log_2(x)-1}\right)^{-1}=0",
            r"(0,2) \cup (2,\infty)",
            EMPTY,
        ),
    ])
}

#[test]
fn log_reviewer_edge_cases_and_fail_closed_transcendentals() -> Result<()> {
    solves(&[
        // Factored zero factor must not mask LogRat pole
        (
            r"(x-2)\cdot\frac{1}{\log_2(x)-1}=0",
            r"(0,2) \cup (2,\infty)",
            EMPTY,
        ),
        // try_exp_collapse must preserve original log domain x > 2 (no phantom x = -1)
        (
            r"2^{\frac{1}{2}(\log_2(x)+\log_2(x-2))}=\sqrt{3}",
            r"(2,\infty)",
            r"\{3\}",
        ),
        // Sign preservation when (1-x)(2-x) and (1-x)(3-x) share negative factor on x > 3
        (
            r"\log_2((1-x)(2-x))-\log_2((1-x)(3-x))>0",
            r"(-\infty,1) \cup (3,\infty)",
            r"(3,\infty)",
        ),
        // Constant-zero LogRat sum with unaligned arguments (no 0/0 panic)
        (
            r"(\log_2(x)-\log_2(x)+1)+(\log_2(x+1)-\log_2(x+1)+2)=3",
            r"(0,\infty)",
            r"(0,\infty)",
        ),
        // Negative N, D with N/D > 0 under even root in try_exp_collapse (root at x = -2)
        (
            r"2^{\frac{1}{2}\log_2(\frac{x}{x-2})}=\frac{1}{\sqrt{2}}",
            r"(-\infty,0) \cup (2,\infty)",
            r"\{-2\}",
        ),
        // Quadratic/radical arguments must not blow up align_args
        (
            r"\log_3(\sqrt{x}+|\sqrt{x}-1|)=\log_9(4\sqrt{x}-3+4|\sqrt{x}-1|)",
            r"[0,\infty)",
            r"[0,1] \cup \{4\}",
        ),
    ])?;
    let s = Session::default();
    for unsupported in [
        r"(\log_{10} x)^4-5(\log_{10} x)^2+6<0",
        r"((\log_2 x)^2-2)^2>0",
        r"(-\sqrt{2})^{\log_2(x)}\le 1",
        r"0^{\log_2(x)}=0",
        r"1^{\frac{1}{(\log_2(x))^2-2}}=1",
        r"\ln(x)+1=0",
        r"\log_2(x)=10000",
        r"\frac{1}{17}\log_2(x)+\frac{1}{19}\log_2(x-1)=0",
    ] {
        assert!(
            s.solve(unsupported, &mut s.budget()).is_err(),
            "transcendental or out-of-budget log must decline fail-closed: {unsupported}"
        );
    }
    Ok(())
}
