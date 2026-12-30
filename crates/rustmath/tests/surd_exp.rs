//! Stage 12 integration tests: checked exponentials with constant positive
//! quadratic irrational bases `B = a + b*sqrt(d) > 1` (`SurdExp`).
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
fn surd_base_equations_and_inequalities() -> Result<()> {
    solves(&[
        // tka_chem_2_dup3: (sqrt(2)+1)^x + 1 < 2(sqrt(2)-1)^x => t + 1 < 2/t => t in (0, 1) => x < 0
        (
            r"(\sqrt{2} + 1)^x + 1 < 2(\sqrt{2} - 1)^x",
            r"\mathbb{R}",
            r"(-\infty,0)",
        ),
        // tka_6_dup49: (26+15sqrt(3))^x - 3(7+4sqrt(3))^x - 2(2+sqrt(3))^x + (2-sqrt(3))^x = 3 => {-1, 1}
        (
            r"(26 + 15\sqrt{3})^x - 3(7 + 4\sqrt{3})^x - 2(2 + \sqrt{3})^x + (2 - \sqrt{3})^x = 3",
            r"\mathbb{R}",
            r"\{-1,1\}",
        ),
        // tka_27_dup3: nested sqrt bases (sqrt(2-sqrt(3)))^x + (sqrt(2+sqrt(3)))^x = 4 => {-2, 2}
        (
            r"(\sqrt{2-\sqrt{3}})^x + (\sqrt{2+\sqrt{3}})^x = 4",
            r"\mathbb{R}",
            r"\{-2,2\}",
        ),
        // tka_26_dup5: log_5((2+sqrt(5))^x - (sqrt(5)-2)^x) = 1/2 - 3*log_{1/5}(2) => {2}
        (
            r"\log_{5}\left((2+\sqrt{5})^x - (\sqrt{5}-2)^x\right) = \frac{1}{2} - 3\log_{\frac{1}{5}} 2",
            r"(0,\infty)",
            r"\{2\}",
        ),
        // Two-radical base: (sqrt(3)+sqrt(2))^x + (sqrt(3)-sqrt(2))^x = 10 => {-2, 2}
        (
            r"(\sqrt{3} + \sqrt{2})^x + (\sqrt{3} - \sqrt{2})^x = 10",
            r"\mathbb{R}",
            r"\{-2,2\}",
        ),
        // RHS in Q(sqrt(d)): (sqrt(2)+1)^x >= 3 + 2*sqrt(2) => [2, inf)
        (
            r"(\sqrt{2} + 1)^x \ge 3 + 2\sqrt{2}",
            r"\mathbb{R}",
            r"[2,\infty)",
        ),
        // Bezout common root: B_1 = 7+4sqrt(3) = B_0^2, B_2 = 26+15sqrt(3) = B_0^3
        // (7+4sqrt(3))^x - (26+15sqrt(3))^{2x/3} = 0 => R (wait: use + (7+4sqrt(3))^{-x} = 14 -> {-1, 1})
        // Better Bezout test: (7+4sqrt(3))^{x} + (26+15sqrt(3))^{-2x/3} = 14 => t^2 + t^{-2} = 14 => x = +-1
        (
            r"(7 + 4\sqrt{3})^x + (26 + 15\sqrt{3})^{-\frac{2x}{3}} = 14",
            r"\mathbb{R}",
            r"\{-1,1\}",
        ),
        // Primitive square-root reduction: (7+4sqrt(3))^x + (7-4sqrt(3))^x = 4 => {-1/2, 1/2}
        (
            r"(7 + 4\sqrt{3})^x + (7 - 4\sqrt{3})^x = 4",
            r"\mathbb{R}",
            r"\{-\frac{1}{2},\frac{1}{2}\}",
        ),
        // RatSqrt delegation: (\sqrt{5})^{2x} = 25 => {2}
        (r"(\sqrt{5})^{2x} = 25", r"\mathbb{R}", r"\{2\}"),
    ])
}

#[test]
fn commensurable_quadratic_bases_keep_original_poles_and_directions() -> Result<()> {
    // u = 1+√2, norm -1. Use u^3, u^5 and their inverses without an explicit u.
    solves(&[
        (
            r"(7+5\sqrt{2})^x<(41+29\sqrt{2})^x",
            r"\mathbb{R}",
            r"(0,\infty)",
        ),
        (
            r"(41+29\sqrt{2})^x<(7+5\sqrt{2})^x",
            r"\mathbb{R}",
            r"(-\infty,0)",
        ),
        (
            r"(7+5\sqrt{2})^x<(29\sqrt{2}-41)^x",
            r"\mathbb{R}",
            r"(-\infty,0)",
        ),
        (
            r"(7+5\sqrt{2})^{\frac{x-1}{x+2}}>(41+29\sqrt{2})^{\frac{x-1}{x+2}}",
            r"(-\infty,-2) \cup (-2,\infty)",
            r"(-2,1)",
        ),
        (
            r"\log_{7+5\sqrt{2}}(x)>\log_{41+29\sqrt{2}}(x)",
            r"(0,\infty)",
            r"(1,\infty)",
        ),
        (
            r"3\log_{7+5\sqrt{2}}(x)-5\log_{41+29\sqrt{2}}(x)=0",
            r"(0,\infty)",
            r"(0,\infty)",
        ),
    ])
}

#[test]
fn shared_factors_and_large_reduced_powers() -> Result<()> {
    // u^6 and u^10 reduce to powers 3 and 5 of u^2. The second pair
    // exercises the largest admitted exponent after normalization.
    solves(&[
        (
            r"(99+70\sqrt{2})^x>(3363+2378\sqrt{2})^x",
            r"\mathbb{R}",
            r"(-\infty,0)",
        ),
        (
            r"(275807+195025\sqrt{2})^x<(665857+470832\sqrt{2})^x",
            r"\mathbb{R}",
            r"(0,\infty)",
        ),
        (
            r"(7+5\sqrt{2})^{5x}=(41+29\sqrt{2})^{3x}",
            r"\mathbb{R}",
            r"\mathbb{R}",
        ),
    ])
}

#[test]
fn surd_base_domain_guards_and_negative_base_refusal() -> Result<()> {
    solves(&[
        // Cancelled denominator guard preserved: ((2+sqrt(3))^x - 1)/((2+sqrt(3))^x - 1) = 1 => R \ {0}
        (
            r"\frac{(2+\sqrt{3})^x - 1}{(2+\sqrt{3})^x - 1} = 1",
            r"(-\infty,0) \cup (0,\infty)",
            r"(-\infty,0) \cup (0,\infty)",
        ),
    ])?;
    // Negative base (\sqrt{2} - \sqrt{3})^x = 1 MUST NOT square into a positive base:
    // on the strict real domain base > 0, its domain and solution set are both empty.
    let s = Session::default();
    let b = &mut s.budget();
    let checked = s.solve(r"(\sqrt{2} - \sqrt{3})^x = 1", b)?;
    let c = checked.conclusion();
    assert_eq!(c.status, Status::Certified);
    assert_eq!(c.domain, r"\varnothing");
    assert_eq!(c.solutions.as_deref(), Some(r"\varnothing"));
    Ok(())
}
