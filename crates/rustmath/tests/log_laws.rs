//! Stage 14 integration tests: universal logarithmic reciprocal alignment and
//! reciprocal sums, change-of-base quotients, shared-argument constant-base
//! linear combinations, surd-base logarithms, and homogeneous degree-2 forms.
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
fn reciprocal_alignment_sums_and_change_of_base() -> Result<()> {
    solves(&[
        // Reciprocal variable-base with abs: log_{4|x|+1}(6x+2) - log_{6x+2}(4|x|+1) < 0
        (
            r"\log_{4|x|+1}(6x+2) - \log_{6x+2}(4|x|+1) < 0",
            r"(-\frac{1}{3},-\frac{1}{6}) \cup (-\frac{1}{6},0) \cup (0,\infty)",
            r"(-\frac{1}{3},-\frac{1}{4}) \cup (-\frac{1}{6},-\frac{1}{10})",
        ),
        // Reciprocal variable-base with abs: log_{|x|}(x+2) = log_{x+2}(|x|)
        (
            r"\log_{|x|}(x+2) = \log_{x+2}|x|",
            r"(-2,-1) \cup (-1,0) \cup (0,1) \cup (1,\infty)",
            r"\{-1+\sqrt{2}\}",
        ),
        // Reciprocal sum with different constant bases: 1/log_{1/4}(x) + 1/log_{1/3}(x) < 1/log_{1/12}(2x^2-1)
        (
            r"\frac{1}{\log_{\frac{1}{12}}(2x^2-1)} > \frac{1}{\log_{\frac{1}{4}} x} + \frac{1}{\log_{\frac{1}{3}} x}",
            r"(\sqrt{\frac{1}{2}},1) \cup (1,\infty)",
            r"(1,\infty)",
        ),
        // Reciprocal with variable base: log_{2-5x} 3 + 1/log_2(2-5x) <= 1/log_6(6x^2-6x+1)
        (
            r"\log_{2-5x} 3 + \frac{1}{\log_2(2-5x)} \le \frac{1}{\log_6(6x^2-6x+1)}",
            r"(-\infty,0) \cup (0,\frac{1}{5}) \cup (\frac{1}{5},\frac{1}{2}-\sqrt{\frac{1}{12}})",
            r"[-\frac{1}{3},0) \cup (\frac{1}{5},\frac{1}{2}-\sqrt{\frac{1}{12}})",
        ),
        // Change-of-base quotient: log_4(x) / log_4(2) = 3 => {8}
        (r"\frac{\log_4(x)}{\log_4(2)} = 3", r"(0,\infty)", r"\{8\}"),
        // Change-of-base with variable target base: log_2(x) / log_2(x+1) >= 1
        (
            r"\frac{\log_2 x}{\log_2(x+1)} \ge 1",
            r"(0,\infty)",
            r"\varnothing",
        ),
        // Domain-hole preservation: base a = x - 5 > 0 MUST exclude x = 4!
        (
            r"\frac{\log_{x-5} x}{\log_{x-5} 2} = 2",
            r"(5,6) \cup (6,\infty)",
            r"\varnothing",
        ),
        // Base hole a = x - 1 != 1 MUST exclude x = 2!
        (
            r"\frac{\log_{x-1} x}{\log_{x-1} 2} \ge 1",
            r"(1,2) \cup (2,\infty)",
            r"(2,\infty)",
        ),
        // Reciprocal hole A = x - 1 != 1 MUST exclude x = 2!
        (
            r"\frac{1}{\log_{x-1}(x+1)} = 0",
            r"(1,2) \cup (2,\infty)",
            r"\varnothing",
        ),
        // Power-aligned bases in quotient: log_4(x) / log_2(3) = 1 => x = 9
        (r"\frac{\log_4 x}{\log_2 3} = 1", r"(0,\infty)", r"\{9\}"),
    ])
}

#[test]
fn surd_base_and_shared_arg_constant_base_logs() -> Result<()> {
    solves(&[
        // Surd-base decreasing base: log_{2-sqrt(3)}(x) >= 1 => (0, 2 - sqrt(3)]
        (
            r"\log_{2-\sqrt{3}} x \ge 1",
            r"(0,\infty)",
            r"(0,2-\sqrt{3}]",
        ),
        // Surd-base conjugate alignment: log_{7+4\sqrt{3}} x + log_{2-\sqrt{3}} x = 1
        (
            r"\log_{7+4\sqrt{3}} x + \log_{2-\sqrt{3}} x = 1",
            r"(0,\infty)",
            r"\{7-\sqrt{48}\}",
        ),
        // Bezout (2, 3) surd-base alignment: b1 = (1+sqrt(2))^2, b2 = (1+sqrt(2))^3
        (
            r"\log_{3+2\sqrt{2}} x - \frac{3}{2}\log_{7+5\sqrt{2}} x = 0",
            r"(0,\infty)",
            r"(0,\infty)",
        ),
        // Pure radical base a = 0 reduces to Prim: log_{\sqrt{2}} x + log_2 x = 3 => {2}
        (r"\log_{\sqrt{2}} x + \log_2 x = 3", r"(0,\infty)", r"\{2\}"),
        // Surd-base with negative denominator branch (x < 3): log_{2+\sqrt{3}}((x-3)/(x-5)) >= 1
        (
            r"\log_{2+\sqrt{3}}\left(\frac{x-3}{x-5}\right) \ge 1",
            r"(-\infty,3) \cup (5,\infty)",
            r"(5,4+\sqrt{3}]",
        ),
        // Constant surd collapse after merge: log_{5+\sqrt{3}} 2 + log_{5+\sqrt{3}}(14+5\sqrt{3}) = 2
        (
            r"\log_{4-\frac{x^2}{2}}\left(55-\frac{x^2}{2}+\frac{x}{2}\right) \le \frac{2}{\log_{5+\sqrt{3}} 2 + \log_{5+\sqrt{3}}(14+5\sqrt{3})}",
            r"(-\sqrt{8},-\sqrt{6}) \cup (-\sqrt{6},\sqrt{6}) \cup (\sqrt{6},\sqrt{8})",
            r"(-\sqrt{8},-\sqrt{6}) \cup (\sqrt{6},\sqrt{8})",
        ),
        // Shared-argument mixed-sign bases: 2*log_2(x) - 3*log_3(x) > 0 => (1, inf)
        (r"2\log_2 x - 3\log_3 x > 0", r"(0,\infty)", r"(1,\infty)"),
        // Shared-argument reversed sign: 3*log_2(x) - 5*log_3(x) > 0 => (0, 1)
        (r"3\log_2 x - 5\log_3 x > 0", r"(0,\infty)", r"(0,1)"),
        // Shared-argument even power preserves negative branch: log_2(x^2) + log_3(x^2) > 0
        (
            r"\log_2(x^2) + \log_3(x^2) > 0",
            r"(-\infty,0) \cup (0,\infty)",
            r"(-\infty,-1) \cup (1,\infty)",
        ),
        // Exact cancellation before sign-only: (log_2 x + log_3 x) - log_2 x = 1 => {3}
        (
            r"(\log_2 x + \log_3 x) - \log_2 x = 1",
            r"(0,\infty)",
            r"\{3\}",
        ),
        // Exact cancellation of nested sum: (log_2 x + log_3 x) + (log_2 x - 2\log_3 x) > 0 => (1, inf)
        (
            r"(\log_2 x + \log_3 x) + (\log_2 x - 2\log_3 x) > 0",
            r"(0,\infty)",
            r"(1,\infty)",
        ),
        // Negative surd base => empty domain
        (r"\log_{1-\sqrt{2}} x = 1", r"\varnothing", r"\varnothing"),
    ])
}

#[test]
fn homogeneous_degree_two_log_forms_and_fail_closed_refusals() -> Result<()> {
    solves(&[
        // Homogeneous degree-2 with v = 0 inside domain (x = 2 MUST be included!):
        // 2*log_2(x)^2 - 5*log_2(x)*log_2(x-1) + 2*log_2(x-1)^2 > 0
        (
            r"2(\log_2 x)^2 - 5\log_2 x \cdot \log_2(x-1) + 2(\log_2(x-1))^2 > 0",
            r"(1,\infty)",
            r"(1,\frac{3}{2}+\sqrt{\frac{5}{4}})",
        ),
        // Asymmetric homogeneous degree-2 (tests u/v order): 2u^2 - 3uv + v^2 = (2u-v)(u-v) = 0
        // u = log_2(x), v = log_2(3x-2): u=v => x=1; 2u=v => x^2=3x-2 => x in {1, 2}
        (
            r"2(\log_2 x)^2 - 3\log_2 x \cdot \log_2(3x-2) + (\log_2(3x-2))^2 = 0",
            r"(\frac{2}{3},\infty)",
            r"\{1,2\}",
        ),
        // Homogeneous degree-2 definite (Delta < 0) with common zero at x = 1!
        (
            r"(\log_2 x)^2 + \log_2 x \cdot \log_3 x + (\log_3 x)^2 > 0",
            r"(0,\infty)",
            r"(0,1) \cup (1,\infty)",
        ),
        (
            r"(\log_2 x)^2 + \log_2 x \cdot \log_3 x + (\log_3 x)^2 \le 0",
            r"(0,\infty)",
            r"\{1\}",
        ),
        // Definite without common zero keeps narrow domain (5, inf)
        (
            r"(\log_2 x)^2 + \log_2 x \cdot \log_3(x-5) + (\log_3(x-5))^2 > 0",
            r"(5,\infty)",
            r"(5,\infty)",
        ),
        // Degenerate b = 0 difference of squares: log_2(x)^2 - 4*log_3(x)^2 >= 0
        (
            r"(\log_2 x)^2 - 4(\log_3 x)^2 \ge 0",
            r"(0,\infty)",
            r"\{1\}",
        ),
        // Degenerate a = 0: log_2(x)*log_3(x) - log_3(x)^2 >= 0 => (0, inf)
        (
            r"\log_2 x \cdot \log_3 x - (\log_3 x)^2 \ge 0",
            r"(0,\infty)",
            r"(0,\infty)",
        ),
        // Proportional arguments in homogeneous quadratic:
        // (4/3)(log_3((5x-6)^3))^2 - log_3((5x-6)^3)*log_3(x^6) = -6*(log_3(1/x))^2 => {36/25, 3/2}
        (
            r"\frac{4}{3}\left(\log_3\left((5x-6)^3\right)\right)^2 - \left(\log_3\left((5x-6)^3\right)\right)\log_3(x^6) = -6\left(\log_3\left(\frac{1}{x}\right)\right)^2",
            r"(\frac{6}{5},\infty)",
            r"\{\frac{36}{25},\frac{3}{2}\}",
        ),
    ])
}

#[test]
fn fail_closed_log_law_refusals() {
    // Fail-closed refusals (transcendental / non-square Delta / DoS / mixed 3-base signs / non-pole recip):
    let s = Session::default();
    for bad in [
        r"\log_2 x + \log_3 x - 1 = 0",
        r"(\log_2 x + \log_3 x)(x - 2) + 1 = 0",
        r"\log_2 x + \log_3 x - \log_5 x > 0",
        r"1000000000\log_2 x - 1000000001\log_3 x > 0",
        r"(\log_{2+\sqrt{3}} x)^2 = 2",
        r"(\log_2 x)^2 - \log_2 x \cdot \log_3 x - (\log_3 x)^2 > 0",
        r"2(\log_2 x)^2 - 5\log_2 x \cdot \log_3 x + 2(\log_3 x)^2 - 1 = 0",
        r"\frac{1}{1+\log_2 x} + \frac{1}{1+\log_3 x} = 2",
    ] {
        let b = &mut s.budget();
        assert!(
            s.solve(bad, b).is_err(),
            "expected fail-closed refusal for {bad}"
        );
    }
}
