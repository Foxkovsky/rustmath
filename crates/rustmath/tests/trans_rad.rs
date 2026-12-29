//! Stage 10 integration tests: checked `Abs`, `Sqrt`, and dyadic powers
//! over `LogRat` and `Exp` (`TransRad`).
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
fn sqrt_and_abs_over_log_rat() -> Result<()> {
    solves(&[
        // sqrt(1 + log_2 x) + sqrt(4 log_4 x - 2) = 4 => sqrt(1+t) + sqrt(2t-2) = 4 => t = 3 => x = 8
        (
            r"\sqrt{1 + \log_2 x} + \sqrt{4\log_4 x - 2} = 4",
            r"[2,\infty)",
            r"\{8\}",
        ),
        // 3 sqrt(log_3 x) - log_3(3x) - 1 = 0 => 3 sqrt(t) = t + 2 => t = 1 or 4 => x = 3, 81
        (
            r"3\sqrt{\log_3 x} - \log_3(3x) - 1 = 0",
            r"[1,\infty)",
            r"\{3,81\}",
        ),
        // Affine-aligned TransRad(Log) + TransRad(Log): sqrt(log_2(2x)) + sqrt(log_2 x) = 3
        // sqrt(t+1) + sqrt(t) = 3 => sqrt(t+1) - sqrt(t) = 1/3 => sqrt(t) = 4/3 => t = 16/9? Wait: use = 1 => t = 0 => x = 1!
        (
            r"\sqrt{\log_2(2x)} + \sqrt{\log_2 x} = 1",
            r"[1,\infty)",
            r"\{1\}",
        ),
        // sqrt(log_2(8x)) + sqrt(log_2 x) = 3 => sqrt(t+3) + sqrt(t) = 3 => t = 1 => x = 2
        (
            r"\sqrt{\log_2(8x)} + \sqrt{\log_2 x} = 3",
            r"[1,\infty)",
            r"\{2\}",
        ),
        // Non-unit p, k affine alignment: sqrt(log_2(4x^2)) + sqrt(log_2 x) = 3 => x = 2
        (
            r"\sqrt{\log_2(4x^2)} + \sqrt{\log_2 x} = 3",
            r"[1,\infty)",
            r"\{2\}",
        ),
        // Abs over LogRat:
        (r"|\log_2 x - 1| \le 2", r"(0,\infty)", r"[\frac{1}{2},8]"),
        // Dyadic power over LogRat:
        (r"(\log_2 x)^{3/2} = 8", r"[1,\infty)", r"\{16\}"),
        // Disjoint radical log domains (empty valid short-circuit):
        (
            r"\sqrt{\log_2 x - 1} + \sqrt{-\log_2 x} = 0",
            r"\varnothing",
            r"\varnothing",
        ),
    ])
}

#[test]
fn sqrt_and_abs_over_exp_and_factored_trap() -> Result<()> {
    solves(&[
        // Abs over Exp:
        (r"|2^x - 3| \le 1", r"\mathbb{R}", r"[1,2]"),
        (r"|2^x - 5| = 3", r"\mathbb{R}", r"\{1,3\}"),
        // Factored 0 * undefined trap: x = 1 MUST be excluded!
        (
            r"\sqrt{2^{x^2 - 4} - 1} \cdot (x^2 - 7x + 6) \le 0",
            r"(-\infty,-2] \cup [2,\infty)",
            r"\{-2\} \cup [2,6]",
        ),
        // Homogeneous Sqrt(Exp) + Exp (non-unit scale_base = 2, S_2 / S_1 = t):
        // U = t - 9/4 has rational-power root t = (3/2)^2 (x = 2); U^2 - G has disc < 0.
        (
            r"\sqrt{5\cdot 6^x - 2\cdot 9^x - 3\cdot 4^x} + 3^x < \frac{9}{4}\cdot 2^x",
            r"[0,1]",
            r"[0,1]",
        ),
        (
            r"\sqrt{2\cdot 25^x - 7\cdot 10^x + 5\cdot 4^x} + 5^x \le 5\cdot 2^{x-1}",
            r"(-\infty,0] \cup [1,\infty)",
            r"(-\infty,0] \cup \{1\}",
        ),
        // Scale product of Exp TransRad: (9^x - 4^x) = (5/4) * 4^x => (9/4)^x = 9/4 => x = 1
        (
            r"\sqrt{9^x - 4^x} \cdot \sqrt{9^x - 4^x} = \frac{5}{4} \cdot 4^x",
            r"[0,\infty)",
            r"\{1\}",
        ),
        // Reciprocal scale c / TransRad(Exp):
        (
            r"\frac{1}{\sqrt{4^x - 1}} \ge 1",
            r"(0,\infty)",
            r"(0,\frac{1}{2}]",
        ),
    ])
}
