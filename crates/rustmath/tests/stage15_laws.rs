//! Stage 15 end-to-end integration tests:
//! Law A1 (`VarExp` in `LinCombo` with cell-by-cell sign dispatch),
//! Law A2 (base-swap `a^{log_c b} = b^{log_c a}`),
//! Law B (algebraic-denominator `Factored` lifting in `LinCombo`),
//! Law C (homogeneous degree-2 logarithmic quotients).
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
fn law_a_varexp_lin_combo_and_base_swap() -> Result<()> {
    solves(&[
        // Law A1: cell-by-cell sign dispatch preserves alg_1 == 0 root x = 3!
        (
            r"(x - 3) x^{\log_2 x} - 2(x - 3) = 0",
            r"(0,\infty)",
            r"\{\frac{1}{2},2,3\}",
        ),
        // Law A1: cancellation preserves x > 0 domain!
        (
            r"x^{\log_2 x} - x^{\log_2 x} = 0",
            r"(0,\infty)",
            r"(0,\infty)",
        ),
        // Law A1: same-sign terms need no log comparison
        (r"x^{\log_2 x} + 2 > 0", r"(0,\infty)", r"(0,\infty)"),
        // Law A1: sign flip across zero of alg_1 = alg_2 = x - 2
        (
            r"(x - 2) x^{\log_2 x} + (x - 2) > 0",
            r"(0,\infty)",
            r"(2,\infty)",
        ),
        // Law A1 (M1): strictly positive on x > 0 even when ratio = -x/(x^2+1) is non-constant
        (r"(x^2 + 1) x^x + x > 0", r"(0,\infty)", r"(0,\infty)"),
        // Law A2: base-swap x^{log_2 5} + 5^{log_2 x} = 50 => {4}
        (r"x^{\log_2 5} + 5^{\log_2 x} = 50", r"(0,\infty)", r"\{4\}"),
        // Law A2 (B7): even-power base preserves negative branch x = -2!
        (
            r"(x^2)^{\log_2 3} = 9",
            r"(-\infty,0) \cup (0,\infty)",
            r"\{-2,2\}",
        ),
        // Law A2 (B7): fractional shift c0 = 1/2 uses |x|, keeping x = -2!
        (
            r"(x^2)^{\frac{1}{2} + \log_2 3} = 2 \cdot 3^{\log_2(x^2)}",
            r"(-\infty,0) \cup (0,\infty)",
            r"\{-2,2\}",
        ),
        // Law A2 (B5): masked constant arg preserves hole x != 2
        (
            r"x^{\log_2\frac{3(x - 2)}{x - 2}} = 3",
            r"(0,2) \cup (2,\infty)",
            r"\varnothing",
        ),
        // Law A2: affine shift x^{1 + log_2 3} = 3^{2 + log_2 x} => {9}
        (
            r"x^{1 + \log_2 3} = 3^{2 + \log_2 x}",
            r"(0,\infty)",
            r"\{9\}",
        ),
        // Law A2: reciprocal constant arg x^{log_2(1/3)} = 1/9 => {4}
        (
            r"x^{\log_2\frac{1}{3}} = \frac{1}{9}",
            r"(0,\infty)",
            r"\{4\}",
        ),
        // Law A2: exact cancellation preserves x > 0
        (
            r"x^{\log_3 5} - 5^{\log_3 x} = 0",
            r"(0,\infty)",
            r"(0,\infty)",
        ),
    ])
}

#[test]
fn law_b_algebraic_den_factored_lifting() -> Result<()> {
    solves(&[
        // Common algebraic denominators with exponential numerator: pole x = 1 excluded!
        (
            r"\frac{2^x}{x - 1} + \frac{2^x}{x + 1} = \frac{4x}{x^2 - 1}",
            r"(-\infty,-1) \cup (-1,1) \cup (1,\infty)",
            r"\{0\}",
        ),
        // Cancellation keeps pole x = 1
        (
            r"\frac{x - 1}{x - 1} \cdot 2^x - 2^x = 0",
            r"(-\infty,1) \cup (1,\infty)",
            r"(-\infty,1) \cup (1,\infty)",
        ),
        // Zero numerator still excludes pole x = 2
        (
            r"\frac{0 \cdot 2^x}{x - 2} + 2^x = 2",
            r"(-\infty,2) \cup (2,\infty)",
            r"\{1\}",
        ),
    ])
}

#[test]
fn law_c_homogeneous_degree2_log_quotients() -> Result<()> {
    solves(&[
        // u/v + v/u >= 2: sign flips across pole x = 1/2
        (
            r"\frac{\log_2(2x)}{\log_2(x+1)} + \frac{\log_2(x+1)}{\log_2(2x)} \ge 2",
            r"(0,\frac{1}{2}) \cup (\frac{1}{2},\infty)",
            r"(\frac{1}{2},\infty)",
        ),
        // u/v + v/u = 5/2 => u = 2v => x + 4 = (x - 2)^2 => x = 5
        (
            r"\frac{\log_2(x+4)}{\log_2(x-2)} + \frac{\log_2(x-2)}{\log_2(x+4)} = \frac{5}{2}",
            r"(2,3) \cup (3,\infty)",
            r"\{5\}",
        ),
        // Definite quadratic numerator u^2 - uv + v^2 > 0 => sign(u*v) > 0 => (3, inf)
        (
            r"\frac{\log_2(x+4)}{\log_2(x-2)} + \frac{\log_2(x-2)}{\log_2(x+4)} > 1",
            r"(2,3) \cup (3,\infty)",
            r"(3,\infty)",
        ),
        // Exact cancellation preserves denominator pole x = 1
        (
            r"\frac{\log_2(x+1)}{\log_2 x} - \frac{\log_2(x+1)}{\log_2 x} = 0",
            r"(0,1) \cup (1,\infty)",
            r"(0,1) \cup (1,\infty)",
        ),
        // Law C (B1): shifted denominators log_2(x)+1 vs log_2(x)+2 must NOT collapse to 0!
        (
            r"\frac{1}{\log_2 x + 1} - \frac{1}{\log_2 x + 2} = 0",
            r"(0,\frac{1}{4}) \cup (\frac{1}{4},\frac{1}{2}) \cup (\frac{1}{2},\infty)",
            r"\varnothing",
        ),
        // SameBase fractional power inside log_27: 27*x^{log_27(x)} = x^{10/3} => {3, 19683}
        (
            r"27 \cdot x^{\log_{27} x} = x^{\frac{10}{3}}",
            r"(0,\infty)",
            r"\{3,19683\}",
        ),
        // Even fractional power inside log: log_2(x^{10/3}) = 10/3 => {-2, 2}
        (
            r"\log_2(x^{\frac{10}{3}}) = \frac{10}{3}",
            r"(-\infty,0) \cup (0,\infty)",
            r"\{-2,2\}",
        ),
    ])
}
