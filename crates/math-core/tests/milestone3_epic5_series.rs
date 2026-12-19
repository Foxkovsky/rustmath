//! Infinite series: exact tail certificates and forged classifications.
#![allow(clippy::unwrap_used)]
use math_core::ast::{Answer, Confidence, ConvergenceVerdict as V, Opts};
use math_core::{parse_protocol, solve, to_expr_for_solve, verify};

fn checked(
    m: i64,
    body: &str,
    complex: bool,
    v: V,
) -> Result<Option<math_core::Expr>, &'static str> {
    let text = format!(r"{{sigma_def({{n}},{{{m}}},{{\infty}},{{{body}}})}}");
    let e = to_expr_for_solve(&parse_protocol(&text).unwrap()).unwrap();
    let mut s = solve(&e, &Opts::new().with_allow_complex(complex)).unwrap();
    assert!(
        verify(&s).passed() && s.confidence == Confidence::Proved,
        "{body}"
    );
    let Answer::Series(a) = &mut s.answer else {
        return Err("missing verdict");
    };
    assert_eq!(a.verdict, v, "{body}");
    let sum = a.sum.clone();
    a.verdict = if v == V::ConvergesAbsolutely {
        V::Diverges
    } else {
        V::ConvergesAbsolutely
    };
    assert!(!verify(&s).passed(), "{body}");
    Ok(sum)
}

#[test]
fn complex_modulus_and_geometric_start() {
    for (m, body, v) in [
        (0, r"(frac({1+\i},{2}))^n", V::ConvergesAbsolutely),
        (2, r"(frac({1+\i},{2}))^n", V::ConvergesAbsolutely),
        (
            1,
            r"frac({cos({root2({n})})+\i*sin({root2({n})})},{n^2})",
            V::ConvergesAbsolutely,
        ),
        (1, r"frac({(2+\i)^n},{n*2^n})", V::Diverges),
        (1, r"(\i)^n", V::Diverges),
    ] {
        let sum = checked(m, body, true, v).unwrap();
        if m == 0 {
            assert_eq!(
                sum,
                Some(math_core::Expr::add(vec![
                    math_core::Expr::int(1),
                    math_core::Expr::Const(math_core::MathConst::I)
                ]))
            );
        }
        let text = format!(r"{{sigma_def({{n}},{{{m}}},{{\infty}},{{{body}}})}}");
        let e = to_expr_for_solve(&parse_protocol(&text).unwrap()).unwrap();
        assert!(solve(&e, &Opts::new()).is_err());
    }
}
#[test]
fn growth_comparison_and_exact_tails() {
    for (m, body, v) in [
        (1, "3^(frac({1},{n}))", V::Diverges),
        (1, "(1+frac({1},{n}))^(n^2)", V::Diverges),
        (1, "frac({1},{2^n})*(1+frac({1},{n}))^(n^2)", V::Diverges),
        (
            1,
            "frac({1},{3^n})*(1+frac({1},{n}))^(n^2)",
            V::ConvergesAbsolutely,
        ),
        (1, "frac({3},{5^n+2})", V::ConvergesAbsolutely),
        (2, "frac({1},{2^n-3})", V::ConvergesAbsolutely),
        (1, "frac({1},{(n^3+10)^(frac({1},{4}))})", V::Diverges),
        (1, "frac({1},{root2({n})+root2({n-1})})", V::Diverges),
        (1, "ln({frac({n},{n+1})})", V::Diverges),
        (2, "frac({ln({n})},{n^2+1})", V::ConvergesAbsolutely),
        (1, "frac({ln({n})},{n})", V::Diverges),
        (1, "frac({atan({n})},{n^2+1})", V::ConvergesAbsolutely),
    ] {
        checked(m, body, false, v).unwrap();
    }
    for (term, expected) in [
        (r"\e^(-n)", r"{frac({\e},{\e-1})}"),
        ("frac({1},{2^n})+frac({1},{5^n})", "{frac({13},{4})}"),
    ] {
        let sum = checked(0, term, false, V::ConvergesAbsolutely)
            .unwrap()
            .unwrap();
        let target = to_expr_for_solve(&parse_protocol(expected).unwrap()).unwrap();
        assert_eq!(
            math_core::canon::canon(&sum).unwrap(),
            math_core::canon::canon(&target).unwrap()
        );
    }
}
#[test]
fn shifted_parity_requires_integer_offset() {
    for (term, v) in [
        (
            "(-1)^(n+1)*frac({2n+1},{n*(n+1)})",
            V::ConvergesConditionally,
        ),
        ("(-1)^(n-1)*frac({1},{n^2+1})", V::ConvergesAbsolutely),
        ("(-1)^(3-n)*frac({1},{n})", V::ConvergesConditionally),
    ] {
        checked(1, term, false, v).unwrap();
    }
    for body in [
        "(-1)^(n+0.5)*frac({1},{n})",
        "(-1)^(n+1)*frac({1},{n-1})",
        "(-1)^n*(-1)^(n+1)*frac({1},{n})",
    ] {
        let text = format!(r"{{sigma_def({{n}},{{1}},{{\infty}},{{{body}}})}}");
        let e = to_expr_for_solve(&parse_protocol(&text).unwrap()).unwrap();
        assert!(
            !matches!(solve(&e,&Opts::new()),Ok(s) if matches!(&s.answer,Answer::Series(a) if a.verdict!=V::Diverges))
        );
    }
}
