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
