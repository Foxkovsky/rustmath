//! Coverage and soundness tests for extended power-series radius and interval solving.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, Bound, Confidence, Endpoint, Expr, Interval, Opts, SymbolId, to_expr,
};
use math_core::canon::canon;
use math_core::engine::solve;
use math_core::parser::parse_protocol;
use math_core::verify;

fn parse_p(proto: &str) -> Expr {
    let node =
        parse_protocol(proto).unwrap_or_else(|e| panic!("parse failed for `{proto}`: {e:?}"));
    to_expr(&node).unwrap_or_else(|e| panic!("convert failed for `{proto}`: {e:?}"))
}

fn psum(body: &str, var: &str, lower: i64) -> Expr {
    Expr::sum(
        parse_p(body),
        SymbolId::new(var),
        Expr::int(lower),
        Expr::infinity(),
    )
}

fn solve_series(body: &str, var: &str, lower: i64) -> (Expr, Interval) {
    let expr = psum(body, var, lower);
    let sol =
        solve(&expr, &Opts::new()).unwrap_or_else(|e| panic!("solve failed for `{body}`: {e:?}"));
    let rep = verify(&sol);
    assert!(
        rep.passed(),
        "verify failed for `{body}`: {rep:?}\nanswer={:?}",
        sol.answer
    );
    assert_eq!(sol.confidence, Confidence::Proved, "not proved: `{body}`");
    let Answer::Series(s) = sol.answer else {
        panic!("expected Answer::Series for `{body}`, got {:?}", sol.answer);
    };
    (s.radius.expect("radius"), s.interval.expect("interval"))
}

fn assert_finite(
    body: &str,
    var: &str,
    lower: i64,
    exp_r: &str,
    exp_lo: (&str, bool),
    exp_hi: (&str, bool),
) {
    let (r, iv) = solve_series(body, var, lower);
    assert_eq!(
        canon(&r).unwrap(),
        canon(&parse_p(exp_r)).unwrap(),
        "radius mismatch for `{body}`"
    );
    let (Endpoint::Finite(lo), Endpoint::Finite(hi)) =
        (iv.lower().endpoint(), iv.upper().endpoint())
    else {
        panic!("expected finite endpoints for `{body}`, got {iv:?}");
    };
    assert_eq!(
        canon(lo).unwrap(),
        canon(&parse_p(exp_lo.0)).unwrap(),
        "lower endpoint mismatch for `{body}`"
    );
    assert_eq!(
        iv.lower().is_inclusive(),
        exp_lo.1,
        "lower inc mismatch for `{body}`"
    );
    assert_eq!(
        canon(hi).unwrap(),
        canon(&parse_p(exp_hi.0)).unwrap(),
        "upper endpoint mismatch for `{body}`"
    );
    assert_eq!(
        iv.upper().is_inclusive(),
        exp_hi.1,
        "upper inc mismatch for `{body}`"
    );
}

#[test]
fn power_series_infinite_and_zero_radius() {
    for (body, var, lower) in [
        (r"{frac({x^n},{factorial({n})})}", "n", 1),
        (r"{(-1)^n*frac({x^(2*n)},{factorial({2*n})})}", "n", 0),
        (r"{(-1)^n*frac({x^(2*n+1)},{factorial({2*n+1})})}", "n", 0),
        (r"{frac({x^n},{n^n})}", "n", 1),
        (r"{frac({x^n},{(ln({n}))^n})}", "n", 2),
        (
            r"{frac({(-1)^n*x^(2*n)},{(factorial({n}))^2*2^(2*n)})}",
            "n",
            0,
        ),
        (r"{frac({2^n*x^n},{factorial({n})})}", "n", 0),
    ] {
        let (r, iv) = solve_series(body, var, lower);
        assert!(
            r.is_pos_infinity(),
            "expected +inf radius for `{body}`, got {r:?}"
        );
        assert!(matches!(iv.lower().endpoint(), Endpoint::NegInf));
        assert!(matches!(iv.upper().endpoint(), Endpoint::PosInf));
    }

    for (body, var, lower) in [
        (r"{factorial({n})*x^n}", "n", 1),
        (r"{frac({factorial({n})},{10^n})*x^n}", "n", 0),
    ] {
        assert_finite(body, var, lower, "{0}", ("{0}", true), ("{0}", true));
    }
}

type FiniteCase<'a> = (
    &'a str,
    &'a str,
    i64,
    &'a str,
    (&'a str, bool),
    (&'a str, bool),
);

const FINITE_CASES: &[FiniteCase<'_>] = &[
    (r"{n*x^n}", "n", 1, "{1}", ("{-1}", false), ("{1}", false)),
    (r"{n^2*x^n}", "n", 1, "{1}", ("{-1}", false), ("{1}", false)),
    (
        r"{(n+1)*x^n}",
        "n",
        0,
        "{1}",
        ("{-1}", false),
        ("{1}", false),
    ),
    (
        r"{n*(x-1)^n}",
        "n",
        1,
        "{1}",
        ("{0}", false),
        ("{2}", false),
    ),
    (
        r"{frac({3^n*x^n},{n*4^n})}",
        "n",
        1,
        "{frac({4},{3})}",
        ("{frac({-4},{3})}", true),
        ("{frac({4},{3})}", false),
    ),
    (
        r"{frac({x^n},{n^2+1})}",
        "n",
        1,
        "{1}",
        ("{-1}", true),
        ("{1}", true),
    ),
    (
        r"{frac({x^n},{n*(n+1)})}",
        "n",
        1,
        "{1}",
        ("{-1}", true),
        ("{1}", true),
    ),
    (
        r"{frac({x^n},{1+n^3})}",
        "n",
        1,
        "{1}",
        ("{-1}", true),
        ("{1}", true),
    ),
    (
        r"{frac({(x+2)^n},{root2({n})})}",
        "n",
        1,
        "{1}",
        ("{-3}", true),
        ("{-1}", false),
    ),
    (
        r"{frac({(-1)^(n+1)*x^n},{root2({n})*2^n})}",
        "n",
        1,
        "{2}",
        ("{-2}", false),
        ("{2}", true),
    ),
    (
        r"{frac({x^(2*n)},{(n+1)*(n+2)*(n+3)})}",
        "n",
        1,
        "{1}",
        ("{-1}", true),
        ("{1}", true),
    ),
    (
        r"{frac({x^(2*k)},{2*k})}",
        "k",
        1,
        "{1}",
        ("{-1}", false),
        ("{1}", false),
    ),
    (
        r"{frac({x^(4*k)},{4*k})}",
        "k",
        1,
        "{1}",
        ("{-1}", false),
        ("{1}", false),
    ),
    (
        r"{frac({(factorial({n}))^2*x^n},{factorial({2*n})})}",
        "n",
        1,
        "{4}",
        ("{-4}", false),
        ("{4}", false),
    ),
    (
        r"{frac({(factorial({n}))^2*x^(2*n)},{factorial({2*n})})}",
        "n",
        1,
        "{2}",
        ("{-2}", false),
        ("{2}", false),
    ),
    (
        r"{frac({x^n},{ln({n+1})})}",
        "n",
        1,
        "{1}",
        ("{-1}", true),
        ("{1}", false),
    ),
    (
        r"{frac({ln({n})*x^n},{n})}",
        "n",
        1,
        "{1}",
        ("{-1}", true),
        ("{1}", false),
    ),
    (
        r"{frac({x^n},{n*(ln({n}))^2})}",
        "n",
        2,
        "{1}",
        ("{-1}", true),
        ("{1}", true),
    ),
];

#[test]
fn power_series_finite_radius_and_exact_endpoints() {
    for &(body, var, lower, r, lo, hi) in FINITE_CASES {
        assert_finite(body, var, lower, r, lo, hi);
    }
}

#[test]
fn power_series_tamper_rejected() {
    let expr = psum(r"{frac({x^(2*k)},{2*k})}", "k", 1);
    let mut sol = solve(&expr, &Opts::new()).unwrap();
    if let Answer::Series(ref mut s) = sol.answer {
        s.interval =
            Some(Interval::new(Bound::closed(Expr::int(-1)), Bound::open(Expr::int(1))).unwrap());
    }
    assert!(
        !verify(&sol).passed(),
        "tampered closed endpoint on x^(2k)/(2k) must fail!"
    );
}
