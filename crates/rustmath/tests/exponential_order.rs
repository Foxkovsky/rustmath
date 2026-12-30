//! Checked real-line order for exponential expressions, rational functions of
//! a primitive exponential base, homogeneous exponential sums, variable-base
//! exponentials, and mixed factored products/quotients.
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
fn single_base_non_affine_and_polynomial_exponentials() -> Result<()> {
    solves(&[
        (r"2^{x^2-5}>4^{x-1}", REAL, r"(-\infty,-1) \cup (3,\infty)"),
        (
            r"2^{x^2-5}-4^{x-1}>0",
            REAL,
            r"(-\infty,-1) \cup (3,\infty)",
        ),
        (
            r"2^{x^2-3}>4^{x-1}",
            REAL,
            r"(-\infty,1-\sqrt{2}) \cup (1+\sqrt{2},\infty)",
        ),
        (r"2^{x^2}\cdot 4^x=8", REAL, r"\{-3,1\}"),
        (r"(1/2)^x<4", REAL, r"(-2,\infty)"),
        (
            r"4^x-5\cdot 2^x+4\ge 0",
            REAL,
            r"(-\infty,0] \cup [2,\infty)",
        ),
        (r"2^{2x+1}-5\cdot 2^x+2=0", REAL, r"\{-1,1\}"),
        (r"4^{x+1/2}-3\cdot 2^{x+1}+4=0", REAL, r"\{0,1\}"),
        (r"2^{x+1/2}-2^{x-1/2}=2", REAL, r"\{\frac{3}{2}\}"),
        (r"2^x\le 0", REAL, EMPTY),
        (r"4^x-2^x+1>0", REAL, REAL),
        (r"(2^x-2)^2>0", REAL, r"(-\infty,1) \cup (1,\infty)"),
        (r"(2^x-2)^2\le 0", REAL, r"\{1\}"),
        (r"(2^x)^{1000}>0", REAL, REAL),
        (r"2^x\cdot 3^x=36", REAL, r"\{2\}"),
    ])
}

#[test]
fn rational_homogeneous_and_algebraic_exponent_exponentials() -> Result<()> {
    solves(&[
        (
            r"\frac{4^x-4}{2^x-2}=4",
            r"(-\infty,1) \cup (1,\infty)",
            EMPTY,
        ),
        (
            r"\frac{3}{2^x-2}\le\frac{2}{2^x-4}",
            r"(-\infty,1) \cup (1,2) \cup (2,\infty)",
            r"(-\infty,1) \cup (2,3]",
        ),
        (
            r"2\cdot 9^x-5\cdot 6^x+3\cdot 4^x>0",
            REAL,
            r"(-\infty,0) \cup (1,\infty)",
        ),
        (r"8^x-12^x+18^x-27^x=0", REAL, r"\{0\}"),
        (
            r"4^{\sqrt{x+1}}-5\cdot 2^{\sqrt{x+1}}+4\le 0",
            r"[-1,\infty)",
            r"[-1,3]",
        ),
        (
            r"2^{\sqrt{x+1}+1}-2^{\sqrt{x+1}}=2",
            r"[-1,\infty)",
            r"\{0\}",
        ),
        (r"2^{|x-1|}>4", REAL, r"(-\infty,-1) \cup (3,\infty)"),
        (
            r"3^{1/(x-2)}\ge 9",
            r"(-\infty,2) \cup (2,\infty)",
            r"(2,\frac{5}{2}]",
        ),
    ])
}

#[test]
fn roots_of_exponentials_and_domain_counterexamples() -> Result<()> {
    solves(&[
        (
            r"1^{1/x}=1",
            r"(-\infty,0) \cup (0,\infty)",
            r"(-\infty,0) \cup (0,\infty)",
        ),
        (r"1^{\sqrt{x}}=1", r"[0,\infty)", r"[0,\infty)"),
        (r"(2^x-2^x)^0=1", EMPTY, EMPTY),
        (
            r"(2^x-2)^0=1",
            r"(-\infty,1) \cup (1,\infty)",
            r"(-\infty,1) \cup (1,\infty)",
        ),
        (r"\sqrt{4^x}=8", REAL, r"\{3\}"),
        (r"\sqrt[3]{8^x}=4", REAL, r"\{2\}"),
        (r"(2^{x+1})^{1/2}=4", REAL, r"\{3\}"),
        (r"(2^x)^{x-1}=4", REAL, r"\{-1,2\}"),
        // Regression tests from independent review and archive:
        (r"\frac{2^{x^2}}{6^{x^2}}-\frac{2^x}{6^x}>0", REAL, r"(0,1)"),
        (
            r"2^{\frac{x^2-1}{x-1}}+2^{x+1}=8",
            r"(-\infty,1) \cup (1,\infty)",
            EMPTY,
        ),
        (
            r"2^{\frac{x^2-1}{x-1}}(2^{x+1}+1)=6",
            r"(-\infty,1) \cup (1,\infty)",
            r"\{0\}",
        ),
        (r"4^x-2^x=56", REAL, r"\{3\}"),
        (r"2^{2x+1}-1<2^{x+1}-1", REAL, r"(-\infty,0)"),
        (r"7^{-x}-3\cdot 7^{1+x}>4", REAL, r"(-\infty,-1)"),
        (r"5^x-3^{x+1}>2(5^{x-1}-3^{x-2})", REAL, r"(3,\infty)"),
        (r"10^{1+x^2}-10^{1-x^2}=99", REAL, r"\{-1,1\}"),
        (
            r"((((x-1)(2^x-4))^2)^2)^2>0",
            REAL,
            r"(-\infty,1) \cup (1,2) \cup (2,\infty)",
        ),
        (r"x^x=1", r"(0,\infty)", r"\{1\}"),
        (r"x^{2x}=1", r"(0,\infty)", r"\{1\}"),
    ])?;
    let s = Session::default();
    for unsupported in [r"(-2)^x=4", r"(-2)^{2x}=4", r"0^x=0"] {
        let b = &mut s.budget();
        assert!(
            s.solve(unsupported, b).is_err(),
            "ambiguous non-positive base power must decline fail-closed: {unsupported}"
        );
    }
    Ok(())
}

#[test]
fn mixed_factored_and_transcendental_declines_fail_closed() -> Result<()> {
    solves(&[
        (r"(x^2-4)(2^x-8)\le 0", REAL, r"(-\infty,-2] \cup [2,3]"),
        (
            r"\frac{2^x-4}{x-1}\ge 0",
            r"(-\infty,1) \cup (1,\infty)",
            r"(-\infty,1) \cup [2,\infty)",
        ),
        (r"(2^x-4)(3^x-9)\ge 0", REAL, REAL),
        (r"x^2\cdot 3^x-3^{x+1}\le 0", REAL, r"[-\sqrt{3},\sqrt{3}]"),
        (r"x^2\cdot 3^x\le 3^{x+1}", REAL, r"[-\sqrt{3},\sqrt{3}]"),
        (
            r"\frac{x^2-1}{x-1}\cdot 2^x-2^{x+1}=0",
            r"(-\infty,1) \cup (1,\infty)",
            EMPTY,
        ),
    ])?;
    let s = Session::default();
    for unsupported in [
        r"4^{x+1/2}-3\cdot 2^{x+1}+2=0",
        r"2^{2x}-5\cdot 2^x+6=0",
        r"\frac{2^x-3}{2^x-3}=1",
        r"2^{x+1/2}+2^x=3",
        r"2^x+3^x=6",
        r"\sqrt{5}\cdot 4^x\le \sqrt{2}\cdot 9^x",
        r"(x\cdot 2^x)^3-x\cdot 2^x=0",
    ] {
        let b = &mut s.budget();
        assert!(
            s.solve(unsupported, b).is_err(),
            "transcendental root must decline fail-closed: {unsupported}"
        );
    }
    Ok(())
}

#[test]
fn factored_const_power_ratios_and_domain_holes() -> Result<()> {
    solves(&[
        (
            r"\sqrt{3}\cdot 4^x\le \sqrt{2}\cdot 9^x",
            REAL,
            r"[\frac{1}{4},\infty)",
        ),
        (
            r"\sqrt{3}\cdot 4^x-\sqrt{2}\cdot 9^x\le 0",
            REAL,
            r"[\frac{1}{4},\infty)",
        ),
        (r"-\sqrt{3}\cdot 4^x\le \sqrt{2}\cdot 9^x", REAL, REAL),
        (
            r"3\cdot\sqrt{3}\cdot 4^x\le 2\cdot\sqrt{2}\cdot 9^x",
            REAL,
            r"[\frac{3}{4},\infty)",
        ),
        (r"\sqrt{2}\cdot 2^x=8", REAL, r"\{\frac{5}{2}\}"),
        (r"2^x=\sqrt{8}", REAL, r"\{\frac{3}{2}\}"),
        (
            r"\sqrt{3}\cdot 4^{1/x}\le \sqrt{2}\cdot 9^{1/x}",
            r"(-\infty,0) \cup (0,\infty)",
            r"(0,4]",
        ),
        (
            r"3\cdot(x\cdot 2^x)-6\cdot(x\cdot 2^x)>0",
            REAL,
            r"(-\infty,0)",
        ),
        (
            r"\sqrt{x}\cdot 2^x-\sqrt{x}\cdot 2^x\le 0",
            r"[0,\infty)",
            r"[0,\infty)",
        ),
        (
            r"2^x-2^{\frac{x^2-x}{x-1}}\le 0",
            r"(-\infty,1) \cup (1,\infty)",
            r"(-\infty,1) \cup (1,\infty)",
        ),
        (
            r"2^{\frac{1}{x-1}}\cdot 2^{-\frac{1}{x-1}}-2^x\le 0",
            r"(-\infty,1) \cup (1,\infty)",
            r"[0,1) \cup (1,\infty)",
        ),
        (r"\sqrt{2}\cdot 2^x-2^{x+1/2}=0", REAL, REAL),
        (
            r"(2^{x+1/2}\cdot 2^{-x+1/2}-2^x)+2^{x-1}\le 0",
            REAL,
            r"[2,\infty)",
        ),
        (
            r"\frac{1}{\sqrt[5]{32}}\cdot 2^{2x}>2^{x+3}",
            REAL,
            r"(4,\infty)",
        ),
    ])?;
    Ok(())
}

#[test]
fn tampered_exponential_certificates_are_rejected() -> Result<()> {
    let s = Session::default();
    let cases = [
        (r"2^x-4>0", "\"2\"", "\"3\""),
        (r"\frac{4^x-4}{2^x-2}=4", "\"1\"", "\"5\""),
        (
            r"(2^x-2^x)^0=1",
            "\"left\":\"undefined\"",
            "\"left\":\"true\"",
        ),
        (r"2\cdot 9^x-5\cdot 6^x+3\cdot 4^x>0", "\"1\"", "\"2\""),
    ];
    for (expr, needle, replacement) in cases {
        let b = &mut s.budget();
        let checked = s.solve(expr, b)?;
        let wire = checked.export(b)?;
        let tampered = wire.replacen(needle, replacement, 1);
        assert_ne!(tampered, wire, "test must actually mutate witness: {expr}");
        let q = Query::solve(&checked.statement().left);
        assert!(
            s.verify_certificate(q, &tampered, b).is_err(),
            "tampered witness must be rejected: {expr}"
        );
    }
    Ok(())
}

#[test]
fn integer_powers_of_sums_keep_zeros_poles_and_parity() -> Result<()> {
    const NO_TWO: &str = r"(-\infty,2) \cup (2,\infty)";
    solves(&[
        (r"(3^x+4^x-5^x)^0>0", NO_TWO, NO_TWO),
        (r"0\cdot(3^x+4^x-5^x)^{-2}=0", NO_TWO, NO_TWO),
        (r"((3^x+4^x-5^x)^{-1})^{-1}\ge0", NO_TWO, r"(-\infty,2)"),
        (r"((3^x+4^x-5^x)^2)^3>0", REAL, NO_TWO),
        (r"(-(3^x+4^x-5^x))^{-3}>0", NO_TWO, r"(2,\infty)"),
        (r"1/((3^x+4^x-5^x)^{-2})=0", NO_TWO, EMPTY),
    ])
}

#[test]
fn translated_dominance_bounds_the_entire_sum() -> Result<()> {
    solves(&[
        (r"15\cdot2^x-10\cdot3^x+6\cdot5^x=0", REAL, EMPTY),
        (r"2\cdot2^x+5\cdot5^x>3\cdot3^x", REAL, REAL),
        (r"15\cdot68^x+6\cdot425^x>10\cdot153^x", REAL, REAL),
        (r"10\cdot153^x-6\cdot425^x-15\cdot68^x<0", REAL, REAL),
        (
            r"1155\cdot2^x-770\cdot3^x+462\cdot5^x-330\cdot7^x+210\cdot11^x>0",
            REAL,
            REAL,
        ),
        (
            r"15\cdot2^{1/x}-10\cdot3^{1/x}+6\cdot5^{1/x}>0",
            r"(-\infty,0) \cup (0,\infty)",
            r"(-\infty,0) \cup (0,\infty)",
        ),
        (
            r"2\cdot2^{\sqrt{x}}-3\cdot3^{\sqrt{x}}+5\cdot5^{\sqrt{x}}>0",
            r"[0,\infty)",
            r"[0,\infty)",
        ),
        (r"\frac{1}{15\cdot2^x-10\cdot3^x+6\cdot5^x}>0", REAL, REAL),
    ])
}

#[test]
fn replay_checks_both_orders_at_a_proposed_level()
-> std::result::Result<(), Box<dyn std::error::Error>> {
    use serde_json::{Value, json};
    let s = Session::default();
    let b = &mut s.budget();
    let proof = s.solve(r"15\cdot2^x-10\cdot3^x+6\cdot5^x>0", b)?;
    let wire: Value = serde_json::from_str(&proof.export(b)?)?;
    assert_eq!(wire["witness"]["levels"], json!(["1"]));
    for levels in [json!([]), json!(["-1"]), json!(["2"]), json!(["1/2"])] {
        let mut bad = wire.clone();
        bad["witness"]["levels"] = levels;
        assert!(
            s.verify_certificate(
                Query::solve(&proof.statement().left),
                &bad.to_string(),
                &mut s.budget()
            )
            .is_err()
        );
    }
    for expr in [r"2^x+5^x=2\cdot3^x", r"5\cdot2^x+5^x-5\cdot3^x=0"] {
        assert!(
            matches!(
                s.solve(expr, &mut s.budget()),
                Err(rustmath::Error::Unsupported(_))
            ),
            "{expr}"
        );
    }
    Ok(())
}

#[test]
fn binomial_denominators_keep_their_full_sign() -> Result<()> {
    solves(&[
        (
            r"\frac{15625\cdot5^x}{729\cdot3^x+117649\cdot7^x}=1",
            REAL,
            EMPTY,
        ),
        (r"1-\frac{10\cdot3^x}{15\cdot2^x+6\cdot5^x}>0", REAL, REAL),
        (r"\frac{5^x}{3^x+4^x}\le1", REAL, r"(-\infty,2]"),
        (r"\frac{1}{3^x+4^x}=5^{-x}", REAL, r"\{2\}"),
        (
            r"\frac{3^x}{5^x-4^x}\le1",
            r"(-\infty,0) \cup (0,\infty)",
            r"(-\infty,0) \cup [2,\infty)",
        ),
        (
            r"1-\frac{3^x}{5^x-4^x}<0",
            r"(-\infty,0) \cup (0,\infty)",
            r"(0,2)",
        ),
        (
            r"\frac{5^x}{3^x-4^x}>0",
            r"(-\infty,0) \cup (0,\infty)",
            r"(-\infty,0)",
        ),
    ])
}

#[test]
fn separated_quotients_cannot_restore_cancelled_points() -> Result<()> {
    const NO_ZERO_OR_TWO: &str = r"(-\infty,0) \cup (0,2) \cup (2,\infty)";
    solves(&[
        (
            r"\frac{3^x\cdot(25\cdot4^x-16\cdot5^x)}{(5^x-4^x)\cdot(25\cdot4^x-16\cdot5^x)}\le1",
            NO_ZERO_OR_TWO,
            r"(-\infty,0) \cup (2,\infty)",
        ),
        (
            r"(\frac{3^x}{5^x-4^x}-1)^0>0",
            NO_ZERO_OR_TWO,
            NO_ZERO_OR_TWO,
        ),
        (
            r"\frac{3^{1/x}}{5^{1/x}-4^{1/x}}\le1",
            r"(-\infty,0) \cup (0,\infty)",
            r"(-\infty,0) \cup (0,\frac{1}{2}]",
        ),
        (
            r"\frac{3^{(x^2-1)/(x-1)}}{5^{(x^2-1)/(x-1)}-4^{(x^2-1)/(x-1)}}\le1",
            r"(-\infty,-1) \cup (-1,1) \cup (1,\infty)",
            r"(-\infty,-1) \cup (1,\infty)",
        ),
        (
            r"\frac{3^x-5^x}{5^x-4^x}<-1",
            r"(-\infty,0) \cup (0,\infty)",
            r"(-\infty,0) \cup (0,\infty)",
        ),
    ])
}
