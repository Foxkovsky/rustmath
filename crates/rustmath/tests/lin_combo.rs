//! Stage 13 integration tests: universal finite linear combinations (`LinCombo`),
//! rank-1 proportional-algebraic factoring, 4-term bilinear-exponential factoring,
//! rational-shift two-base exponentials, and cancelled-term domain-hole preservation.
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
fn rank1_algebraic_factoring_and_log_merge() -> Result<()> {
    solves(&[
        // (8 - x^3)(2^x - 2) <= 0 => (-inf, 1] U [2, inf)
        (
            r"2^{x+3} - x^3 \cdot 2^x \le 16 - 2x^3",
            r"\mathbb{R}",
            r"(-\infty,1] \cup [2,\infty)",
        ),
        // (x^4 - 81)(1 - 3^x) >= 0 => (-inf, -3] U [0, 3]
        (
            r"x^4 + 3^{x+4} \ge x^4 \cdot 3^x + 81",
            r"\mathbb{R}",
            r"(-\infty,-3] \cup [0,3]",
        ),
        // (x^2 - 9)(3^{x-2} - 3^{\sqrt{x}}) = 0 on [0, inf) => {3, 4}
        (
            r"x^2 \cdot 3^{x-2} + 3^{\sqrt{x}+2} = 3^x + x^2 \cdot 3^{\sqrt{x}}",
            r"[0,\infty)",
            r"\{3,4\}",
        ),
        // (\sqrt{x} - 3)(9^{\sqrt{x^2-3}} - 3^{\sqrt{x^2-3}} - 6) = 0 => {2, 9}
        (
            r"\sqrt{x}\left(9^{\sqrt{x^2-3}} - 3^{\sqrt{x^2-3}}\right) = 3^{2\sqrt{x^2-3}+1} - 3^{\sqrt{x^2-3}+1} + 6\sqrt{x} - 18",
            r"[\sqrt{3},\infty)",
            r"\{2,9\}",
        ),
        // (2x - 1)(log_2 x - 1) = 0 on (0, inf) => {1/2, 2}
        (
            r"x \cdot \log_2(x^2) + 1 = 2x + 2\log_4 x",
            r"(0,\infty)",
            r"\{\frac{1}{2},2\}",
        ),
    ])
}

#[test]
fn four_term_bilinear_and_rational_shift_exponentials() -> Result<()> {
    solves(&[
        // Replaces legacy ineq_exp_subst*: (25 - 5^x)(2^x - 1) > 0 => (0, 2)
        (r"25 \cdot 2^x - 10^x + 5^x > 25", r"\mathbb{R}", r"(0,2)"),
        // (1/6)^x - 4*(1/3)^x - 9*(1/2)^x + 36 > 0 => (-inf, -2) U (-2, inf) ... wait:
        // ((1/2)^x - 4)((1/3)^x - 9) > 0 => x = -2 is double root => R \ {-2}
        (
            r"\left(\frac{1}{6}\right)^x - 4\left(\frac{1}{3}\right)^x - 9\left(\frac{1}{2}\right)^x + 36 > 0",
            r"\mathbb{R}",
            r"(-\infty,-2) \cup (-2,\infty)",
        ),
        // 6^x - 2*3^x - 3*2^x + 6 <= 0 => (2^x - 2)(3^x - 3) <= 0 => {1}
        (
            r"6^x - 2 \cdot 3^x - 3 \cdot 2^x + 6 \le 0",
            r"\mathbb{R}",
            r"\{1\}",
        ),
        // (3^{x^2} - 1)(3^{4x+4} - 1/27) <= 0 => (-inf, -7/4] U {0}
        (
            r"3^{(x+2)^2} + \frac{1}{27} \le 3^{x^2-3} + 9^{2x+2}",
            r"\mathbb{R}",
            r"(-\infty,-\frac{7}{4}] \cup \{0\}",
        ),
        // (3^x + 1)(1 - 3^{1/2-x}) > 0 => (1/2, inf)
        (
            r"3^x - 3^{\frac{1}{2}-x} > \sqrt{3} - 1",
            r"\mathbb{R}",
            r"(\frac{1}{2},\infty)",
        ),
        // (-1 - 2^{-3x})(1 - 2^{3x-1/2}) > 0 => (1/6, inf)
        (
            r"2^{3x-\frac{1}{2}} + \frac{1}{2}\sqrt{2} > 1 + 2^{-3x}",
            r"\mathbb{R}",
            r"(\frac{1}{6},\infty)",
        ),
        // (4/3)*9^x < 9*2^{x+1/2} => x < 3/2
        (
            r"9^x - 2^{\frac{2x+1}{2}} < 2^{\frac{2x+7}{2}} - 3^{2x-1}",
            r"\mathbb{R}",
            r"(-\infty,\frac{3}{2})",
        ),
        // 4*4^x = 8*7^{x-1/2} => x = 1/2
        (
            r"4^{x+\frac{1}{2}} - 7^{x-\frac{1}{2}} = 7^{x+\frac{1}{2}} - 2^{2x+1}",
            r"\mathbb{R}",
            r"\{\frac{1}{2}\}",
        ),
    ])
}

#[test]
fn cancelled_term_domain_holes_and_unfactorable_refusal() -> Result<()> {
    solves(&[
        // Cancelled term (x/x)*2^x - 2^x + 3^x = 1 MUST preserve hole at x = 0!
        (
            r"\frac{x}{x} \cdot 2^x - 2^x + 3^x = 1",
            r"(-\infty,0) \cup (0,\infty)",
            r"\varnothing",
        ),
        // Cancelled term with surviving root: (x/x)*2^x - 2^x + 3^x = 3 => {1} on R \ {0}
        (
            r"\frac{x}{x} \cdot 2^x - 2^x + 3^x = 3",
            r"(-\infty,0) \cup (0,\infty)",
            r"\{1\}",
        ),
        // Division of LinCombo by x MUST preserve hole x != 0 even when x cancels!
        (
            r"\frac{x \cdot 2^x + x \cdot 3^x}{x} = 2^x + 3^x",
            r"(-\infty,0) \cup (0,\infty)",
            r"(-\infty,0) \cup (0,\infty)",
        ),
        // log_2(x^2) WITHOUT log_4(x) must keep negative root x = -2!
        (
            r"(x - 1)(\log_2(x^2) - 2) = 0",
            r"(-\infty,0) \cup (0,\infty)",
            r"\{-2,1,2\}",
        ),
        // D6.1: ln(x^2) + ln(x) = 0 and ln(x^2) + 2*ln(x) = 0 on (0, inf) MUST NOT include x = -1!
        (r"\ln(x^2) + \ln x = 0", r"(0,\infty)", r"\{1\}"),
        (r"\ln(x^2) + 2\ln x = 0", r"(0,\infty)", r"\{1\}"),
        // C3: unwrapped LogRat from lift_alg_add with pole x = 0 in 1/x!
        (
            r"x \cdot \left(\log_2(x+1) - \frac{1}{x}\right) + 1 = 0",
            r"(-1,0) \cup (0,\infty)",
            r"\varnothing",
        ),
    ])?;
    // A one-sided sign test cannot settle a sum on the entire real line.
    let s = Session::default();
    let b = &mut s.budget();
    for expr in [
        r"10^x + 5^x + 2^x = 4",
        r"\log_2 x + \log_3 x = 1",
        r"2^x + 3^x = 7",
        // A root at 1 cannot resolve mixed prefixes on a whole half-line.
        r"15\cdot2^x+6\cdot5^x-20\cdot3^x=0",
        r"1-3\cdot4^x/2+36^x/3>0",
        // Matching signs do not establish equality of the magnitudes.
        r"(3^x+4^x-5^x)^2-(3^x+4^x-5^x)^4>0",
    ] {
        assert!(
            matches!(s.solve(expr, b), Err(rustmath::Error::Unsupported(_))),
            "{expr}"
        );
    }
    Ok(())
}

const REAL: &str = r"\mathbb{R}";
const EMPTY: &str = r"\varnothing";
const PUNCTURED: &str = r"(-\infty,0) \cup (0,\infty)";

#[test]
fn positive_scale_times_a_polynomial_on_a_geometric_progression() -> Result<()> {
    solves(&[
        (r"9^x+4^x-2\cdot6^x=0", REAL, r"\{0\}"),
        (r"8^x-27^x+3\cdot18^x-3\cdot12^x=0", REAL, r"\{0\}"),
        (
            r"6\cdot36^x+81^x+16^x-4\cdot54^x-4\cdot24^x=0",
            REAL,
            r"\{0\}",
        ),
        (r"3\cdot9^x-2\cdot6^x-4^x=0", REAL, r"\{0\}"),
        (r"8^x-3\cdot12^x+3\cdot18^x-27^x=0", REAL, r"\{0\}"),
        (r"9^x-2\cdot6^x+4^x\ge0", REAL, REAL),
        (r"4^x-2\cdot6^x+9^x>0", REAL, PUNCTURED),
        (
            r"27^{-x}-3\cdot18^{-x}+3\cdot12^{-x}-8^{-x}>0",
            REAL,
            r"(-\infty,0)",
        ),
        (
            r"10^{x-1}-2\cdot15^{x-1}+(\frac{45}{2})^{x-1}=0",
            REAL,
            r"\{1\}",
        ),
        (r"3\cdot9^{1/x}-2\cdot6^{1/x}-4^{1/x}=0", PUNCTURED, EMPTY),
    ])
}

#[test]
fn ordered_powers_and_definite_sums() -> Result<()> {
    solves(&[
        (r"2^x+3^x+x^2>0", REAL, REAL),
        (r"6^x-9^x-5<0", REAL, REAL),
        (
            r"2^{\sqrt{x}}+3^{\sqrt{x}}+x>0",
            r"[0,\infty)",
            r"[0,\infty)",
        ),
    ])
}

#[test]
fn ordered_differences_preserve_the_origin_and_every_pole() -> Result<()> {
    // (7^t-5^t) + (3^t-2^t) has the sign of t, without a common base.
    let f = r"\frac{x^2-1}{x+1}";
    let with_hole = format!(r"3^{{{f}}}+7^{{{f}}}-2^{{{f}}}-5^{{{f}}}>0");
    solves(&[
        (&with_hole, r"(-\infty,-1) \cup (-1,\infty)", r"(1,\infty)"),
        (
            r"7^{1-x^2}-2^{1-x^2}+3^{1-x^2}-5^{1-x^2}\ge 0",
            REAL,
            r"[-1,1]",
        ),
        (
            r"7^{1/x}-5^{1/x}+3^{1/x}-2^{1/x}<0",
            PUNCTURED,
            r"(-\infty,0)",
        ),
        (r"2^{(x-1)/2}-7^{(x-1)/2}+11^{(x-1)/2}>0", REAL, REAL),
        (r"2^x-2^x+5^x-7^x=0", REAL, r"\{0\}"),
        (r"2^{x+4/3}+3^x-2\cdot 2^{x+1/3}>0", REAL, REAL),
        (
            r"4^{(x^2-1)/(2(x-1))}-2^x-2=0",
            r"(-\infty,1) \cup (1,\infty)",
            EMPTY,
        ),
        (
            r"2\cdot4^{x+1/4}-2\cdot(\frac{2}{3})^{x+3/4}+(\frac{1}{9})^{x+3/4}\le0",
            REAL,
            r"\{-\frac{3}{4}\}",
        ),
        // 3^x (2^x - 1)^2 (2^x - 2).
        (
            r"24^x+5\cdot 6^x-4\cdot 12^x-2\cdot 3^x\ge 0",
            REAL,
            r"\{0\} \cup [1,\infty)",
        ),
    ])
}

#[test]
fn signed_quotients_can_cancel_a_sum_only_on_its_domain() -> Result<()> {
    solves(&[
        (
            r"\frac{5\cdot15^x+9^x+6}{2\cdot15^x+25^x+3}=2",
            REAL,
            r"\{0\}",
        ),
        (
            r"\frac{-(5\cdot15^x+9^x+6)}{2\cdot15^x+25^x+3}=-2",
            REAL,
            r"\{0\}",
        ),
        (
            r"\frac{5\cdot15^x+9^x+6}{2\cdot15^x+25^x+3}\ge 2",
            REAL,
            r"(-\infty,0]",
        ),
        (
            r"2-\frac{5\cdot15^x+9^x+6}{2\cdot15^x+25^x+3}\ge0",
            REAL,
            r"[0,\infty)",
        ),
        (
            r"\frac{5\cdot15^{1/x}+9^{1/x}+6}{2\cdot15^{1/x}+25^{1/x}+3}>2",
            PUNCTURED,
            r"(-\infty,0)",
        ),
        (
            r"\frac{2\cdot6^x-2\cdot4^x-15}{6^x-9^x-5}>3",
            REAL,
            r"(-\infty,0)",
        ),
        (
            r"\frac{5\cdot30^x+18^x+6\cdot2^x}{2\cdot15^x+25^x+3}=2\cdot2^x",
            REAL,
            r"\{0\}",
        ),
    ])
}

#[test]
fn denominator_sign_and_holes_survive_zero_numerators() -> Result<()> {
    // At zero the two sums vanish. Away from zero the sign of the
    // denominator is the sign of x and the difference has opposite sign.
    let d = r"30^x+25^x-15^x-9^x";
    let n = r"2\cdot30^x-15^x-9^x";
    solves(&[
        (&format!(r"\frac{{{n}}}{{{d}}}<2"), PUNCTURED, PUNCTURED),
        (&format!(r"\frac{{{n}}}{{{d}}}=2"), PUNCTURED, EMPTY),
        (&format!(r"\frac{{{d}}}{{{d}}}-1=0"), PUNCTURED, PUNCTURED),
        (&format!(r"\frac{{0}}{{{d}}}+1=1"), PUNCTURED, PUNCTURED),
        (
            r"\frac{9^x-2\cdot6^x+4^x}{9^x-2\cdot6^x+4^x}=1",
            PUNCTURED,
            PUNCTURED,
        ),
        (
            r"\frac{2^x}{2^x-1}-\frac{2^x}{2^x-1}=0",
            PUNCTURED,
            PUNCTURED,
        ),
        (r"\frac{4^x-2}{2^x-1}\le2^x", PUNCTURED, "(0,1]"),
    ])
}

#[test]
fn constant_log_products_preserve_the_exponent_domain() -> Result<()> {
    solves(&[
        (r"2^{x\log_2(7)}\cdot7^{x^2+x}=1", REAL, r"\{-2,0\}"),
        (r"2^{x\log_2(6)}=6^x", REAL, REAL),
        (r"2^{-x\log_2(7)}=7^{-x}", REAL, REAL),
        (r"2^{x\cdot(\log_2(7)-1)}=(\frac{7}{2})^x", REAL, REAL),
        (r"4^{\log_2(3)\cdot x}=9^x", REAL, REAL),
        (r"2^{(1/x)\log_2(1)}=1", PUNCTURED, PUNCTURED),
        (r"2^{(1/x)\log_2(7)}=7^{1/x}", PUNCTURED, PUNCTURED),
        (r"2^{(x/x)\log_2(7)}=7", PUNCTURED, PUNCTURED),
        (r"2^{x\log_2(7x/x)}=7^x", PUNCTURED, PUNCTURED),
        (r"(2/x\cdot x)^{x\log_2(7)}=7^x", PUNCTURED, PUNCTURED),
        (
            r"2^{-\sqrt{x}\log_2(1/4)}=8",
            r"[0,\infty)",
            r"\{\frac{9}{4}\}",
        ),
        (
            r"3^{0\cdot\sqrt{x-2}\cdot\log_2(8)}=1",
            r"[2,\infty)",
            r"[2,\infty)",
        ),
    ])
}

#[test]
fn log_factors_reduced_to_constants_keep_each_excluded_point() -> Result<()> {
    const POS_NO_ONE: &str = r"(0,1) \cup (1,\infty)";
    const POS_NO_TWO: &str = r"(0,2) \cup (2,\infty)";
    const GAPS: &str = r"(-\infty,1) \cup (1,2) \cup (2,3) \cup (3,\infty)";
    solves(&[
        (r"2^{(1/(x-2))\cdot(\ln x-\ln x)}=1", POS_NO_TWO, POS_NO_TWO),
        (
            r"2^{(x-1)\cdot(\ln x/\ln x)}=2^{x-1}",
            POS_NO_ONE,
            POS_NO_ONE,
        ),
        (r"1^{x\cdot(1/\ln x)}=1", POS_NO_ONE, POS_NO_ONE),
        (r"2^{x\cdot(\ln((x-2)^2)/\ln((x-2)^2))}=2^x", GAPS, GAPS),
    ])
}

#[test]
fn replay_rejects_restored_poles_and_reversed_numerators()
-> std::result::Result<(), Box<dyn std::error::Error>> {
    let s = Session::default();
    for expr in [
        r"\frac{2\cdot30^x-15^x-9^x}{30^x+25^x-15^x-9^x}<2",
        r"2^{(1/x)\log_2(7)}=7^{1/x}",
        r"2^{(x-1)\cdot(\ln x/\ln x)}=2^{x-1}",
    ] {
        let b = &mut s.budget();
        let checked = s.solve(expr, b)?;
        let wire: serde_json::Value = serde_json::from_str(&checked.export(b)?)?;
        let cells = wire["report"]["cells"].as_array().ok_or("missing cells")?;
        assert!(cells.iter().any(|c| c["left"] == "undefined"));
        for (i, cell) in cells.iter().enumerate() {
            let mut forged = wire.clone();
            forged["report"]["cells"][i]["left"] = if cell["left"] == "undefined" {
                "true"
            } else {
                "false"
            }
            .into();
            let query = Query::solve(&checked.statement().left);
            assert!(s.verify_certificate(query, &forged.to_string(), b).is_err());
        }
    }
    Ok(())
}

#[test]
fn translated_partial_sums_certify_exact_crossings() -> Result<()> {
    solves(&[
        (r"1+2^x-3^x=0", REAL, r"\{1\}"),
        (r"2^x+3^x=5", REAL, r"\{1\}"),
        (r"3^x+4^x=5^x", REAL, r"\{2\}"),
        (r"3^x+4^x\ge5^x", REAL, r"(-\infty,2]"),
        (r"3^{-x}+4^{-x}\ge5^{-x}", REAL, r"[-2,\infty)"),
        (r"567^x+1792^x=4375^x", REAL, r"\{\frac{1}{2}\}"),
        (
            r"15\cdot2^x-10\cdot3^x+21\cdot5^x-15\cdot7^x>0",
            REAL,
            r"(-\infty,1)",
        ),
        (r"2^x+5^x+7^x=78", REAL, r"\{2\}"),
        (r"2^x+3^x=129271235", REAL, r"\{17\}"),
        (r"1-4^x/2+36^x/6-100^x/10>0", REAL, r"(-\infty,\frac{1}{2})"),
        (r"1+2\cdot4^x-12\cdot36^x=0", REAL, r"\{-\frac{1}{2}\}"),
        // All bases have the common factor 17. Only their ratios need
        // rational sixteenth roots.
        (
            r"1114112^x/2+731794257^x/3-2\cdot2593994140625^x/5=0",
            REAL,
            r"\{\frac{1}{16}\}",
        ),
    ])
}

#[test]
fn a_unique_exponent_level_can_have_multiple_or_missing_preimages() -> Result<()> {
    const NO_ONE: &str = r"(-\infty,1) \cup (1,\infty)";
    solves(&[
        (r"3^{1/x}+4^{1/x}\le5^{1/x}", PUNCTURED, r"(0,\frac{1}{2}]"),
        (r"3^{x^2-2}+4^{x^2-2}=5^{x^2-2}", REAL, r"\{-2,2\}"),
        (r"3^{x^2+2}+4^{x^2+2}\ge5^{x^2+2}", REAL, r"\{0\}"),
        (
            r"3^{\sqrt{x}}+4^{\sqrt{x}}=5^{\sqrt{x}}",
            r"[0,\infty)",
            r"\{4\}",
        ),
        (
            r"3^{x/(x-1)}+4^{x/(x-1)}>5^{x/(x-1)}",
            NO_ONE,
            r"(-\infty,1) \cup (2,\infty)",
        ),
        (r"2^{(x^2-1)/(x-1)}+3^{(x^2-1)/(x-1)}=5", NO_ONE, r"\{0\}"),
        (r"2^{(x^2-1)/(x-1)}+3^{(x^2-1)/(x-1)}=13", NO_ONE, EMPTY),
    ])
}

#[test]
fn translated_zeros_in_denominators_keep_their_holes_and_signs() -> Result<()> {
    const NO_ONE: &str = r"(-\infty,1) \cup (1,\infty)";
    solves(&[
        (
            r"\frac{3}{2^x+3^x-5}+1\ge0",
            NO_ONE,
            r"(-\infty,0] \cup (1,\infty)",
        ),
        (
            r"1-\frac{8}{2^x+3^x-5}>0",
            NO_ONE,
            r"(-\infty,1) \cup (2,\infty)",
        ),
        (r"\frac{8}{2^x+3^x-5}-1>0", NO_ONE, "(1,2)"),
        (r"\frac{3\cdot2^x}{2^x+3^x-5}+2^x=0", NO_ONE, r"\{0\}"),
        (r"\frac{3^x-3}{2^x+3^x-5}-1=0", NO_ONE, EMPTY),
        (r"\frac{2^x+3^x-5}{2^x+3^x-5}=1", NO_ONE, NO_ONE),
        (r"\frac{1}{(2^x+3^x-5)^2}>0", NO_ONE, NO_ONE),
    ])
}

#[test]
fn replay_requires_the_translated_level_and_its_actual_cut()
-> std::result::Result<(), Box<dyn std::error::Error>> {
    use serde_json::{Value, json};
    let s = Session::default();
    let b = &mut s.budget();
    let c = s.solve(r"3^x+4^x>5^x", b)?;
    let wire: Value = serde_json::from_str(&c.export(b)?)?;
    assert_eq!(wire["witness"]["levels"], json!(["2"]));
    for wrong in [json!([]), json!(["1"]), json!(["-2"]), json!(["3/2"])] {
        let mut bad = wire.clone();
        bad["witness"]["levels"] = wrong;
        let q = Query::solve(&c.statement().left);
        assert!(
            s.verify_certificate(q, &bad.to_string(), &mut s.budget())
                .is_err()
        );
    }
    let mut missing = wire.clone();
    missing["witness"]["basis"] = json!(["1"]);
    missing["witness"]["points"] = json!([]);
    let mut false_cell = wire;
    false_cell["report"]["cells"][0]["left"] = json!("false");
    for bad in [missing, false_cell] {
        let q = Query::solve(&c.statement().left);
        assert!(
            s.verify_certificate(q, &bad.to_string(), &mut s.budget())
                .is_err()
        );
    }
    Ok(())
}
