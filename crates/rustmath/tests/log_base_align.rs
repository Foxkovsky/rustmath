//! Stage 9d integration tests (`crates/rustmath/tests/log_base_align.rs`):
//! Power-aligned variable bases, Prim-to-Alg un-inversion, reciprocal variable-base logs,
//! base-factor extraction `log_b(b^k * rem)`, logarithm chain-rule products,
//! rational-multiple-power base reduction, and VarExp power-aligned RHS + power-log collapse.
use rustmath::{Query, Result, Session, Status};
use serde_json::{Value, json};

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
fn power_aligned_and_reciprocal_variable_base_logs() -> Result<()> {
    solves(&[
        // Rule 1: power-aligned variable bases + even-power domain preservation
        (
            r"\log_{x^2} 2 + \log_x 2 = 3",
            r"(0,1) \cup (1,\infty)",
            r"\{\sqrt{2}\}",
        ),
        (
            r"\log_{x^2}(x+1) - \frac{1}{2}\log_x(x+1) = 0",
            r"(0,1) \cup (1,\infty)",
            r"(0,1) \cup (1,\infty)",
        ),
        (
            r"\log_{x^2}(x+1) + \log_{(x+1)^2}(x) = 1",
            r"(0,1) \cup (1,\infty)",
            r"\varnothing",
        ),
        // Rule 1 Prim-to-Alg un-inversion + merge_linear
        (
            r"\log_{5-x^2}(2x^2-8x-2) = 1 + \log_{5-x^2} 2",
            r"(-\sqrt{5},-2) \cup (-2,2-\sqrt{5})",
            r"\{-1\}",
        ),
        // Rule 2 + base-factor extraction: log_b(b * rem) = 1 + log_b(rem)
        (
            r"\frac{1}{2}\log_{x+4}(x^2+2x+1)+\log_{-x-1}(-x^2-5x-4)\le 3",
            r"(-4,-3) \cup (-3,-2) \cup (-2,-1)",
            r"(-4,-3) \cup \{-\frac{5}{2}\} \cup (-2,-1)",
        ),
        (
            r"\log_{1-2x}(6x^2-5x+1)-\log_{1-3x}(4x^2-4x+1)=2",
            r"(-\infty,0) \cup (0,\frac{1}{3})",
            r"\{\frac{1}{4}\}",
        ),
    ])
}

#[test]
fn log_chain_rule_and_rational_power_reduction() -> Result<()> {
    solves(&[
        // Rule 2b: chain-rule product (must NOT be shadowed by Rule 1 Prim-to-Alg!)
        (
            r"\log_2 x \cdot \log_x(x+2) = 3",
            r"(0,1) \cup (1,\infty)",
            r"\{6\}",
        ),
        (
            r"\log_x(x+2) \cdot \log_2 x = 3",
            r"(0,1) \cup (1,\infty)",
            r"\{6\}",
        ),
        // Rule 2b: Prim(r) with constant PrimPower arg v = 8
        (
            r"\log_2 x \cdot \log_x 8 = 3",
            r"(0,1) \cup (1,\infty)",
            r"(0,1) \cup (1,\infty)",
        ),
        // Rule 2b: Alg(bx) constant collapse in chain product
        (
            r"\log_x(x+1) \cdot \log_{x+1}(x^2) = 2",
            r"(0,1) \cup (1,\infty)",
            r"(0,1) \cup (1,\infty)",
        ),
        // Rule 4: rational-multiple-power base reduction
        (
            r"\log_{x/4}(x^2) - \log_{8x}(x^3) = 0",
            r"(0,\frac{1}{8}) \cup (\frac{1}{8},4) \cup (4,\infty)",
            r"\{1,4096\}",
        ),
        // Adversarial Rule 4 even-root / negative-arg / empty-domain cases (Pre-Reviewer ae998ccb)
        (
            r"\log_x(-\sqrt{x}) = \frac{1}{2}",
            r"\varnothing",
            r"\varnothing",
        ),
        (r"\log_{-\sqrt{x}}(x) = 2", r"\varnothing", r"\varnothing"),
        (
            r"\log_{x^2}(-x) = \frac{1}{2}",
            r"(-\infty,-1) \cup (-1,0)",
            r"(-\infty,-1) \cup (-1,0)",
        ),
        (
            r"\log_{x^2}(2\sqrt{x}) = 1",
            r"(0,1) \cup (1,\infty)",
            r"\{\operatorname{Root}\left(t^{3} - 4,(\frac{47}{32},\frac{103}{64})\right)\}",
        ),
        (
            r"\log_{x^2}(-2\sqrt{x}) = 1",
            r"\varnothing",
            r"\varnothing",
        ),
        (
            r"\log_{\sqrt{1-x}}(\sqrt{x-1}) = 1",
            r"\varnothing",
            r"\varnothing",
        ),
    ])
}

#[test]
fn varexp_power_aligned_rhs_and_power_log_collapse() -> Result<()> {
    solves(&[
        // VarExp variable-base power-log collapse (incl. c0 != 0 & base > 0 domain preservation)
        (
            r"x^{\log_{x^2} 4} = 2",
            r"(0,1) \cup (1,\infty)",
            r"(0,1) \cup (1,\infty)",
        ),
        (
            r"x^{\log_{\sqrt{x}} x} = x^2",
            r"(0,1) \cup (1,\infty)",
            r"(0,1) \cup (1,\infty)",
        ),
        (
            r"x^{\log_{\sqrt{x}}(2x)} = 4",
            r"(0,1) \cup (1,\infty)",
            r"\varnothing",
        ),
        (
            r"x^{\log_{\sqrt{x}}(2x)} = 16",
            r"(0,1) \cup (1,\infty)",
            r"\{2\}",
        ),
        (
            r"(x-2)^{2\log_{(x-2)^2}(x+1)} = 5",
            r"(2,3) \cup (3,\infty)",
            r"\{4\}",
        ),
        (
            r"x^{1+\log_{x^2}(x+2)} = x+2",
            r"(0,1) \cup (1,\infty)",
            r"\{2\}",
        ),
        // VarExp power-aligned algebraic RHS (incl. |p| <= 16 & negative even root)
        (
            r"x^{3x+7} > x^{12}",
            r"(0,\infty)",
            r"(0,1) \cup (\frac{5}{3},\infty)",
        ),
        (r"x^x \ge -\sqrt{x}", r"(0,\infty)", r"(0,\infty)"),
        (
            r"\frac{1}{\sqrt{3x-5}} = (3x-5)^{\log_{1/25}(2+5x-x^2)}",
            r"(\frac{5}{3},\frac{5}{2}+\sqrt{\frac{33}{4}})",
            r"\{2,\frac{5}{2}+\sqrt{\frac{13}{4}}\}",
        ),
    ])
}

#[test]
fn rational_power_relations_preserve_signs_and_each_original_domain() -> Result<()> {
    const POS: &str = r"(0,\infty)";
    const LOG: &str = r"(0,1) \cup (1,\infty)";
    const EVEN: &str = r"(-\infty,-1) \cup (-1,0) \cup (0,1) \cup (1,\infty)";
    const NONZERO: &str = r"(-\infty,0) \cup (0,\infty)";
    solves(&[
        (r"\log_{x^3}(x^5)=5/3", LOG, LOG),
        (r"\log_{x^3}(2x^5)\ge5/3", LOG, r"(1,\infty)"),
        (r"\log_{x^{-3}}(2x^5)\ge-5/3", LOG, "(0,1)"),
        (r"\log_{x^3}(x^5)+\log_{x^5}(x^3)=34/15", LOG, LOG),
        (
            r"\log_{x^5}(x^7\cdot(x-2)/(x-2))=7/5",
            r"(0,1) \cup (1,2) \cup (2,\infty)",
            r"(0,1) \cup (1,2) \cup (2,\infty)",
        ),
        (r"\log_{x^4}(x^6)=3/2", EVEN, EVEN),
        (r"\log_{x^2}(x^{-3})=-3/2", LOG, LOG),
        (r"\log_{x^2}(2x^3)=3/2+\frac{1}{2}\log_x 2", LOG, LOG),
        (r"\log_{(x^2+1)^3}((x^2+1)^5)=5/3", NONZERO, NONZERO),
        (r"\ln(x^2)=2\ln x", POS, POS),
        (
            r"\ln((x^2-1)/(x-1))=\ln(x+1)",
            r"(-1,1) \cup (1,\infty)",
            r"(-1,1) \cup (1,\infty)",
        ),
        (
            r"\log_4(1/(2x^2))+\frac{2}{3}\log_4(2x^3)=-\frac{1}{6}",
            POS,
            POS,
        ),
        (r"(x^2)^x=x^5", NONZERO, r"\{1,\frac{5}{2}\}"),
    ])
}

#[test]
fn power_hints_cannot_change_the_identity_or_restore_a_pole()
-> std::result::Result<(), Box<dyn std::error::Error>> {
    let s = Session::default();
    let b = &mut s.budget();
    let c = s.solve(r"\log_{x^3}(x^5)=5/3", b)?;
    let wire: Value = serde_json::from_str(&c.export(b)?)?;
    assert_eq!(wire["witness"]["power_relations"], json!([[5, 0, 3]]));
    for proposals in [
        json!([]),
        json!([[-5, 0, 3]]),
        json!([[5, 1, 3]]),
        json!([[5, 0, 2]]),
        json!([[3, 0, 5]]),
        json!([[5, 0, 3], [5, 0, 3]]),
        json!([[1, 0, 1], [5, 0, 3]]),
        json!(
            std::iter::once([5, 0, 3])
                .chain((1..=16).map(|k| [6, k, 1]))
                .collect::<Vec<_>>()
        ),
        json!([[5, 0, 3], [2, 0, 1]]),
        json!([[0, 0, 1], [5, 0, 3]]),
        json!([[5, 0, 3], [6, 0, 0]]),
        json!([[5, 0, 3], [17, 0, 1]]),
        json!([[5, 0, 3], [6, 0, 17]]),
        json!([[5, 0, 3], [6, 65, 1]]),
        json!([[i64::MIN, 0, 1], [5, 0, 3]]),
        json!([[1, i64::MIN, 1], [5, 0, 3]]),
    ] {
        let mut bad = wire.clone();
        bad["witness"]["power_relations"] = proposals;
        let q = Query::solve(&c.statement().left);
        assert!(
            s.verify_certificate(q, &bad.to_string(), &mut s.budget())
                .is_err(),
            "{bad}"
        );
    }
    let cells = wire["report"]["cells"].as_array().ok_or("missing cells")?;
    for (i, _) in cells
        .iter()
        .enumerate()
        .filter(|(_, r)| r["left"] == "undefined")
    {
        let mut bad = wire.clone();
        bad["report"]["cells"][i]["left"] = json!("true");
        let q = Query::solve(&c.statement().left);
        assert!(
            s.verify_certificate(q, &bad.to_string(), &mut s.budget())
                .is_err()
        );
    }
    Ok(())
}

#[test]
fn the_shift_in_a_reciprocal_power_identity_is_checked()
-> std::result::Result<(), Box<dyn std::error::Error>> {
    let s = Session::default();
    let b = &mut s.budget();
    let c = s.solve(r"(\log_4(1/(2x^2)))^2=(\frac{2}{3}\log_4(2x^3)+1/6)^2", b)?;
    let wire: Value = serde_json::from_str(&c.export(b)?)?;
    assert_eq!(wire["witness"]["power_relations"], json!([[-2, -1, 3]]));
    assert_eq!(c.conclusion().solutions.as_deref(), Some(r"(0,\infty)"));
    for proposals in [
        json!([]),
        json!([[2, -1, 3]]),
        json!([[-2, 1, 3]]),
        json!([[-2, -1, 2]]),
    ] {
        let mut bad = wire.clone();
        bad["witness"]["power_relations"] = proposals;
        let q = Query::solve(&c.statement().left);
        assert!(
            s.verify_certificate(q, &bad.to_string(), &mut s.budget())
                .is_err(),
            "{bad}"
        );
    }
    Ok(())
}

#[test]
fn positive_branch_is_required_even_after_squaring()
-> std::result::Result<(), Box<dyn std::error::Error>> {
    let s = Session::default();
    let b = &mut s.budget();
    let c = s.solve(r"(x^2)^x=x", b)?;
    assert_eq!(
        c.conclusion().solutions.as_deref(),
        Some(r"\{\frac{1}{2},1\}")
    );
    let mut wire: Value = serde_json::from_str(&c.export(b)?)?;
    // The unreduced exponents certify the same positive branch. At x=-1
    // the two squared operands agree, while the actual operands differ.
    wire["witness"]["power_relations"] = json!([[2, 0, 4]]);
    let q = Query::solve(&c.statement().left);
    let replay = s.verify_certificate(q, &wire.to_string(), b)?;
    assert_eq!(c.conclusion(), replay.conclusion());
    let cells = wire["report"]["cells"].as_array().ok_or("missing cells")?;
    assert_eq!(cells[0]["left"], json!("false"));
    wire["report"]["cells"][0]["left"] = json!("true");
    let q = Query::solve(&c.statement().left);
    assert!(s.verify_certificate(q, &wire.to_string(), b).is_err());
    Ok(())
}
