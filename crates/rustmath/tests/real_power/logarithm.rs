//! Order, definedness and changes of logarithmic base on exact real covers.
use super::*;

const BASE: &str = r"(0,1) \cup (1,\infty)";

#[test]
fn the_base_can_cross_one_and_reverse_the_order() -> Result<()> {
    solves(&[
        (r"\log_{x}(x)=1", BASE, BASE),
        (r"\log_{x}(2)>\log_{x}(3)", BASE, "(0,1)"),
        (r"\log_{x}(1)=0", BASE, BASE),
        (
            r"\log_{x}(4)\ge -1/2",
            BASE,
            r"(0,\frac{1}{16}] \cup (1,\infty)",
        ),
        (r"1/3\le\log_{x}(2)", BASE, "(1,8]"),
        (r"\log_{1/2}(x)\le-2", r"(0,\infty)", r"[4,\infty)"),
        (r"\log_{4}(x)=1/2", r"(0,\infty)", r"\{2\}"),
        (
            r"\log_{x}(x/2)\ge\log_{x}(1)",
            BASE,
            r"(0,1) \cup [2,\infty)",
        ),
    ])
}

#[test]
fn a_common_base_still_contributes_its_domain_after_cancellation() -> Result<()> {
    solves(&[
        (r"\frac{\log_{x}(2)}{\log_{x}(4)}=1/2", BASE, BASE),
        (r"\frac{\ln(2)}{\ln(x)}>1/2", BASE, "(1,4)"),
        (
            r"\frac{\log_{x-1}(4)}{\log_{x-1}(x)}\ge 1",
            r"(1,2) \cup (2,\infty)",
            r"(1,2) \cup (2,4]",
        ),
        (
            r"\frac{\log_{2}(x-1)}{\log_{2}(x-1)}=1",
            r"(1,2) \cup (2,\infty)",
            r"(1,2) \cup (2,\infty)",
        ),
        (r"\frac{\ln(x)}{\ln(x+1)}<0", r"(0,\infty)", "(0,1)"),
        (r"\ln(x)\ge\ln(2-x)", "(0,2)", "[1,2)"),
        (r"\ln(x)<0", r"(0,\infty)", "(0,1)"),
    ])
}

#[test]
fn algebraic_arguments_keep_domains_before_integer_powers() -> Result<()> {
    solves(&[
        (
            r"\log_{2}(\sqrt{x}+\sqrt{x+3})<2",
            r"[0,\infty)",
            r"[0,\frac{169}{64})",
        ),
        (
            r"\log_{x}(x-1)=1/2",
            r"(1,\infty)",
            r"\{\frac{3}{2}+\sqrt{\frac{5}{4}}\}",
        ),
        (r"\log_{\sqrt{x}}(4)>1", r"(0,1) \cup (1,\infty)", "(1,16)"),
        (
            r"\log_{x}(\frac{x^2-4}{x-2})>1",
            r"(0,1) \cup (1,2) \cup (2,\infty)",
            r"(1,2) \cup (2,\infty)",
        ),
        (
            r"\log_{|x|}(2)>1",
            r"(-\infty,-1) \cup (-1,0) \cup (0,1) \cup (1,\infty)",
            "(-2,-1) \\cup (1,2)",
        ),
        (r"\log_{2}(x)=3/2", r"(0,\infty)", r"\{\sqrt{8}\}"),
    ])
}

#[test]
fn shared_arguments_and_commensurate_bases_preserve_zero_factors() -> Result<()> {
    solves(&[
        (r"\log_2(x)=\log_3(x)", r"(0,\infty)", r"\{1\}"),
        (r"\frac{\log_2(x)}{\log_3(x)}=1", BASE, EMPTY),
        (r"\ln(x)\ln(3)<\ln(x)\ln(2)", r"(0,\infty)", "(0,1)"),
        (
            r"\log_{8/27}(x)=\frac{2}{3}\log_{4/9}(x)",
            r"(0,\infty)",
            r"(0,\infty)",
        ),
        (
            r"\log_{27/8}(x)=-\frac{2}{3}\log_{4/9}(x)",
            r"(0,\infty)",
            r"(0,\infty)",
        ),
        (
            r"\log_{1/4}(x)>\log_9(27)",
            r"(0,\infty)",
            r"(0,\frac{1}{8})",
        ),
        (r"\log_2(x)<\log_4(x+6)", r"(0,\infty)", "(0,3)"),
        (
            r"\log_x(2)<\log_{6-x}(2)",
            r"(0,1) \cup (1,5) \cup (5,6)",
            r"(0,1) \cup (3,5)",
        ),
        (r"0\log_x(x)=0", BASE, BASE),
    ])
}

#[test]
fn unrelated_arguments_and_bases_need_another_comparison_rule() {
    let s = Session::default();
    for input in [
        r"\log_2(x)=\log_3(x+1)",
        r"\frac{\log_2(x)}{\log_3(x+1)}=1",
        r"\ln(x)=1",
    ] {
        assert!(s.solve(input, &mut s.budget()).is_err(), "{input}");
    }
}

#[test]
fn log_signs_and_domain_are_bound_to_the_source() -> Result<()> {
    let s = Session::default();
    let b = &mut s.budget();
    let arg = r"\frac{\log_x(2)}{\log_x(4)}";
    let c = s.check_equivalence(arg, "1/2", b)?;
    assert_eq!(c.conclusion().status, Status::Disproved);
    let common = s.run(Query::compare(Goal::Common, arg, "1/2"), b)?;
    assert_eq!(common.conclusion().status, Status::Certified);
    let wire = common.export(b)?;
    assert!(
        s.verify_certificate(
            Query::compare(Goal::Common, r"\frac{\log_x(2)}{\log_x(8)}", "1/2"),
            &wire,
            b
        )
        .is_err()
    );
    let sign = s.run(Query::sign(r"\log_x(2)"), b)?;
    let sets = sign
        .conclusion()
        .signs
        .as_ref()
        .ok_or(Error::Invalid("expected a sign partition"))?;
    assert_eq!(sets.positive, r"(1,\infty)");
    assert_eq!(sets.negative, "(0,1)");
    assert_eq!(sets.zero, EMPTY);
    Ok(())
}

#[test]
fn proportional_factors_normalize_shared_powers_and_reciprocals() -> Result<()> {
    solves(&[
        (
            r"\log_x(8)<\log_{4x}(1/8)",
            r"(0,\frac{1}{4}) \cup (\frac{1}{4},1) \cup (1,\infty)",
            r"(0,\frac{1}{4}) \cup (\frac{1}{2},1)",
        ),
        (r"\log_4(x)<\log_{16}(x+6)", r"(0,\infty)", "(0,3)"),
    ])
}

#[test]
fn empty_and_punctured_domains_survive_cancellation_and_sections() -> Result<()> {
    for base in ["0", "1", "-2"] {
        let input = format!(r"\log_{{{base}}}(x)\le 1");
        solves(&[(&input, EMPTY, EMPTY)])?;
    }
    let ds = r"(-\infty,-1) \cup (-1,0) \cup (0,1) \cup (1,\infty)";
    solves(&[
        (r"\log_{x^2}(x^2)=1", ds, ds),
        (r"\log_{2}(x)=-\log_{1/2}(x)", r"(0,\infty)", r"(0,\infty)"),
        (r"\log_{1/2}(x)\log_{x}(1/2)=1", BASE, BASE),
    ])?;
    let s = Session::default();
    let b = &mut s.budget();
    let query = Query::solve(r"\log_y(2)=1/3");
    let r = s.on_section(query, "y=x^2", &["x", "y"], b)?;
    let v = r
        .finite_solutions(b)?
        .ok_or(Error::Invalid("expected a finite fiber"))?;
    assert_eq!(v.len(), 2);
    let wire = r.export(b)?;
    assert_eq!(
        s.verify_section_certificate(query, "y=x^2", &["x", "y"], &wire, b)?,
        r
    );
    Ok(())
}
