use math_kernel::{
    Budget, Builder, Edge,
    Interpretation::{self, Programmable, School},
    Limits, Resource, op,
};
use math_parse::{Diagnostic, Kind, latex, parse};

fn roundtrip(source: &str, mode: Interpretation) -> Result<String, Diagnostic> {
    let mut budget = Budget::default();
    let first = parse(source, mode, &mut budget)?;
    let printed = latex(first.expr(), &mut budget)?;
    let next = parse(&printed, mode, &mut budget)?;
    assert!(
        first.expr().structural_eq(next.expr(), &mut budget)?,
        "{source} => {printed}"
    );
    assert_eq!(printed, latex(next.expr(), &mut budget)?);
    Ok(printed)
}

#[test]
fn same_nodes_have_distinct_utf8_occurrences() -> Result<(), Diagnostic> {
    let input = r" $ (α+1)^2+(\alpha+1)^2 $ ";
    let parsed = parse(input, School, &mut Budget::default())?;
    let lhs = [Edge::Arg(0), Edge::Arg(0)];
    let rhs = [Edge::Arg(1), Edge::Arg(0)];
    let a = parsed.occurrence(&lhs);
    let b = parsed.occurrence(&rhs);
    assert_eq!(a.map(|m| m.node), b.map(|m| m.node));
    assert_ne!(a.map(|m| m.span), b.map(|m| m.span));
    assert_eq!(parsed.text(&lhs), Some("α+1"));
    assert_eq!(parsed.text(&rhs), Some(r"\alpha+1"));
    assert_eq!(parsed.text(&[Edge::Arg(3)]), None);
    Ok(())
}

#[test]
fn precedence_preserves_negation_division_and_grouping() -> Result<(), Diagnostic> {
    for (input, expected) in [
        ("-x^2+1>0", "-x^{2} + 1 > 0"),
        ("(-x)^2+1>0", "(-x)^{2} + 1 > 0"),
        ("(x^2)^3", "(x^{2})^{3}"),
        ("x^{2^3}", "x^{2^{3}}"),
        ("a-(b-c)", "a - (b - c)"),
        ("2(x+1)(x-1)", r"2 \cdot (x + 1) \cdot (x - 1)"),
        ("x/y/z", r"\frac{\frac{x}{y}}{z}"),
        (r"ab+\mathit{ab}", r"a \cdot b + \mathit{ab}"),
        (r"0<x\le 2", r"0 < x \land x \le 2"),
        (r"\frac12", r"\frac{1}{2}"),
        (r"\sin^2 x+\cos^2 x", r"\sin(x)^{2} + \cos(x)^{2}"),
        (r"x_1^{12}", "x_{1}^{12}"),
    ] {
        assert_eq!(roundtrip(input, School)?, expected, "{input}");
    }
    Ok(())
}

#[test]
fn convention_for_calls_is_explicit() -> Result<(), Diagnostic> {
    assert!(
        matches!(parse("f(x)",School,&mut Budget::default()),Err(e) if e.kind==Kind::Ambiguous)
    );
    let call = roundtrip("f(x)", Programmable)?;
    assert_eq!(call, r"\operatorname{f}(x)");
    assert_eq!(roundtrip(&call, School)?, call);
    assert_eq!(roundtrip(r"f\cdot(x)", School)?, r"f \cdot x");
    assert_eq!(roundtrip(r"\operatorname{apply}(f,x)", School)?, call);
    for source in [
        r"\alpha(x)",
        r"f_{12}(x)",
        r"\mathit{let}(x)",
        r"\operatorname{apply}(f(x),y)",
        r"\operatorname{map}(x\mapsto x^2,\operatorname{list}(1,2))",
        r"\operatorname{replace}(f(a,a),f(\square_u,\square_u),\square_u)",
    ] {
        roundtrip(source, Programmable)?;
    }
    Ok(())
}

#[test]
fn latex_constructs_roundtrip_in_both_modes() -> Result<(), Diagnostic> {
    for source in [
        r"\[\left(\frac{x^{2}-1}{x-1}\right)=x+1\]",
        r"\frac{1}{\frac{x-2}{x+1}}\ge0",
        r"\sqrt[3]{\sqrt{x+2}}=x",
        r"\log_{\frac{1}{2}}(x)",
        r"\left|1-|x-1|\right|\ne 0",
        r"\lvert x\rvert \leq 1",
        r"\sin\frac{\pi}{3}",
        r"2\cos(3\pi x)",
        r"\Gamma_{12}\in\mathbb{R}",
        r"\begin{bmatrix}x&-2\\1&0\end{bmatrix}",
        r"\begin{cases} x+y=1\\x-y=3\end{cases}",
        r"\{x,y,1\}",
        r"\operatorname{list}()",
        r"\neg(x=0)\implies x^2>0",
        r"\mathrm{e}^{-2t}+001.20\exp(t)",
        r"\bigl(x^2-1\bigr)!",
    ] {
        for mode in [School, Programmable] {
            roundtrip(source, mode)?;
        }
    }
    Ok(())
}

#[test]
fn no_program_evaluation_or_alternate_expression_format() {
    for s in [
        "",
        " ",
        r"\input{file}",
        r"\def\x{4}\x",
        r"\unknown{x}",
        r"\frac{1}",
        "x**2",
        "x^2^3",
        "x^-2",
        "x^12",
        "1/2x",
        "(x]",
        "$x",
        r"\left(x)",
        r"\left(x\right]",
        r"\operatorname{bad name}(x)",
        r"\sin 2x",
        r"\log x",
        r"\sqrt{}",
        r"\begin{matrix}1&2\\3\end{matrix}",
        r"\begin{matrix}1\end{cases}",
        r#"{"symbol":"x"}"#,
        "{frac({x},{2})}",
        "1e+",
        "1..2",
        "a%comment",
        "x==x",
    ] {
        let error = parse(s, School, &mut Budget::default());
        assert!(error.is_err(), "accepted {s}");
        if let Err(d) = error {
            assert!(d.span.slice(s).is_some());
        }
    }
}

#[test]
fn expanded_output_and_nesting_stop_at_the_limit() -> Result<(), Diagnostic> {
    let mut b = Budget::default();
    let mut a = Builder::new()?;
    let mut id = a.user("x", &mut b)?;
    for _ in 0..65 {
        id = a.call(op::ADD, &[id, id], &mut b)?;
    }
    let expr = a.freeze(id)?;
    let mut tiny = Budget::new(Limits {
        output_bytes: 51,
        ..Limits::default()
    });
    assert!(matches!(latex(&expr,&mut tiny),Err(d) if d.kind==Kind::Resource(Resource::Output)));
    let deep = "(".repeat(4096);
    assert!(matches!(parse(&deep,School,&mut b),Err(d) if d.kind==Kind::Resource(Resource::Depth)));
    Ok(())
}

#[test]
fn legacy_didactic_sizes_do_not_restrict_well_formed_expressions() -> Result<(), Diagnostic> {
    let matrix = format!(
        r"\begin{{pmatrix}}{}\end{{pmatrix}}",
        (0..100)
            .map(|row| (0..100)
                .map(|col| if col == row { "1" } else { "0" })
                .collect::<Vec<_>>()
                .join("&"))
            .collect::<Vec<_>>()
            .join(r"\\")
    );
    let p = parse(&matrix, School, &mut Budget::default())?;
    assert_eq!(p.occurrence(&[]).map(|m| m.arity()), Some(100));
    assert_eq!(p.text(&[Edge::Arg(99), Edge::Arg(99)]), Some("1"));
    assert!(p.expr().node_count() < 110);
    assert!(p.occurrences().len() > 10_000);
    roundtrip("x^{1500}+501!", School)?;
    Ok(())
}

#[test]
fn ambiguous_calls_request_explicit_notation() -> Result<(), Diagnostic> {
    for s in ["sin(x)", "sqrt(x)", "xy(z)", r"\sin^{-1}x"] {
        assert!(
            matches!(parse(s,Programmable,&mut Budget::default()),Err(e) if e.kind==Kind::Ambiguous)
        );
    }
    for source in [
        r"\sin(x)",
        r"\arcsin(x)",
        r"(\sin(x))^{-1}",
        r"\mathit{xy}(z)",
    ] {
        roundtrip(source, Programmable)?;
    }
    Ok(())
}

#[test]
fn school_mixed_numerals_bind_as_one_operand() -> Result<(), Diagnostic> {
    for s in [
        r"2\frac{1}{3}",
        r"2\,\dfrac{1}{3}",
        r"2\tfrac13",
        r"2 \frac1{3}",
        r"2\frac{1}3",
    ] {
        assert_eq!(roundtrip(s, School)?, r"2 + \frac{1}{3}");
        assert!(matches!(
            parse(s, Programmable, &mut Budget::default()),
            Err(Diagnostic {
                kind: Kind::Ambiguous,
                ..
            })
        ));
    }
    for (s, explicit) in [
        (r"-2\frac{1}{3}", r"-(2+\frac{1}{3})"),
        (r"4-2\frac{1}{3}", r"4-(2+\frac{1}{3})"),
        (r"2\frac{1}{3}^2", r"(2+\frac{1}{3})^2"),
        (r"\frac{2\frac{1}{3}}{x}", r"\frac{2+\frac{1}{3}}{x}"),
        (r"2\frac{x}{3}", r"2\cdot\frac{x}{3}"),
        (r"x^2\frac{1}{3}", r"x^2\cdot\frac{1}{3}"),
        (r"x_2\frac{1}{3}", r"x_2\cdot\frac{1}{3}"),
        (r"\frac12\frac34", r"\frac12\cdot\frac34"),
        (
            r"2\frac{123456789012345678901}{123456789012345678902}",
            r"2+\frac{123456789012345678901}{123456789012345678902}",
        ),
    ] {
        assert_eq!(roundtrip(s, School)?, roundtrip(explicit, School)?);
    }
    for s in [
        r"2\frac{5}{3}",
        r"2\frac{0}{3}",
        r"2\frac{1}{0}",
        r"0\frac{1}{2}",
    ] {
        assert!(matches!(
            parse(s, School, &mut Budget::default()),
            Err(Diagnostic {
                kind: Kind::Ambiguous,
                ..
            })
        ));
    }
    Ok(())
}

#[test]
fn algebraic_points_keep_the_polynomial_and_open_interval() -> Result<(), Diagnostic> {
    let descriptor = r"\operatorname{Root}\left(t^{3} - 2,(\frac{1}{2},2)\right)";
    for mode in [School, Programmable] {
        assert_eq!(roundtrip(descriptor, mode)?, descriptor);
        for bad in [
            r"\operatorname{Root}(t,0,1)",
            r"\operatorname{Root}(t,(0))",
            r"\operatorname{Root}(t,(0,1,2))",
            r"\operatorname{Root}(t,[0,1])",
        ] {
            assert!(parse(bad, mode, &mut Budget::default()).is_err());
        }
    }
    Ok(())
}

#[test]
fn directional_bars_keep_the_inner_product_inside_the_outer_absolute_value()
-> Result<(), Diagnostic> {
    for mode in [School, Programmable] {
        let expected = roundtrip(r"\lvert x^2-3\cdot\lvert x\rvert+1\rvert", mode)?;
        for source in [
            r"\left|x^2-3\left|x\right|+1\right|",
            r"\Bigl|x^2-3\bigl|x\bigr|+1\Bigr|",
            r"\lvert x^2-3|x|+1\rvert",
            r"|x^2-3\left|x\right|+1|",
            r"|x^2-(3|x|)+1|",
            r"\left\lvert x^2-3\left|x\right\rvert+1\right|",
        ] {
            assert_eq!(roundtrip(source, mode)?, expected, "{source}");
        }
        let adjacent = roundtrip(r"\left|a\right|\left|b\right|", mode)?;
        assert_eq!(adjacent, roundtrip(r"|a|\cdot|b|", mode)?);
        assert!(parse(r"\left|x\left|x\right|", mode, &mut Budget::default()).is_err());
    }
    Ok(())
}
