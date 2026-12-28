//! Exact bounds over a union of curves or a strip require every component.
use super::{Answer, Expr, Opts, Result, Solution, parse, solve, solve_with_report, verify};

fn region(mode: &str, f: &str, conditions: &str) -> String {
    "{function({opt_MODE},{function({set_builder},{OBJ},{system(ROWS)})})}"
        .replace("MODE", mode)
        .replace("OBJ", f)
        .replace("ROWS", conditions)
}

fn curves(mode: &str, p: &str, f: &str, extra: &str) -> String {
    "{system({<=({0},{x})},{<=({x},{2})},{=({FACTORS},{0})},EXTRA{=({S},{OBJ})},{function({opt_MODE},{function({tuple_expr},{x},{y})},{S})})}"
        .replace("MODE",mode).replace("OBJ",f).replace("FACTORS",p).replace("EXTRA",extra)
}

const STRIP: &str = "{<=({x^2},{y})},{<=({y},{x})}";

fn forged(problem: &str, value: i64, point: [i64; 2]) -> Result<Solution> {
    let mut trace = solve(&region("max", "x+y", STRIP))?;
    trace.problem = parse(problem)?;
    trace.answer = Answer::Expr(Expr::int(value));
    for step in &mut trace.steps {
        step.before = trace.problem.clone();
        step.after = Expr::int(value);
        step.args = point.into_iter().map(Expr::int).collect();
    }
    Ok(trace)
}

#[test]
fn vertical_line_cannot_be_ignored_by_a_bound_on_another_component() -> Result {
    for f in ["y^2", "y"] {
        let q = curves("max", "(x-1)(y-x)", f, "");
        let s = forged(&q, if f == "y" { 2 } else { 4 }, [2, 2])?;
        assert!(
            !verify(&s).passed(),
            "verified unbounded objective {f} on {:?}",
            s.problem
        );
        if let Ok((answer, report)) = solve_with_report(&s.problem, &Opts::default()) {
            assert!(!report.passed(), "verified {answer:?}");
        }
    }
    Ok(())
}

#[test]
fn the_claim_needs_a_feasible_attaining_point_in_original_coordinates() -> Result {
    let q = region("max", "x+y", STRIP);
    for point in [[0, 0], [2, 0], [0, 2], [5, -3]] {
        assert!(
            !verify(&forged(&q, 2, point)?).passed(),
            "accepted {point:?}"
        );
    }
    Ok(())
}

#[test]
fn extra_constraints_are_intersections_with_every_factor() -> Result {
    let mut failed = Vec::new();
    for row in [
        "{=({x},{1})},",
        "{<({x},{1})},",
        "{<=({y},{0})},",
        "{!=({x},{2})},",
    ] {
        let q = curves("max", "(y+1)(y-x)", "y^2", row);
        if verify(&forged(&q, 4, [2, 2])?).passed() {
            failed.push(row);
        }
    }
    assert!(failed.is_empty(), "lost constraints {failed:?}");
    Ok(())
}

fn exact(q: &str, want: Expr) -> Result<Solution> {
    let trace = solve(q).map_err(|e| format!("{q} {e}"))?;
    assert_eq!(trace.answer, Answer::Expr(want), "{q}");
    assert_eq!(trace.steps.len(), 1);
    let step = &trace.steps[0];
    assert!(step.args.len() == 2 || step.args.len() >= 4, "{q}");
    assert_eq!(step.rule.as_str(), "opt_extremum_cert");
    assert_eq!(trace.confidence, math_core::Confidence::Proved);
    Ok(trace)
}

const BOX: &str = "{>=({x},{-2})},{<=({x},{2})},{>=({y},{-1})},{<=({y},{3})}";

#[test]
fn boundary_stationary_and_isolated_candidates_are_distinct() -> Result {
    let triangle = "{>=({x},{0})},{>=({y},{0})},{<=({x+y},{5})}";
    let s = exact(&region("max", "x y", triangle), Expr::rat(25, 4))?;
    assert_eq!(s.steps[0].args, [Expr::rat(5, 2), Expr::rat(5, 2)]);
    let s = exact(&region("min", "(x-1)^2+(y-2)^2", BOX), Expr::int(0))?;
    assert_eq!(s.steps[0].args, [Expr::int(1), Expr::int(2)]);
    for (m, v) in [("min", -4), ("max", 9)] {
        exact(&region(m, "y^2-x^2", BOX), Expr::int(v))?;
    }
    let one = "{<=({x^2},{y})},{<=({y},{0})}";
    let s = exact(&region("min", "x+y", one), Expr::int(0))?;
    assert_eq!(s.steps[0].args, [Expr::int(0), Expr::int(0)]);
    Ok(())
}

#[test]
fn a_vertical_component_can_win_tie_or_be_cut_away() -> Result {
    for factors in [
        "(x-1)(y-x)",
        "(y-x)(x-1)",
        "(x-1)(y-x)(y-x)",
        "(x-1)^2*(y-x)^3",
    ] {
        let q = curves("max", factors, "y", "{<=({y},{3})},");
        let s = exact(&q, Expr::int(3))?;
        assert_eq!(&s.steps[0].args[..2], &[Expr::int(1), Expr::int(3)]);
        exact(&curves("max", factors, "y", "{!=({x},{1})},"), Expr::int(2))?;
        exact(&curves("max", factors, "(x-1)y", ""), Expr::int(2))?;
        exact(
            &curves("max", factors, "abs({(2-x)y})", "{<=({y^2},{4})},"),
            Expr::int(2),
        )?;
    }
    Ok(())
}

#[test]
fn strict_holes_restrict_attainment_even_for_polynomial_values() -> Result {
    let task = |f: &str| curves("max", "(y-1)(y-x)", f, "{<({x},{2})},");
    // On the horizontal component y=1, y-x takes the value 1 at x=0.
    exact(&task("y-x"), Expr::int(1))?;
    let q = task("y");
    assert!(!verify(&forged(&q, 1, [0, 1])?).passed());
    assert!(!verify(&forged(&q, 2, [2, 2])?).passed());
    if let Ok((_, report)) = solve_with_report(&parse(&q)?, &Opts::default()) {
        assert!(!report.passed(), "accepted an unattained supremum");
    }
    Ok(())
}

#[test]
fn a_correct_point_cannot_justify_a_wrong_global_bound() -> Result {
    let q = region("max", "x y", "{>=({x},{0})},{>=({y},{0})},{<=({x+y},{4})}");
    assert!(!verify(&forged(&q, 3, [1, 3])?).passed());
    // Each of these changes leaves the supplied point on the curve.
    for p in ["(y^2-y-2)(y-x)", "(x y-y)(y-x)", "0 (y+1)(y-x)"] {
        let q = curves("max", p, "y-x", "");
        assert!(!verify(&forged(&q, 0, [1, 1])?).passed(), "{p}");
    }
    Ok(())
}

#[test]
fn irrational_extremum_and_its_conjugate_are_different() -> Result {
    let q = curves("min", "y", "x^3-6*x", "");
    let r = Expr::func(math_core::FuncKind::Sqrt, vec![Expr::int(2)]);
    let mut trace = exact(&q, Expr::mul(vec![Expr::int(-4), r.clone()]))?;
    assert_eq!(&trace.steps[0].args[..2], &[r.clone(), Expr::int(0)]);
    trace.steps[0].args[0] = Expr::mul(vec![Expr::int(-1), r]);
    assert!(!verify(&trace).passed());
    Ok(())
}

#[test]
fn the_proof_role_and_the_witness_are_both_required() -> Result {
    use math_core::{Obligation, RuleId, StepKind};
    let q = region("max", "x+y", STRIP);
    let valid = exact(&q, Expr::int(2))?;
    for n in 0..7 {
        let mut bad = valid.clone();
        let step = &mut bad.steps[0];
        match n {
            0 => step.kind = StepKind::Transform,
            1 => step.obligation = Obligation::ExprIdentity,
            2 => step.args.clear(),
            3 => step.args.push(Expr::int(1)),
            4 => step.rule = RuleId::new("param_v43_sys_deriv_expr"),
            5 => step.after = Expr::int(1),
            _ => bad.answer = Answer::Expr(Expr::int(1)),
        }
        assert!(!verify(&bad).passed(), "alteration {n}");
    }
    for p in [q, curves("max", "(x-1)(y-x)", "y", "")] {
        let mut bad = forged(&p, 2, [0, 0])?;
        bad.steps[0].kind = StepKind::Transform;
        bad.steps[0].obligation = Obligation::ExprIdentity;
        assert!(!verify(&bad).passed());
        bad.steps[0].kind = StepKind::Conclusion;
        bad.steps[0].rule = RuleId::new("param_v43_sys_deriv_expr");
        assert!(!verify(&bad).passed());
    }
    Ok(())
}

#[test]
fn scalar_elimination_must_retain_strict_conditions_and_poles() -> Result {
    use math_core::{Obligation, StepKind};
    for row in ["{<({x},{2})}", "{!=({y},{2})}", "{!=({x^2},{4})}"] {
        let q =
            "{system({<=({0},{x})},{<=({x},{2})},{=({y},{x})},ROW,{function({opt_max},{x},{y})})}"
                .replace("ROW", row);
        let mut bad = forged(&q, 2, [2, 2])?;
        bad.steps[0].kind = StepKind::Transform;
        bad.steps[0].obligation = Obligation::ExprIdentity;
        bad.steps[0].args = vec![Expr::int(2)];
        assert!(
            !verify(&bad).passed(),
            "accepted an incomplete witness for {q}"
        );
    }
    Ok(())
}

#[test]
fn a_product_of_three_symbols_is_not_an_extremum_tag() -> Result {
    let q = "{function({eval_where},{max*(x^2+y^2)},{system({<=({x+2y},{3})},{<=({2x-y},{1})},{>=({x},{0})},{>=({y},{0})})})}";
    // The historical letter-by-letter parser produces m·a·x, so the
    // spelling alone supplies no optimization operator.
    let mut expr = parse(q)?;
    if let Ok((solution, report)) = solve_with_report(&expr, &Opts::default()) {
        assert!(!report.passed() || solution.answer != Answer::Expr(Expr::rat(9, 4)));
    }
    let Expr::FuncCall { args, .. } = &mut expr else {
        return Err("query".into());
    };
    let Expr::Mul(parts) = &mut args[0] else {
        return Err("tag".into());
    };
    parts[0] = Expr::Symbol(math_core::SymbolId::new("max"));
    let (trace, report) =
        solve_with_report(&expr, &Opts::default()).map_err(|e| format!("{e:?}"))?;
    assert!(report.passed(), "{report:?}");
    assert_eq!(trace.answer, Answer::Expr(Expr::rat(9, 4)));
    assert_eq!(trace.steps[0].args, [Expr::int(0), Expr::rat(3, 2)]);
    Ok(())
}

#[test]
fn the_hypotenuse_stationary_point_is_the_only_maximizer() -> Result {
    // 4kxy <= (kx + y)^2 <= h^2, with equality iff kx=y=h/2.
    for k in 1..=7 {
        for h in 1..=9 {
            let domain = "{>=({x},{0})},{>=({y},{0})},{<=({K*x+y},{H})}"
                .replace('K', &k.to_string())
                .replace('H', &h.to_string());
            let q = region("max", "x*y", &domain);
            let mut proof = exact(&q, Expr::rat(h * h, 4 * k))?;
            assert_eq!(proof.steps[0].args, [Expr::rat(h, 2 * k), Expr::rat(h, 2)]);
            proof.steps[0].args = vec![Expr::int(0), Expr::int(0)];
            assert!(!verify(&proof).passed());
            proof.steps[0].after = Expr::int(0);
            proof.answer = Answer::Expr(Expr::int(0));
            assert!(!verify(&proof).passed());
        }
    }
    Ok(())
}

#[test]
fn a_new_pole_or_coordinate_cannot_be_cancelled_before_checking() -> Result {
    for f in ["y^2*(x-2)^0", "y^2+0/(x-2)", "y^2+z-z"] {
        let q = curves("max", "(y-1)(y-x)", f, "");
        assert!(!verify(&forged(&q, 4, [2, 2])?).passed(), "{f}");
    }
    let piece = curves("max", "(x-1)(y-x)", "y", "{!=({x},{1})},");
    let proof = exact(&piece, Expr::int(2))?;
    super::reject_substitution(&proof, &curves("max", "(x-1)(y-x)", "y", ""))?;
    Ok(())
}

const SQUARE: &str = "{<=({x},{1})},{>=({y},{0})},{<=({y},{1})},";
const PAIR: &str = "x*y-y^3-x^3+x^2*y^2";

#[test]
fn expanded_branches_can_require_opposite_coordinates() -> Result {
    // On y=x² the difference x−y ranges from zero to 1/4. The
    // other component exchanges x and y, even after reordering terms.
    for p in [
        PAIR,
        "(y-x^2)*(x-y^2)",
        "2*x^3+2*y^3-2*x*y-2*x^2*y^2",
        "(x^2+1)*(y-x^2)^2*(x-y^2)",
    ] {
        for (m, v, a, b) in [("max", 1, 2, 4), ("min", -1, 4, 2)] {
            let q = curves(m, p, "x-y", SQUARE);
            let trace = solve(&q).map_err(|why| format!("{q}: {why}"))?;
            assert_eq!(trace.answer, Answer::Expr(Expr::rat(v, 4)));
            assert_eq!(
                &trace.steps[0].args[..2],
                &[Expr::rat(1, a), Expr::rat(1, b)]
            );
        }
        let q = curves("max", p, "(x-y)^2", SQUARE);
        assert_eq!(solve(&q)?.answer, Answer::Expr(Expr::rat(1, 16)));
    }
    Ok(())
}

#[test]
fn the_equation_must_be_exhausted_and_its_witness_admissible() -> Result {
    let q = curves("max", PAIR, "x-y", SQUARE);
    let s = solve(&q)?;
    let args = &s.steps[0].args;
    // Two coordinates, the source row and two distinct factors.
    assert_eq!(args.len(), 5);
    for i in 2..5 {
        let mut bad = s.clone();
        bad.steps[0].args.remove(i);
        assert!(!verify(&bad).passed());
    }
    for p in ["0", "1", "z+1", "y+x^2", "x^2+y^2", "x-1", "y-1"] {
        let mut bad = s.clone();
        bad.steps[0].args[3] = parse(&format!("{{{p}}}"))?;
        assert!(!verify(&bad).passed());
    }
    for eq in ["y=-x^2", "x=y^2+y", "z=x^2", "x=x", "x=y^2*z^0"] {
        let mut bad = s.clone();
        bad.steps[0].args[3] = parse(&format!("{{{eq}}}"))?;
        assert!(!verify(&bad).passed());
    }
    let mut wrong_row = s.clone();
    wrong_row.steps[0].args[2] = Expr::int(0);
    assert!(!verify(&wrong_row).passed());
    let mut repeated = s.clone();
    repeated.steps[0].args[3] = args[4].clone();
    assert!(!verify(&repeated).passed());
    for tail in ["(x^2-2)", "(y-3)^2", "(x*y-1)", "0"] {
        // The extra component can have roots outside the region.
        // Even then it needs to be covered in this factor certificate.
        super::reject_substitution(
            &s,
            &curves("max", &format!("({PAIR})*{tail}"), "x-y", SQUARE),
        )?;
    }
    let cut = curves(
        "max",
        PAIR,
        "x-y",
        &format!("{SQUARE}{{!=({{2*x}},{{1}})}},"),
    );
    super::reject_substitution(&s, &cut)?;
    assert!(solve_with_report(&parse(&cut)?, &Opts::default()).is_err());
    Ok(())
}

#[test]
fn an_expanded_vertical_component_can_carry_the_unique_optimizer() -> Result {
    let p = "x*y-x^3-y+x^2";
    let q = curves("max", p, "y", "{<=({y},{6})},");
    let s = solve(&q)?;
    assert_eq!(s.answer, Answer::Expr(Expr::int(6)));
    assert_eq!(&s.steps[0].args[..2], &[Expr::int(1), Expr::int(6)]);
    let cut = curves("max", p, "y", "{!=({x},{1})},");
    assert_eq!(solve(&cut)?.answer, Answer::Expr(Expr::int(4)));
    Ok(())
}
