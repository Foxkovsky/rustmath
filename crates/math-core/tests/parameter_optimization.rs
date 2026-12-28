//! Parameter optimization must bind the complete source and every optimizer.
use math_core::{Answer, Expr, Opts, Solution, parse_protocol, solve_with_report, to_expr, verify};

type Result<T = ()> = std::result::Result<T, String>;

fn parse(s: &str) -> Result<Expr> {
    let p = parse_protocol(s).map_err(|e| format!("{e:?}"))?;
    to_expr(&p).map_err(|e| format!("{e:?}"))
}

fn solve(s: &str) -> Result<Solution> {
    let (sol, report) =
        solve_with_report(&parse(s)?, &Opts::default()).map_err(|e| format!("{e:?}"))?;
    assert!(report.passed(), "{s}: {report:?}");
    Ok(sol)
}

fn reject_substitution(s: &Solution, problem: &str) -> Result {
    let mut forged = s.clone();
    forged.problem = parse(problem)?;
    for step in &mut forged.steps {
        if step.before == s.problem {
            step.before = forged.problem.clone();
        }
    }
    assert!(
        !verify(&forged).passed(),
        "accepted the old answer under {problem}"
    );
    Ok(())
}

fn roots(eq: &str, middle: &str, goal: &str, objective: &str) -> String {
    "{system({=({function({set_list},{x_1},{x_2})},{function({set_builder},{x},{EQ})})},MID{function({GOAL},{a},{OBJ})})}"
        .replace("EQ",eq).replace("MID",middle).replace("GOAL",goal).replace("OBJ",objective)
}
const POLY: &str = "x^2-a*x+a^2-3=0";
const SQUARES: &str = "x_1^2+x_2^2";

#[test]
fn no_unconsumed_row_may_be_ignored() -> Result {
    // Δ=12-3a². The extra restriction contradicts existence of real roots.
    let task = |extra| roots(POLY, extra, "opt_max", SQUARES);
    let ok = solve(&task(""))?;
    assert_eq!(ok.answer, Answer::Expr(Expr::int(6)));
    for extra in ["{>({a},{3})},", "{>=({a},{1})},", "{x_1},"] {
        let changed = task(extra);
        reject_substitution(&ok, &changed)?;
        if let Ok((answer, report)) = solve_with_report(&parse(&changed)?, &Opts::default()) {
            assert!(!report.passed() || answer.answer != ok.answer);
        }
    }
    Ok(())
}

#[test]
fn the_objective_must_use_the_bound_pair_and_parameter() -> Result {
    let source = "{function({eval_where},{function({opt_max},{a},{x^2+y^2})},{system({=({x-y},{a})},{=({x y},{3-a^2})})})}";
    let s = solve(source)?;
    assert_eq!(s.answer, Answer::Expr(Expr::int(6)));
    for changed in [
        source.replace("x^2+y^2", SQUARES),
        source.replace("opt_max},{a", "opt_max},{z"),
        source.replace("3-a^2})}", "3-a^2})},{>({a},{3})}"),
        source.replace("x^2+y^2", "x y"),
    ] {
        reject_substitution(&s, &changed)?;
    }
    Ok(())
}

#[test]
fn both_endpoints_minimize_the_sum_of_squares() -> Result {
    // On [-2,2], x₁²+x₂²=6−a².
    let s = solve(&roots(POLY, "", "opt_argmin", SQUARES))?;
    let both = Expr::func_call(
        math_core::SymbolId::new("set_list"),
        0,
        vec![Expr::int(-2), Expr::int(2)],
    );
    assert_eq!(s.answer, Answer::Expr(both));
    for left in [
        Expr::int(-2),
        Expr::int(2),
        parse("{function({set_list},{-2},{-2})}")?,
    ] {
        let mut bad = s.clone();
        bad.answer = Answer::Expr(left.clone());
        for step in &mut bad.steps {
            step.after = left.clone();
        }
        assert!(!verify(&bad).passed());
    }
    Ok(())
}

fn number(answer: &Answer) -> Result<i64> {
    let Answer::Expr(Expr::Int(i)) = answer else {
        return Err(format!("expected integer, got {answer:?}"));
    };
    i.to_i64().ok_or_else(|| "oversized integer".into())
}

#[test]
fn the_pivot_and_variable_order_are_immaterial() -> Result {
    // At every t in [-2,2] there is a point with u=t and v²=4-t².
    // The projected objective is (t²-1)², bounded above by 9.
    let task = "{function({eval_where},{function({opt_max},{t},{(u^2-1)^2+v^2+t^2-4})},{system({=({u},{t})},{=({v^2},{4-t^2})})})}";
    for input in [
        task.to_owned(),
        task.replace("u^2", "w^2").replace("{u}", "{w}"),
    ] {
        let answer = solve(&input)?;
        assert_eq!(number(&answer.answer)?, 9);
    }
    Ok(())
}

#[test]
fn a_cancelled_pivot_and_a_new_free_symbol_cannot_reuse_a_proof() -> Result {
    let source = roots(POLY, "", "opt_max", SQUARES);
    let ok = solve(&source)?;
    for invalid in [
        source.replace("x^2-a*x", "a*x^2-a*x"),
        source.replace("-a*x", "-frac({a},{a}) a*x"),
        source.replace(SQUARES, "x_1^2+w^2"),
        source.replace("x_2", "x_1"),
        source.replace("{x_2})", "{a})"),
        source.replace("set_builder},{x}", "set_builder},{y}"),
        source.replace(SQUARES, "x_1-x_2"),
    ] {
        reject_substitution(&ok, &invalid)?;
    }
    Ok(())
}

#[test]
fn only_actual_attainment_survives_open_restrictions() -> Result {
    let task = |extra| roots(POLY, extra, "opt_max", SQUARES);
    let best = solve(&task("{>=({a},{1})},"))?;
    assert_eq!(number(&best.answer)?, 5);
    let open = task("{>({a},{1})},");
    reject_substitution(&best, &open)?;
    assert!(solve_with_report(&parse(&open)?, &Opts::default()).is_err());
    let isolated = solve(&task("{=({a^2},{1})},"))?;
    assert_eq!(number(&isolated.answer)?, 5);
    Ok(())
}

#[test]
fn equal_fiber_values_are_not_a_choice_of_root_order() -> Result {
    // S=2√a, D=a. For a∈[0,1] the difference of the root squares
    // can have either sign. Reusing the nonnegative square root is invalid.
    let allowed = "{>=({a},{0})},{<=({a},{1})},";
    let eq = "x^2-2 root2({a}) x+frac({3},{4}) a=0";
    let task = |goal| roots(eq, allowed, "opt_min", goal);
    let ok = solve(&task(SQUARES))?;
    assert_eq!(number(&ok.answer)?, 0);
    reject_substitution(&ok, &task("x_1^2-x_2^2"))?;
    Ok(())
}

#[test]
fn a_constant_optimum_has_an_entire_domain_of_arguments() -> Result {
    // S=2a and P=2a²−1 give F=2 and D=4−4a².
    let task = roots("x^2-2*a*x+2*a^2-1=0", "", "opt_argmin", SQUARES);
    let mut sol = solve(&task)?;
    let Answer::Expr(Expr::FuncCall { name, args, .. }) = &sol.answer else {
        return Err("missing optimizer set".into());
    };
    assert_eq!(name.as_str(), "set_builder");
    assert_eq!(args.len(), 2);
    sol.answer = Answer::Expr(Expr::int(-1));
    for step in &mut sol.steps {
        step.after = Expr::int(-1);
    }
    assert!(!verify(&sol).passed());
    Ok(())
}

#[path = "parameter_optimization/planar.rs"]
mod planar;

#[path = "parameter_optimization/analytic.rs"]
mod analytic;
