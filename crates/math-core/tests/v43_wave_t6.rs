//! Public replay of the four v4.3 extensions with deliberately corrupted evidence.
#![allow(clippy::expect_used, clippy::panic)]

use math_core::{
    Answer, Bound, BranchConnector, CaseItem, Completeness, Constraint, Expr, Guard, Interval,
    MethodId, Obligation, Opts, RuleId, Solution, StepDetail, SymbolId, parse_protocol,
    solve_with_report, to_expr, verify,
};

fn solved(raw: &str, opts: &Opts) -> Solution {
    let expr = to_expr(&parse_protocol(raw).expect("protocol")).expect("expression");
    let (sol, report) = solve_with_report(&expr, opts).expect("solution");
    assert!(report.passed() && verify(&sol).passed(), "{raw}");
    sol
}

fn solve(raw: &str, opts: &Opts) -> Solution {
    let sol = solved(raw, opts);
    assert_eq!(sol.steps.len(), 1);
    sol
}

#[track_caller]
fn reject(sol: &Solution, mutate: impl FnOnce(&mut Solution)) {
    let mut bad = sol.clone();
    mutate(&mut bad);
    assert_ne!(&bad, sol);
    assert!(!verify(&bad).passed(), "{}", sol.steps[0].rule.as_str());
}

#[test]
fn finite_answers_bind_every_root_and_its_multiplicity() {
    for (raw, values) in [
        ("{sin({5 acot({x})})=1}", 3),
        ("{(log({x},{2}))^2+(x-1) log({x},{2})=6-2x}", 2),
        ("{function({divides},{x-5},{7x^2-5x+k})}", 1),
    ] {
        let sol = solve(raw, &Opts::new());
        assert!(matches!(&sol.answer, Answer::RootSet { roots, .. } if roots.len() == values));
        for mode in ["wrong value", "multiplicity", "incomplete", "drop"] {
            reject(&sol, |bad| {
                let Answer::RootSet {
                    roots,
                    completeness,
                } = &mut bad.answer
                else {
                    panic!("expected roots")
                };
                match mode {
                    "wrong value" => roots[0].expr = Expr::int(91),
                    "multiplicity" => roots[0].multiplicity = 0,
                    "incomplete" => *completeness = Completeness::SoundOnly,
                    _ => {
                        roots.pop();
                    }
                }
            });
        }
    }
}

#[test]
fn split_metadata_and_leaf_rules_are_part_of_the_proof() {
    let opts = Opts::new().with_target_var(SymbolId::new("x"));
    for (input, rule) in [
        ("{((a-1)*x+1)*((a+1)*x-1)>0}", "param_v43_quad_split"),
        ("{root2({x})<=a}", "param_rad_abs_case_split"),
        ("{a*2^x<=a^2}", "param_v43_trans_split"),
    ] {
        let sol = solve(input, &opts);
        assert_eq!(sol.steps[0].rule.as_str(), rule);
        reject_tree_mutations(&sol);
    }
}

fn reject_tree_mutations(sol: &Solution) {
    for mode in [
        "duplicate",
        "guard",
        "and",
        "drop",
        "mixed",
        "rule",
        "after",
        "no tree",
    ] {
        reject(sol, |bad| {
            let Answer::Conditional { branches } = &mut bad.answer else {
                panic!("conditional")
            };
            let step = bad.steps.last_mut().expect("conclusion");
            let Some(StepDetail::CaseSplit {
                items, connector, ..
            }) = &mut step.detail
            else {
                panic!("tree")
            };
            match mode {
                "duplicate" => items.push(items[0].clone()),
                "guard" => {
                    let CaseItem::Group { guard, .. } = &mut items[0] else {
                        panic!("guard")
                    };
                    *guard = Guard::zero(Expr::int(0));
                }
                "and" => *connector = BranchConnector::And,
                "drop" => {
                    items.pop();
                }
                "mixed" => branches[0].steps[0].rule = RuleId::new("param_eq_case_split"),
                "rule" => step.rule = RuleId::new("param_eq_case_split"),
                "after" => step.after = Expr::int(0),
                _ => step.detail = None,
            }
        });
    }
}

#[test]
fn inferred_linear_targets_bind_the_minors_and_split_to_the_original_rows() {
    for input in [
        "{system({=({a*x+y},{1})},{=({x+a*y},{1})})}",
        "{system({=({a*x+y},{1})},{=({x+a*y},{2})})}",
    ] {
        let sol = solved(input, &Opts::new());
        assert_eq!(sol.target_vars, [SymbolId::new("x"), SymbolId::new("y")]);
        assert_eq!(sol.steps.len(), 2);
        assert_eq!(sol.steps[0].rule.as_str(), "system_parameter_minors");
        assert_eq!(sol.steps[1].rule.as_str(), "system_parametric_split");
        reject_tree_mutations(&sol);
        reject(&sol, |bad| bad.target_vars = vec![SymbolId::new("x")]);
        reject(&sol, |bad| bad.method = MethodId::QuadraticFormula);
        reject(&sol, |bad| bad.steps.push(bad.steps[0].clone()));
        reject(&sol, |bad| {
            bad.steps[1].rule = RuleId::new("param_v43_quad_split")
        });
    }
}

#[test]
fn shared_split_rule_respects_system_and_optimization_targets() {
    for (input, targets) in [
        ("{system({x+y=1},{x^2+y^2=a})}", 2),
        (
            "{function({opt_min},{function({set_in},{x},{function({interval_cc},{0},{1})})},{x^2+a*x})}",
            0,
        ),
    ] {
        let sol = solve(input, &Opts::new());
        assert_eq!(sol.target_vars.len(), targets);
        assert_eq!(sol.steps[0].rule.as_str(), "param_v43_quad_split");
        reject_tree_mutations(&sol);
        reject(&sol, |bad| bad.target_vars = vec![SymbolId::new("x")]);
        reject(&sol, |bad| bad.method = MethodId::QuadraticFormula);
        reject(&sol, |bad| bad.steps.push(bad.steps[0].clone()));
    }
}

#[test]
fn point_queries_require_the_parameter_and_a_complete_unit_multiplicity_answer() {
    for input in [
        "{function({card_set},{function({set_builder},{x},{(1+a)*x^2+3*a*x-1=0})})=1}",
        "{function({exists_uniq_rel},{function({tuple_expr},{x},{y})},{x^2+y^2=a})}",
    ] {
        let sol = solve(input, &Opts::new());
        assert_eq!(sol.target_vars, [SymbolId::new("a")]);
        reject(&sol, |bad| bad.target_vars.clear());
        reject(&sol, |bad| bad.target_vars = vec![SymbolId::new("x")]);
        reject(&sol, |bad| {
            bad.steps[0].rule = RuleId::new("param_v43_quad_case")
        });
        reject(&sol, |bad| bad.steps[0].after = Expr::int(7));
        reject(&sol, |bad| {
            bad.steps[0].obligation = Obligation::RootIsolation { degree: 1 }
        });
        reject(&sol, |bad| {
            let Answer::RootSet { roots, .. } = &mut bad.answer else {
                panic!("finite parameter set")
            };
            roots[0].multiplicity = 2;
        });
    }
}

#[test]
fn radical_branch_endpoints_are_checked_between_the_original_samples() {
    let opts = Opts::new().with_target_var(SymbolId::new("x"));
    let sol = solve("{root2({x})<=a}", &opts);
    for mode in ["endpoint", "obligation", "domain"] {
        reject(&sol, |bad| {
            let Answer::Conditional { branches } = &mut bad.answer else {
                panic!("conditional")
            };
            for b in branches {
                if let Answer::IntervalSet { intervals, .. } = &mut *b.answer {
                    match mode {
                        // a and a² agree at 0 and 1, but only a² includes x=3 at a=2.
                        "endpoint" => {
                            intervals[0] = Interval::new(
                                Bound::closed(Expr::int(0)),
                                Bound::closed(Expr::sym("a")),
                            )
                            .expect("ordered endpoints")
                        }
                        "obligation" => b.steps[0].obligation = Obligation::NoSolutionProof,
                        _ => {
                            b.domain
                                .constraints
                                .remove(&Constraint::non_negative(Expr::sym("x")));
                        }
                    }
                }
            }
        });
    }
}

#[test]
fn radical_claims_include_their_own_poles_and_moving_roots() {
    let opts = Opts::new().with_target_var(SymbolId::new("x"));
    let sol = solve("{root2({x})-a=0}", &opts);
    assert_eq!(sol.steps[0].rule.as_str(), "param_rad_abs_case_split");
    for changed in [
        "{a}",
        "{a^2+(a-1)*a^2}",
        "{frac({a^2*(a-2)},{a-2})}",
        "{a^2*(a-2)^0}",
        "{a^2+frac({1},{frac({1},{a-2})})-a+2}",
        "{a^2+root2({(a-2)*(a-3)})-root2({(a-2)*(a-3)})}",
        "{a^2+(a-2)*root2({(a-2)^2})+(a-2)^2}",
    ] {
        let item = to_expr(&parse_protocol(changed).expect("protocol")).expect("expression");
        reject(&sol, |bad| {
            let Answer::Conditional { branches } = &mut bad.answer else {
                unreachable!()
            };
            for b in branches {
                if let Answer::RootSet { roots, .. } = &mut *b.answer
                    && roots[0].expr.free_symbols().contains(&SymbolId::new("a"))
                {
                    roots[0].expr = item.clone();
                }
            }
        });
    }
}

#[test]
fn uniform_radical_answers_are_not_determined_by_zero_and_unit_samples() {
    let opts = Opts::new().with_target_var(SymbolId::new("x"));
    let sol = solve("{root2({x})=abs({a})}", &opts);
    assert_eq!(sol.steps[0].rule.as_str(), "param_rad_abs_branch");
    reject(&sol, |bad| {
        let Answer::RootSet { roots, .. } = &mut bad.answer else {
            unreachable!()
        };
        roots[0].expr = to_expr(&parse_protocol("{a^4}").expect("protocol")).expect("expression");
    });
}

#[test]
fn direct_literal_root_claim_is_also_bound_to_the_parameter() {
    let input = to_expr(&parse_protocol("{root2({x})=a}").expect("protocol")).expect("expression");
    let opts = Opts::new().with_target_var(SymbolId::new("x"));
    let (sol, report) = solve_with_report(&input, &opts).expect("solution");
    assert!(report.passed());
    reject(&sol, |bad| {
        let Answer::Conditional { branches } = &mut bad.answer else {
            unreachable!()
        };
        for branch in branches {
            if let Answer::RootSet { roots, .. } = &mut *branch.answer {
                roots[0].expr = Expr::sym("a");
            }
        }
    });
}

fn poly_optimum(lo: &str, hi: &str, function: &str) -> String {
    format!(
        "{{function({{opt_min}},{{function({{set_in}},{{x}},{{function({{interval_cc}},{{{lo}}},{{{hi}}})}})}},{{{function}}})}}"
    )
}

#[test]
fn an_optimum_claim_must_hold_beyond_a_single_witness() {
    // The true minimum on [0,1] equals a. A probe at a=0 also accepts a².
    let sol = solve(&poly_optimum("0", "1", "x^2+a"), &Opts::new());
    assert_eq!(sol.answer, Answer::Expr(Expr::sym("a")));
    reject(&sol, |bad| {
        let forged = Expr::pow(Expr::sym("a"), Expr::int(2));
        bad.answer = Answer::Expr(forged.clone());
        bad.steps[0].after = forged;
    });
}

#[test]
fn a_conditional_optimum_needs_an_identity_on_its_whole_branch() {
    let sol = solve(&poly_optimum("0", "1", "x^2+a*x"), &Opts::new());
    reject(&sol, |bad| {
        let Answer::Conditional { branches } = &mut bad.answer else {
            panic!("case split")
        };
        let b = branches
            .iter_mut()
            .find(|b| *b.answer == Answer::Expr(Expr::int(0)))
            .expect("a>=0");
        // On a>=0 the minimum is 0. Both the boundary and the old sample
        // also satisfy a(a-2)=0. The value at a=1 exposes the forgery.
        let forged = to_expr(&parse_protocol("{a*(a-2)}").expect("protocol")).expect("expression");
        *b.answer = Answer::Expr(forged.clone());
        b.steps[0].after = forged;
    });
}

#[test]
fn optimization_proof_cannot_inject_an_assumption_or_target() {
    let input = "{function({opt_max},{function({set_builder},{z},{function({exists_rel},{function({tuple_expr},{x},{y})},{2*x^2+2*y^2+z^2+x*y+x*z+y*z=4})})})}";
    let sol = solve(input, &Opts::new());
    assert_eq!(sol.steps[0].rule.as_str(), "param_v43_sys_deriv_expr");
    reject(&sol, |bad| bad.target_vars.push(SymbolId::new("z")));
    reject(&sol, |bad| {
        bad.domain.insert(Constraint::positive(Expr::sym("z")));
    });
    reject(&sol, |bad| bad.steps[0].rule = RuleId::new("bogus"));
    reject(&sol, |bad| {
        bad.steps[0].obligation = Obligation::TrigIdentity
    });
}

#[test]
fn standalone_parameter_claims_bind_the_entire_header() {
    let opts = Opts::new().with_target_var(SymbolId::new("x"));
    for (input, rule, options) in [
        ("{root2({x})=abs({a})}", "param_rad_abs_branch", &opts),
        (
            "{root({3},{x})=a^(frac({1},{3}))}",
            "param_rad_abs_odd_root",
            &opts,
        ),
        (
            "{a^2 root2({x-3})+abs({x})=0}",
            "param_v43_trans_uniform",
            &opts,
        ),
        ("{tan({x})>=a}", "param_v43_trans_uniform", &opts),
        (
            "{system({=({2x-y},{3a})},{=({x-2y},{0})})}",
            "system_parametric_split",
            &Opts::new(),
        ),
        (
            "{system({x+y=a},{2*x+2*y=2*a+1})}",
            "system_parametric_split",
            &Opts::new(),
        ),
        (
            &poly_optimum("0", "1", "x^2+a"),
            "param_v43_sys_deriv_expr",
            &Opts::new(),
        ),
    ] {
        let sol = solve(input, options);
        assert_eq!(sol.steps[0].rule.as_str(), rule);
        reject(&sol, |bad| {
            bad.domain.insert(Constraint::positive(Expr::sym("a")))
        });
        reject(&sol, |bad| bad.target_vars.push(SymbolId::new("w")));
        reject(&sol, |bad| bad.steps.push(bad.steps[0].clone()));
        reject(&sol, |bad| bad.method = MethodId::QuadraticFormula);
        reject(&sol, |bad| bad.steps[0].args.push(Expr::int(42)));
        reject(&sol, |bad| bad.steps[0].after = Expr::int(42));
        reject(&sol, |bad| bad.steps[0].rule = RuleId::new("bogus"));
        reject(&sol, |bad| {
            bad.steps[0].obligation = Obligation::RootIsolation { degree: 4 }
        });
    }
}

#[test]
fn odd_root_lifting_retains_poles_and_cannot_create_new_ones() {
    let opts = Opts::new().with_target_var(SymbolId::new("x"));
    let sol = solve("{root({3},{x})=root({3},{frac({1},{a})})}", &opts);
    assert_eq!(sol.steps[0].rule.as_str(), "param_rad_abs_odd_root");
    assert!(
        sol.domain
            .constraints
            .contains(&Constraint::non_zero(Expr::sym("a")))
    );
    reject(&sol, |bad| bad.domain.constraints.clear());
    let sol = solve("{root({3},{x})=root({3},{a})}", &opts);
    let fake =
        to_expr(&parse_protocol("{frac({a*(a-2)},{a-2})}").expect("protocol")).expect("expression");
    reject(&sol, |bad| {
        let Answer::RootSet { roots, .. } = &mut bad.answer else {
            unreachable!()
        };
        roots[0].expr = fake.clone();
        bad.steps[0].after = Expr::rel(math_core::RelOp::Eq, Expr::sym("x"), fake);
    });
}

#[test]
fn parameter_headers_leave_other_proofs_for_the_same_operators_intact() {
    // The number of symbols in a set comprehension does not tell us
    // whether it asks for an extremum, a root condition or a parameter.
    for (raw, method) in [
        (
            "{system({=({x+y},{a+b})},{=({x-y},{a-b})})}",
            MethodId::SystemParametric,
        ),
        (
            "{function({opt_min},{function({set_builder},{x^2+y^2+z^2},{x+y+z=1})})}",
            MethodId::FunctionAnalyze,
        ),
        (
            "{system({=({x^2-x+a},{0})},{<=({x_1^3+x_2^3},{1})})}",
            MethodId::InequalitySystem,
        ),
        (
            r"{function({set_builder},{cos({x})},{cos({x+frac({\pi},{6})})=-frac({1},{2})})}",
            MethodId::TrigEquation,
        ),
    ] {
        let input = math_core::to_expr_for_solve(&parse_protocol(raw).expect("protocol"))
            .expect("expression");
        let (sol, report) = solve_with_report(&input, &Opts::new()).expect("solution");
        assert_eq!(sol.method, method);
        assert!(report.passed() && verify(&sol).passed(), "{raw}");
    }
}

#[test]
fn expanding_a_product_preserves_degree_drops_and_poles() {
    let opts = Opts::new().with_target_var(SymbolId::new("x"));
    for (expanded, factored) in [
        ("(a^2-9)*x^2+2*a*x+1", "((a-3)*x+1)*((a+3)*x+1)"),
        ("(a^2-9)*x^2+6*x-1", "((a-3)*x+1)*((a+3)*x-1)"),
        ("((a^2-9)*x^2+6*x-1)*(x+2)", "((a-3)*x+1)*((a+3)*x-1)*(x+2)"),
        ("(a*x^2+(a+1)*x+1)/(x+1)", "(a*x+1)*(x+1)/(x+1)"),
    ] {
        for op in [">", ">=", "<", "<=", "!="] {
            let resolve = |text| solve(&format!("{{{text}{op}0}}"), &opts);
            let actual = resolve(expanded);
            let expected = resolve(factored);
            let extract = |sol: Solution| {
                let Answer::Conditional { branches } = sol.answer else {
                    panic!("expected a partition")
                };
                branches
                    .into_iter()
                    .map(|b| (b.condition, b.answer))
                    .collect::<Vec<_>>()
            };
            assert_eq!(extract(actual), extract(expected), "{expanded}{op}0");
        }
    }
}

#[test]
fn cancellation_must_not_erase_a_pole_on_the_degree_drop() {
    let opts = Opts::new().with_target_var(SymbolId::new("x"));
    let sol = solve("{(a*x^2+(a+1)*x+1)/(x+1)>0}", &opts);
    reject(&sol, |bad| {
        let Answer::Conditional { branches } = &mut bad.answer else {
            panic!("expected cases")
        };
        let at_zero = branches
            .iter_mut()
            .find(|branch| {
                branch
                    .condition
                    .guards()
                    .contains(&Guard::zero(Expr::sym("a")))
            })
            .expect("degree drop");
        let Answer::IntervalSet { intervals, .. } = at_zero.answer.as_mut() else {
            panic!("real line without -1")
        };
        assert_eq!(intervals.len(), 2);
        // The quotient equals 1 when a=0, but its denominator still vanishes at -1.
        intervals[0] = Interval::new(intervals[0].lower().clone(), Bound::closed(Expr::int(-1)))
            .expect("interval");
    });
}
