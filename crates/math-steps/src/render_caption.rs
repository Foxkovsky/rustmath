//! Select a caption and a matching theory card for each use of a shared rule.

use math_core::{Expr, FuncKind, Obligation, Step, StepDetail, SymbolId};

pub(super) fn derivative(steps: &[Step], step: &Step) -> Option<Expr> {
    if step.rule.as_str() != "deriv_higher_order" {
        return None;
    }
    let Expr::Deriv {
        order: total,
        var: Some(var),
        ..
    } = &steps.first()?.before
    else {
        return None;
    };
    let Expr::Deriv { order, .. } = &step.before else {
        return None;
    };
    (1..=*total).contains(order).then(|| {
        Expr::func_call(
            SymbolId::new("f"),
            total - order + 1,
            vec![Expr::Symbol(var.clone())],
        )
    })
}

pub(super) fn keys<'a>(
    steps: &'a [Step],
    index: usize,
    explain_key: &'a str,
    geometric: bool,
) -> (&'a str, &'a str) {
    let step = &steps[index];
    let input = steps.first().map(|s| &s.before);
    let rule = step.rule.as_str();
    let theory = match rule {
        "param_eq_case_split"
            if steps[..index]
                .iter()
                .any(|s| s.rule.as_str() == "param_quad_discriminant")
                || matches!(step.obligation, Obligation::RootIsolation { degree: 2 })
                || matches!(step.detail, Some(StepDetail::Calculations(_))) =>
        {
            "param_quad_discriminant"
        }
        "add" | "sub" if matches!(step.detail, Some(StepDetail::Calculations(_))) => {
            "kernel_combine_fractions"
        }
        "ineq_find_critical_points" if crate::render_inequality::absolute(step).is_some() => {
            "ineq_abs_split"
        }
        "series_convergence_test" if geometric => "series_geometric_params",
        "powers_logs_abs" => "abs_nonnegative_arg",
        "kernel_trig_evaluate"
            if matches!(step.detail, Some(StepDetail::Calculations(_)))
                && matches!(step.before, Expr::Add(_))
                && index > 0
                && steps[index - 1].rule.as_str() == "trig_eval_special_angles" =>
        {
            "kernel_combine_fractions"
        }
        "comb_factorial_formula" | "comb_cancel_factors" | "comb_choose_perm_eval"
            if matches!(input, Some(Expr::Func(FuncKind::Perm, _))) =>
        {
            "ordered_selection"
        }
        "trig_evaluate_special"
            if step.after == Expr::int(1)
                && crate::render_focus::is_pythagorean_pair(&step.before) =>
        {
            "kernel_trig_pythag_simplify"
        }
        _ => crate::render_focus::calculus_theory(steps, index)
            .unwrap_or_else(|| crate::render_matrix::theory_id(step, input)),
    };
    let title = match (rule, theory) {
        ("root_nth_exact", _) if matches!(step.before, Expr::Add(_) | Expr::Mul(_)) => {
            "kernel_simplify_radicals"
        }
        ("kernel_trig_evaluate", "kernel_combine_fractions")
        | ("matrix_arith_expand", "matrix_row_column")
        | ("comb_choose_perm_eval", "ordered_selection") => theory,
        _ => explain_key,
    };
    (title, theory)
}
